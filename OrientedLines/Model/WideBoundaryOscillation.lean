module

public import OrientedLines.Model.WideVariance
public import OrientedLines.Model.WideLocalSquare

/-! # The boundary flux oscillation and total gradient energy in Step 4 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

variable {U : Box 3}

/-- The oscillation after subtracting the mean in each direction. -/
noncomputable def cellFluctuation (F : Environment dfix → Box.EdgeField 3)
    (Q : Box 3) (ω : Environment dfix) : Box.EdgeField 3 :=
  F ω - constField (Q.edgeMean (F ω))

theorem cellFluctuation_le (P : Partition U) (F : Environment dfix → Box.EdgeField 3)
    (hF : ∀ x i, MemLp (fun ω => F ω x i) 2 (environmentLaw dfix)) :
    cellSecondMoment P (cellFluctuation F) ≤ ∫ ω, U.edgeInner (F ω) (F ω) ∂environmentLaw dfix := by
  rw [← cellSecondMoment_const P F hF]
  apply Finset.sum_le_sum
  intro k _
  let Q := P.cell k
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => Q.edgeInner_self_nonneg _)
    (Q.integrable_edgeInner_self_of_memLp_two F hF) (ae_of_all _ fun ω => ?_)
  have hQ := Q.volume_pos_iff.mp (P.cell_volume_pos k)
  have he : constField (fun _ : Axis => 0) = 0 := rfl
  simpa only [cellFluctuation,he,sub_zero] using Q.edgeInner_centered_le_const hQ (F ω) (fun _ => 0)

theorem reference_flux_correction_oscillation (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Q : Box 3) (P : Partition Q) (l n : ℕ),
      (∀ i, Q.size i = 2^(l+n)) → ∀ {s v : ℝ} (hs : 0 < s) (hv : 0 < v),
      v ≤ s → (d = 2 ∨ d = 3) → ∀ p q : Axis → ℝ,
      (∑ j, p j^2) ≤ 1 → (∑ j, q j^2) ≤ 1 →
      cellSecondMoment P (cellFluctuation (referenceDeltaFlux d hs hv l n Q p q)) / v ≤
        K * meanStepT d s v := by
  obtain ⟨K,hK,h⟩ := reference_boundary d
  refine ⟨K,hK,?_⟩
  intro Q P l n hn s v hs hv hS hd p q hp hq
  have h' := h Q l (l+n) (Nat.le_add_right _ _) hn hs hv hS hd p q hp hq
  dsimp only at h'
  simp_rw [Q.norm_sq_weightedEdgeRestrict] at h'
  exact (div_le_div_of_nonneg_right (cellFluctuation_le P _
    (memLp_referenceDeltaFlux d hs hv l n Q p q)) hv.le).trans
    ((le_add_of_nonneg_left (integral_nonneg fun _ => Q.edgeInner_self_nonneg _)).trans h')

theorem reference_gradient_total (d : ℕ) (hd : d = 2 ∨ d = 3) (c₀ C₀ : ℝ) (hc : 0 < c₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : Box 3) (P : Partition Q) (l n : ℕ),
      (∀ i, Q.size i = 2^(l+n)) → (∀ k i, (P.cell k).size i = 2^l) →
      ∀ {s v : ℝ} (hs : 0 < s) (hv : 0 < v), 3 ≤ v → v ≤ s →
      max ((2/c₀)^2) (16^4) ≤ s → dyadicRange d c₀ C₀ s v l →
      (n:ℝ)*Real.log 2 ≤ wideGap d s → ∀ p q : Axis → ℝ,
      (∑ j, p j^2) + (∑ j, q j^2) ≤ 1 →
      let F := referenceLocalGradient d hs hv l n Q p q Q
      (∫ ω, Q.edgeInner (F ω) (F ω) ∂environmentLaw d) ≤ K := by
  obtain ⟨C,hC,h⟩ := wide_local_square d hd c₀ C₀ hc
  refine ⟨2+2*C,by positivity,?_⟩
  intro Q P l n hn hQ s v hs hv hv₃ hS hlarge hR hh p q hpq F
  have h' := h Q P l n hn hQ hs hv hv₃ hS hlarge hR hh p q hpq
  have hF (x : Lattice) (i : Axis) : MemLp (fun ω => F ω x i) 2 (environmentLaw d) := by
    simp only [F,referenceLocalGradient_eq,Pi.add_apply]
    exact (memLp_normalizedStationaryGradient d hs hv l n p q x i).add
      ((isLineForm_referenceGradientDifference d hs hv p q Q l (l+n) x i).const_mul
        (Real.sqrt (lineWeights d s v i))).memLp_two
  rw [← cellSecondMoment_const P F hF]
  exact le_trans (le_add_of_nonneg_right (cellSecondMoment_nonneg P _)) (h'.2.1.trans h'.2.2)

end OrientedLines
