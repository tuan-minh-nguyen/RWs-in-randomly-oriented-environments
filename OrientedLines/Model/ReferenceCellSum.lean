module

public import OrientedLines.Model.ReferenceLocalStream
public import OrientedLines.Model.ShortEstimates

/-! # The local stream error summed over a partition of the large cube -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix
variable {U : Box 3}

theorem integral_sum_cells_edgeInner (P : Partition U)
    (B : Environment dfix → Box.EdgeField 3)
    (hB : ∀ x j, IsLineForm (fun ω => B ω x j)) :
    (∑ k : P.Index, ((P.cell k).volume:ℝ)/U.volume *
      ∫ ω, (P.cell k).edgeInner (B ω) (B ω) ∂μ) =
      ∫ ω, U.edgeInner (B ω) (B ω) ∂μ := by
  have hI (Q : Box 3) : Integrable (fun ω => Q.edgeInner (B ω) (B ω)) μ := by
    apply Q.integrable_edgeInner_self_of_memLp_two
    intro x j
    obtain ⟨a,ha⟩ := hB x j
    exact (Lp.memLp _).ae_eq ha.symm
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun k _ => (hI (P.cell k)).const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun ω => P.sum_cells_edgeInner (B ω) (B ω))

/-- The estimate after (reference.boundary) summed with the volume weights.
We allow any partition of D_L, in particular the cubes of side R. -/
theorem reference_cells_stream_error (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Box 3) (P : Partition Q) (l n : ℕ),
      (∀ i, Q.size i = 2^(l+n)) → ∀ {s v : ℝ} (hs : 0 < s) (hv : 0 < v),
      3 ≤ v → v ≤ s → (d = 2 ∨ d = 3) → ∀ p q : Axis → ℝ,
      (∑ j, p j^2) ≤ 1 → (∑ j, q j^2) ≤ 1 →
      let G := referenceLocalStreamError d hs hv l n Q p q
      (∑ k : P.Index, ((P.cell k).volume:ℝ)/Q.volume *
        ∫ ω, (P.cell k).edgeInner (G (P.cell k) ω) (G (P.cell k) ω) ∂environmentLaw d) ≤
        C * meanStepB d s v n * meanStepT d s v := by
  obtain ⟨C,hC,h⟩ := reference_boundary d
  refine ⟨864*Real.pi^2*C,by positivity,?_⟩
  intro Q P l n hn s v hs hv hv₃ hsν hd p q hp hq G
  let B := fun ω => Box.mulHom (fun _ j => Real.sqrt (lineWeights d s v j))
    (referenceDeltaF d hs hv l n Q p q ω)
  have hB (x : Lattice) (i : Axis) : IsLineForm (fun ω => B ω x i) :=
    (isLineForm_referenceGradientDifference d hs hv p q Q l (l+n) x i).const_mul _
  have he : (∫ ω, Q.edgeInner (B ω) (B ω) ∂environmentLaw d) ≤ C * meanStepT d s v := by
    have h' := h Q l (l+n) (Nat.le_add_right _ _) hn hs hv hsν hd p q hp hq
    dsimp only at h'
    simp_rw [Q.norm_sq_weightedEdgeRestrict] at h'
    exact le_trans (le_add_of_nonneg_right
      (div_nonneg (integral_nonneg fun _ => Q.edgeInner_self_nonneg _) hv.le)) h'
  let A := 864*(Real.pi^2*meanStepB d s v n)
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
    (meanStepB_nonneg d n hv₃ hsν))
  calc
    _ ≤ ∑ k : P.Index, A * (((P.cell k).volume:ℝ)/Q.volume *
        ∫ ω, (P.cell k).edgeInner (B ω) (B ω) ∂environmentLaw d) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_left_comm A]
      exact mul_le_mul_of_nonneg_left
        (reference_local_stream_le d hs hv l n Q p q hd (P.cell k) (P.cell_volume_pos k)) (by positivity)
    _ = A * ∫ ω, Q.edgeInner (B ω) (B ω) ∂environmentLaw d := by
      rw [← Finset.mul_sum,integral_sum_cells_edgeInner P B hB]
    _ ≤ A * (C * meanStepT d s v) := mul_le_mul_of_nonneg_left he hA
    _ = _ := by unfold A; ring

end OrientedLines
