module

public import OrientedLines.Model.WideStationaryOscillation

/-! # The oscillation of the actual admissible flux -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

variable {U : Box 3}

theorem memLp_cellFluctuation (F : Environment dfix → Box.EdgeField 3)
    (hF : ∀ x i, MemLp (fun ω => F ω x i) 2 (environmentLaw dfix))
    (Q : Box 3) (x : Lattice) (i : Axis) :
    MemLp (fun ω => cellFluctuation F Q ω x i) 2 (environmentLaw dfix) :=
  (hF x i).sub (Q.memLp_edgeMean_of_memLp F hF i)

theorem cellFluctuation_add (F G : Environment dfix → Box.EdgeField 3) :
    cellFluctuation (F+G) = fun Q ω => cellFluctuation F Q ω + cellFluctuation G Q ω := by
  funext Q ω x i
  simp only [cellFluctuation,Pi.add_apply,Pi.sub_apply,constField,Q.edgeMean_add]
  ring

theorem cellFluctuation_add_le (P : Partition U) (F G : Environment dfix → Box.EdgeField 3)
    (hF : ∀ x i, MemLp (fun ω => F ω x i) 2 (environmentLaw dfix))
    (hG : ∀ x i, MemLp (fun ω => G ω x i) 2 (environmentLaw dfix)) :
    cellSecondMoment P (cellFluctuation (F+G)) ≤
      2 * cellSecondMoment P (cellFluctuation F) + 2 * cellSecondMoment P (cellFluctuation G) := by
  rw [cellFluctuation_add]
  simpa only [inv_one,one_add_one_eq_two] using cellSecondMoment_young P _ _
    (memLp_cellFluctuation F hF) (memLp_cellFluctuation G hG) (by norm_num : (0:ℝ) < 1)

/-- The flux part of (osc.general), already summed over all cells. -/
theorem wide_trial_flux_oscillation (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Box 3) (P : Partition Q) (l n : ℕ),
      (∀ i, Q.size i = 2^(l+n)) → (∀ k i, (P.cell k).size i = 2^l) →
      ∀ {s v : ℝ} (hs : 0 < s) (hv : 0 < v), v ≤ s → (d = 2 ∨ d = 3) →
      ∀ p q : Axis → ℝ, (∑ j, p j^2) ≤ 1 → (∑ j, q j^2) ≤ 1 →
      let G := fun ω => (referenceTrialPair d Q l (l+n) hs hv p q ω).2
      cellSecondMoment P (cellFluctuation G) / v ≤ C * meanStepT d s v := by
  obtain ⟨K,hK,h⟩ := reference_flux_correction_oscillation d
  refine ⟨2*1800+2*K,by positivity,?_⟩
  intro Q P l n hn hQ s v hs hv hS hd p q hp hq G
  let G₀ := fun ω => (dyadicReferencePair d l (l+n) hs hv p q ω).2
  let D := referenceDeltaFlux d hs hv l n Q p q
  have hU := Q.volume_pos_iff.mpr fun i => by rw [hn]; positivity
  have h₁ := (wide_stationary_oscillation_sum d hs hv l n p q hd hS hp hq P hU hQ).2
  have h₂ := h Q P l n hn hs hv hS hd p q hp hq
  have he : G = G₀+D := by
    funext ω
    exact (add_sub_cancel _ _).symm
  rw [he]
  refine (div_le_div_of_nonneg_right (cellFluctuation_add_le P G₀ D
    (memLp_stationary_flux d hs hv l n p q) (memLp_referenceDeltaFlux d hs hv l n Q p q)) hv.le).trans ?_
  rw [add_div,mul_div_assoc,mul_div_assoc]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)

end OrientedLines
