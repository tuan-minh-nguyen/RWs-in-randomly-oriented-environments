module

public import OrientedLines.Whitt.Scalar.MartingaleCLT

/-! # Conditional Lindeberg from a vanishing sum of fourth moments -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace OrientedLines.Whitt.Scalar.MartDiffArray

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

theorem lindeberg_of_sum_fourth (A : MartDiffArray P)
    (hi : ∀ n j, Integrable (fun p => A.d n j p ^ 4) P)
    (hlim : Tendsto (fun n => ∫ p, ∑ j ∈ Finset.range (A.k n), A.d n j p ^ 4 ∂P)
      atTop (𝓝 0)) :
    ∀ ε, 0 < ε → TendstoInMeasure P (fun n => A.lindeberg n ε) atTop 0 := by
  intro ε hε
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro δ hδ
  have h := (hlim.div_const (ε^2)).div_const δ
  simp only [zero_div] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h
  let D (j : ℕ) := {p | ε < |A.d n j p|}.indicator (fun p => A.d n j p ^ 2)
  have hD (j : ℕ) : Integrable (D j) P :=
    (A.integrable_sq n j).indicator (measurableSet_lt measurable_const (A.measurable_d n j).abs)
  have hL : Integrable (A.lindeberg n ε) P :=
    integrable_finsetSum _ fun _ _ => integrable_condExp
  have hpos := A.lindeberg_nonneg n ε
  have hsub : {p | δ ≤ dist (A.lindeberg n ε p) (0 : ℝ)} ≤ᵐ[P]
      {p | δ ≤ A.lindeberg n ε p} := by
    filter_upwards [hpos] with p hp
    change (δ ≤ dist (A.lindeberg n ε p) (0 : ℝ)) → δ ≤ A.lindeberg n ε p
    intro hpp
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hp] at hpp
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
  rw [le_div_iff₀ hδ, mul_comm]
  refine (mul_meas_ge_le_integral_of_nonneg hpos hL δ).trans ?_
  unfold MartDiffArray.lindeberg
  rw [integral_finsetSum _ (fun _ _ => integrable_condExp)]
  simp_rw [integral_condExp ((A.𝓕 n).le _)]
  rw [integral_finsetSum _ (fun _ _ => hi n _), Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← integral_div]
  apply integral_mono (hD j) ((hi n j).div_const _)
  intro p
  change D j p ≤ A.d n j p ^ 4 / ε ^ 2
  dsimp only [D]
  by_cases he : ε < |A.d n j p|
  · rw [Set.indicator_of_mem (show p ∈ {p | ε < |A.d n j p|} from he),
      le_div_iff₀ (sq_pos_of_pos hε)]
    have hsq := pow_le_pow_left₀ hε.le he.le 2
    rw [sq_abs] at hsq
    nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg (A.d n j p))]
  · rw [Set.indicator_of_notMem (show p ∉ {p | ε < |A.d n j p|} from he)]
    positivity

end OrientedLines.Whitt.Scalar.MartDiffArray
