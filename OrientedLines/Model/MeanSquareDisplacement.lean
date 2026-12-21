module

public import OrientedLines.Model.OneDirectionCovariance
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import OrientedLines.Model.PathMoments

/-! # Annealed mean square displacement in Theorem 1.1 -/

@[expose] public section
open MeasureTheory Asymptotics Filter
open scoped Topology
namespace OrientedLines

/-- The annealed expectation of the squared Euclidean length of the walk. -/
noncomputable def annealedMeanSquare (dfix : ℕ) (t : ℝ) : ℝ :=
  ∫ p : Environment dfix × WalkSpace, ∑ i : Axis,
    (continuousPath 0 p.2 t i : ℝ) ^ 2 ∂annealedLaw dfix 0

theorem annealedMeanSquare_eq_sum (dfix : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    annealedMeanSquare dfix t = ∑ i : Axis, ∫ p : Environment dfix × WalkSpace,
      (continuousPath 0 p.2 t i : ℝ) ^ 2 ∂annealedLaw dfix 0 :=
  integral_finsetSum _ fun i _ => (memLp_two_continuousPath 0 ht i).integrable_sq

/-- In the one-direction model the two free directions contribute exactly `2t`. -/
theorem annealedMeanSquare_one_eq {t : ℝ} (ht : 0 ≤ t) :
    annealedMeanSquare 1 t = (∫ p : Environment 1 × WalkSpace,
      (continuousPath 0 p.2 t 0 : ℝ) ^ 2 ∂annealedLaw 1 0) + 2 * t := by
  have hf (i : Axis) (hi : i ≠ 0) :
      (∫ p : Environment 1 × WalkSpace,
        (continuousPath 0 p.2 t i : ℝ) ^ 2 ∂annealedLaw 1 0) = t := by
    simpa only [pow_two, if_true] using integral_free_mul_free ht i i hi hi
  rw [annealedMeanSquare_eq_sum 1 ht, Fin.sum_univ_three, hf 1 (by decide), hf 2 (by decide)]
  ring

/-- The error in the total mean square displacement is at most linear in time. -/
theorem annealedMeanSquare_one_log_bound {t : ℝ} (ht : 1 ≤ t) :
    |annealedMeanSquare 1 t - Real.pi⁻¹ * t * Real.log t| ≤
      (3 + Real.pi ^ 2 + 1 / (2 * Real.pi) + Real.pi ^ 3 / 8) * t := by
  rw [annealedMeanSquare_one_eq (zero_le_one.trans ht), inv_mul_eq_div, add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ 2 * t from mul_nonneg (by norm_num) (zero_le_one.trans ht))]
  linarith only [axial_secondMoment_log_bound ht]

/-- The mean square displacement asymptotic in Theorem 1.1 with one oriented direction. -/
theorem annealedMeanSquare_one_asymptotic :
    annealedMeanSquare 1 ~[atTop] (fun t : ℝ => Real.pi⁻¹ * t * Real.log t) := by
  let C := 3 + Real.pi ^ 2 + 1 / (2 * Real.pi) + Real.pi ^ 3 / 8
  have hlim : Tendsto (fun t : ℝ => C * Real.pi / Real.log t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := C * Real.pi)).mul
        (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  apply isEquivalent_of_tendsto_one
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht' := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hpos : 0 < Real.pi⁻¹ * t * Real.log t := by positivity
  rw [Pi.div_apply, Real.norm_eq_abs, div_sub_one hpos.ne', abs_div, abs_of_pos hpos]
  refine (div_le_div_of_nonneg_right (annealedMeanSquare_one_log_bound ht.le) hpos.le).trans_eq ?_
  change C * t / (Real.pi⁻¹ * t * Real.log t) = _
  field_simp

end OrientedLines
