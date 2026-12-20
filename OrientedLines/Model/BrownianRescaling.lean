module

public import OrientedLines.Model.Brownian

/-! # Brownian rescaling with the covariance convention of Theorem 1.1 -/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace OrientedLines

/-- Brownian scaling as an actual process on the same sample space. -/
noncomputable def StandardBrownianModel.rescaled (M : StandardBrownianModel)
    (r : ℝ≥0) (hr : 0 < r) : StandardBrownianModel where
  Ω := M.Ω
  mΩ := M.mΩ
  P := M.P
  hP := M.hP
  B i t w := (Real.sqrt (r:ℝ))⁻¹ * M.B i (r*t) w
  isStandard := by
    constructor
    · exact (M.isStandard.gaussian.comp_right (fun p : Axis × ℝ≥0 => (p.1,r*p.2))).smul
        (fun _ => (Real.sqrt (r:ℝ))⁻¹)
    · intro i t
      rw [integral_const_mul, M.isStandard.mean, mul_zero]
    · intro i j s t
      rw [covariance_const_mul_left,covariance_const_mul_right,M.isStandard.covariance]
      by_cases h : i = j
      · simp only [h, if_true]
        rw [← mul_min_of_nonneg s t (show 0 ≤ r by exact zero_le), NNReal.coe_mul,
          ← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt (by positivity)]
        have hr' : (r:ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hr.ne'
        field_simp [hr']
      · simp only [h, if_false, mul_zero]
    · intro w i
      exact continuous_const.mul ((M.isStandard.cont w i).comp (continuous_const.mul continuous_id))

@[simp]
theorem StandardBrownianModel.rescaled_apply (M : StandardBrownianModel)
    (r : ℝ≥0) (hr : 0 < r) (i : Axis) (t : ℝ≥0) (w : M.Ω) :
    (M.rescaled r hr).B i t w = (Real.sqrt (r:ℝ))⁻¹ * M.B i (r*t) w := rfl

end OrientedLines
