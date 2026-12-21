module

public import OrientedLines.Model.ReferenceMean

/-! # The two cutoff ranges and error exponents in Proposition 4.2 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S T ν : ℝ}

/-- The largest logarithmic gap allowed by (wide). -/
noncomputable def wideGap (dfix : ℕ) (S : ℝ) : ℝ :=
  (if dfix = 2 then S^(11/8:ℝ) else S^(7/4:ℝ)) + Real.log 2

/-- The right hand side of (wide), without the constant. -/
noncomputable def wideRate (dfix : ℕ) (S ν : ℝ) : ℝ :=
  if dfix = 2 then S^(-(1:ℝ)/4)*ν^(-(3:ℝ)/4) else S^(-(1:ℝ)/2)

theorem wideRate_bounds (dfix : ℕ) (hν : 3 ≤ ν) (hs : ν ≤ S) :
    Real.sqrt (meanStepT dfix S ν) ≤ wideRate dfix S ν ∧ wideRate dfix S ν ≤ S^(-(1:ℝ)/4) := by
  have hν₁ : 1 ≤ ν := by linarith
  have hs₁ : 1 ≤ S := hν₁.trans hs
  have hν₀ : 0 < ν := by linarith
  have hs₀ := hν₀.trans_le hs
  unfold wideRate meanStepT
  split
  · rw [meanStep_two_t_eq_rpow hs₀ hν₀,Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hs₀.le,← Real.rpow_mul hν₀.le]
    constructor
    · norm_num
    · exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hν₁ (by norm_num))
  · constructor
    · rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [← Real.rpow_two,← Real.rpow_mul hs₀.le,show -(1:ℝ)/2*2 = -1 by norm_num,
        Real.rpow_neg_one]
      exact (inv_le_inv₀ (by positivity) hs₀).mpr (le_mul_of_one_le_left hs₀.le hν₁)
    · exact Real.rpow_le_rpow_of_exponent_le hs₁ (by norm_num)

private theorem wide_gap_sq {h p : ℝ} (hs : 1 ≤ S) (hp : 0 ≤ p) (hh₀ : 0 ≤ h)
    (hh : h ≤ S^p+Real.log 2) : h^2 ≤ 4*S^(p*2) := by
  have h1 := Real.one_le_rpow hs hp
  have h2 : h ≤ 2*S^p := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h3 := pow_le_pow_left₀ hh₀ h2 2
  rw [mul_pow] at h3
  rw [Real.rpow_mul (by linarith),Real.rpow_two]
  norm_num at h3
  exact h3

private theorem meanStepB_sq_two (hs : 0 < S) (hν : 0 < ν) (n : ℕ) :
    (meanStepB 2 S ν n)^2 =
      4*((n:ℝ)*Real.log 2)^2/(Real.pi^2*S^3*ν) := by
  unfold meanStepB meanStepT
  rw [if_pos rfl,div_pow,mul_pow,inv_pow,mul_pow ν,Real.sq_sqrt (by positivity)]
  field_simp
  ring

private theorem meanStepB_sq_three (hd : dfix ≠ 2) (hs : 0 < S) (hν : 0 < ν) (n : ℕ) :
    (meanStepB dfix S ν n)^2 = 4*((n:ℝ)*Real.log 2)^2/(Real.pi^2*S^4) := by
  unfold meanStepB meanStepT
  rw [if_neg hd]
  field_simp
  ring

theorem meanStepB_sq_le_wideRate (dfix : ℕ) (hν : 3 ≤ ν) (hs : ν ≤ S) {n : ℕ}
    (hh : (n:ℝ)*Real.log 2 ≤ wideGap dfix S) :
    (meanStepB dfix S ν n)^2 ≤ 16*wideRate dfix S ν := by
  have hs₁ : 1 ≤ S := by linarith
  have hν₀ : 0 < ν := by linarith
  have hs₀ := hν₀.trans_le hs
  have hh₀ : 0 ≤ (n:ℝ)*Real.log 2 := by positivity
  have hpi : 1 ≤ Real.pi^2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  unfold wideGap at hh
  unfold wideRate
  split at hh <;> rename_i hd
  · subst dfix
    rw [if_pos rfl,meanStepB_sq_two hs₀ hν₀]
    have h1 := wide_gap_sq hs₁ (by norm_num : (0:ℝ) ≤ 11/8) hh₀ hh
    calc
      _ ≤ 4*(4*S^((11:ℝ)/8*2))/(1*S^3*ν) := by gcongr
      _ = 16*(S^(-(1:ℝ)/4)*ν^(-1:ℝ)) := by
        rw [show (11:ℝ)/8*2 = -(1:ℝ)/4+3 by norm_num,Real.rpow_add hs₀,
          Real.rpow_ofNat,Real.rpow_neg_one]
        field_simp
        ring
      _ ≤ _ := by
        have hh' := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ ν)
          (by norm_num : (-1:ℝ) ≤ -3/4)
        gcongr
  · rw [if_neg hd,meanStepB_sq_three hd hs₀ hν₀]
    have h1 := wide_gap_sq hs₁ (by norm_num : (0:ℝ) ≤ 7/4) hh₀ hh
    calc
      _ ≤ 4*(4*S^((7:ℝ)/4*2))/(1*S^4) := by gcongr
      _ = _ := by
        rw [show (7:ℝ)/4*2 = -(1:ℝ)/2+4 by norm_num,Real.rpow_add hs₀,Real.rpow_ofNat]
        field_simp
        ring

end OrientedLines
