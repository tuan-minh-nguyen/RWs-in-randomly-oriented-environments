module

public import OrientedLines.Model.ShortComparison

/-! # Scale comparisons for the iteration of Proposition 4.2 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S T ν : ℝ}

/-- The expression λ_ν S^p in Section 4.4. -/
noncomputable def iterationHeight (dfix : ℕ) (S ν : ℝ) : ℝ :=
  if dfix = 2 then (Real.pi*Real.sqrt ν/3)*S^(3/2:ℝ) else Real.pi/4*S^2

theorem meanStepF_lower (dfix : ℕ) (hν : 3 ≤ ν) (hs : ν ≤ S) :
    (S^2)⁻¹ ≤ meanStepF dfix S ν := by
  have hs₀ : 0 < S := by linarith
  have hν₀ : 0 < ν := by linarith
  have hlog := Real.log_nonneg (by linarith : 1 ≤ S)
  have h := (meanStepT_bounds hν hs dfix).1
  exact h.trans (le_mul_of_one_le_right (by exact le_trans (by positivity) h)
    (le_add_of_nonneg_right (by positivity)))

theorem log_le_twice_of_le_twice (hS : 2 ≤ S) (ht : 0 < T) (h : T ≤ 2*S) :
    Real.log T ≤ 2*Real.log S := by
  have h₁ := Real.log_le_log ht h
  rw [Real.log_mul (by norm_num) (by linarith)] at h₁
  linarith [Real.log_le_log (by norm_num) hS]

private theorem meanStepT_le_twice (dfix : ℕ) (hν : 0 < ν) (hs : 0 < S)
    (ht : 0 < T) (h : S ≤ 2*T) : meanStepT dfix T ν ≤ 2*meanStepT dfix S ν := by
  have hr : Real.sqrt (S*ν) ≤ 2*Real.sqrt (T*ν) := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by nlinarith [mul_pos ht hν,mul_le_mul_of_nonneg_right h hν.le]⟩
  rw [mul_comm S ν,mul_comm T ν] at hr
  unfold meanStepT
  split <;> field_simp <;> linarith

theorem meanStepF_comparable (dfix : ℕ) (hν : 3 ≤ ν) (hs : ν ≤ S) (ht : ν ≤ T)
    (h₁ : S ≤ 2*T) (h₂ : T ≤ 2*S) :
    meanStepF dfix T ν ≤ 8*meanStepF dfix S ν := by
  have hν₀ : 0 < ν := by linarith
  have hs₀ := hν₀.trans_le hs
  have ht₀ := hν₀.trans_le ht
  have hls := Real.log_nonneg (by linarith : 1 ≤ S)
  have hlt := Real.log_nonneg (by linarith : 1 ≤ T)
  have ht' : 0 < meanStepT dfix S ν := lt_of_lt_of_le (by positivity) (meanStepT_bounds hν hs dfix).1
  have hlog := log_le_twice_of_le_twice (by linarith : 2 ≤ S) ht₀ h₂
  have h3 : ν*Real.log T/T ≤ 4*(ν*Real.log S/S) := by
    rw [← mul_div_assoc,div_le_div_iff₀ ht₀ hs₀]
    have hh := mul_le_mul hlog h₁ hs₀.le (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hh hν₀.le]
  unfold meanStepF
  calc
    _ ≤ 2*meanStepT dfix S ν*(4*(1+ν*Real.log S/S)) :=
      mul_le_mul (meanStepT_le_twice dfix hν₀ hs₀ ht₀ h₁) (by linarith)
        (by positivity) (by positivity)
    _ = _ := by ring

theorem meanStepF_log_le (dfix : ℕ) (hν : 3 ≤ ν) (hs : ν ≤ S) (hl : 1 ≤ Real.log S) :
    meanStepF dfix S ν*Real.log S ≤ 2*(Real.log S)^2/Real.sqrt S := by
  have hs₀ : 0 < S := by linarith
  have hν₁ : 1 ≤ ν := by linarith
  have hl₀ : 0 ≤ Real.log S := by linarith
  have ht : meanStepT dfix S ν ≤ (Real.sqrt S)⁻¹ := by
    unfold meanStepT
    split <;> apply (inv_le_inv₀ (by positivity) (by positivity)).2
    · exact (Real.sqrt_le_sqrt (le_mul_of_one_le_right hs₀.le hν₁)).trans
        (le_mul_of_one_le_left (by positivity) hν₁)
    · exact (Real.sqrt_le_iff.mpr ⟨hs₀.le,by nlinarith⟩).trans (le_mul_of_one_le_left hs₀.le hν₁)
  have hv : ν*Real.log S/S ≤ Real.log S := by
    rw [div_le_iff₀ hs₀,mul_comm (Real.log S)]
    exact mul_le_mul_of_nonneg_right hs hl₀
  unfold meanStepF
  calc
    _ ≤ (Real.sqrt S)⁻¹*(2*Real.log S)*Real.log S := mul_le_mul_of_nonneg_right
      (mul_le_mul ht (by linarith) (by positivity) (by positivity)) hl₀
    _ = _ := by ring

private theorem rpow_three_halves_le (hs : 0 < S) (ht : 0 < T) (h : S ≤ 2*T) :
    S^(3/2:ℝ) ≤ 4*T^(3/2:ℝ) := by
  have h2 : (2:ℝ)^(3/2:ℝ) ≤ 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (3:ℝ)/2 ≤ 2)).trans ?_
    rw [Real.rpow_two]
    norm_num
  refine (Real.rpow_le_rpow hs.le h (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
  rw [Real.mul_rpow (by norm_num) ht.le]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- A factor of two in the effective coefficient suffices for the range
condition, with fixed constants independent of the starting length. -/
theorem dyadicRange_near_initial {l j : ℕ} (hν : 3 ≤ ν) (hs : ν ≤ S) (ht : ν ≤ T)
    (h₁ : S ≤ 2*T) (h₂ : T ≤ 2*S)
    (hlo : 2*S^(3/2:ℝ) ≤ Real.log ((2:ℝ)^l))
    (hhi : Real.log ((2:ℝ)^l) ≤ 4*iterationHeight dfix S ν)
    (hl : l ≤ j) (hj : 1+Real.log ((2:ℝ)^j) ≤ Real.log ((2:ℝ)^l)+S) :
    dyadicRange dfix (1/2) 64 T ν j := by
  have hs₀ : 0 < S := by linarith
  have ht₀ : 0 < T := by linarith
  constructor
  · have hh := Real.log_le_log (by positivity : 0 < (2:ℝ)^l)
      (pow_le_pow_right₀ (by norm_num) hl)
    linarith only [hh,hlo,rpow_three_halves_le ht₀ hs₀ h₂]
  · unfold iterationHeight at hhi
    split at hhi <;> rename_i hd
    · rw [if_pos hd]
      have hr := Real.one_le_sqrt.mpr (by linarith : 1 ≤ ν)
      have h3 : S ≤ S^(3/2:ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ S) (by norm_num : (1:ℝ) ≤ 3/2)
      have h4 := le_mul_of_one_le_left (by positivity : 0 ≤ S^(3/2:ℝ)) hr
      have h5 := mul_le_mul_of_nonneg_left (rpow_three_halves_le hs₀ ht₀ h₁) (Real.sqrt_nonneg ν)
      linarith only [hj,hhi,h3,h4,h5,mul_le_mul_of_nonneg_right Real.pi_lt_four.le
        (by positivity : 0 ≤ Real.sqrt ν*S^(3/2:ℝ)),hs₀]
    · rw [if_neg hd]
      have hh := pow_le_pow_left₀ hs₀.le h₁ 2
      linarith only [hj,hhi,hh,mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg S),
        le_self_pow₀ (by linarith : 1 ≤ S) (by decide : 2 ≠ 0),hs₀]

end OrientedLines
