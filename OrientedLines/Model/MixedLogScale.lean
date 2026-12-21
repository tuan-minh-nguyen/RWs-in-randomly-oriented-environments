module
public import OrientedLines.Model.MixedTimeScales

/-! # Logarithmic scale comparisons in the mixed-direction proof -/
@[expose] public section
open Filter
open scoped Topology
namespace OrientedLines

theorem exists_mixed_log_le_sq {dfix : ℕ} (hd : dfix=2∨dfix=3) (A : ℕ) :
    ∃ C>0, ∀ᶠ T : ℝ in atTop,
      Real.log T≤C*dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)^2 := by
  obtain ⟨C,hC,h⟩ := exists_mixed_normalization_bounds hd A
  refine ⟨C^2,by positivity,?_⟩
  filter_upwards [h,Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (1:ℝ)] with T hT hL hT₁
  dsimp only at hT
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)
  let L := Real.log T
  have hL₀ : 0<L := by linarith
  have hs : 0<s := dyadicDiffusivity_pos _ _ _
  have hT₀ : 0<T := by linarith
  have hpow : (1:ℝ)/2≤1/iterationPower dfix := by rcases hd with rfl|rfl <;> norm_num [iterationPower]
  have hroot : Real.sqrt L≤L^(1/iterationPower dfix) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL hpow
  have h2 := hT.2
  rw [Real.sq_sqrt (mul_nonneg hT₀.le (Real.rpow_nonneg hL₀.le _))] at h2
  have hh : L^(1/iterationPower dfix)≤C*s := by
    apply le_of_mul_le_mul_left _ hT₀
    nlinarith only [h2]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg L) (hroot.trans hh) 2
  rw [Real.sq_sqrt hL₀.le,mul_pow] at hsq
  exact hsq

theorem exists_mixed_logRatio_bound {dfix : ℕ} (hd : dfix=2∨dfix=3) (A : ℕ) (m : ℝ) (hm : 1≤m) :
    ∃ C>0, ∀ᶠ T : ℝ in atTop,
      let R := (2:ℝ)^mixedCutoffIndex A T
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)
      1+Real.log (1+T*m/R^2)≤C*(1+Real.log s) := by
  obtain ⟨C,hC,h⟩ := exists_mixed_log_le_sq hd A
  let B := 1+4*m*C^(2*A)
  have hB : 1≤B := by
    dsimp [B]
    have hB' : 0≤4*m*C^(2*A) := by positivity
    linarith
  have hB₀ : 0<B := by linarith
  refine ⟨1+Real.log B+(4*A:ℕ),by have := Real.log_nonneg hB; positivity,?_⟩
  filter_upwards [h,eventually_mixedCutoff_bounds A,eventually_gt_atTop (1:ℝ)] with T hlog hR hT
  dsimp only at hR ⊢
  let R := (2:ℝ)^mixedCutoffIndex A T
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)
  let L := Real.log T
  have hL : 0<L := Real.log_pos hT
  have hR₀ : 0<R := by positivity
  have hT₀ : 0<T := by linarith
  have hs : 1≤s := dyadicDiffusivity_ge _ _ _
  have hb : 0≤m := by linarith
  have hlower : Real.sqrt T<R*(2*L^A) := (div_lt_iff₀ (by positivity)).1 hR.1
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg T) hlower.le 2
  rw [Real.sq_sqrt hT₀.le] at hsq
  have he : (R*(2*L^A))^2=R^2*(4*L^(2*A)) := by
    rw [mul_pow,mul_pow,←pow_mul L,Nat.mul_comm A 2]
    norm_num
  rw [he] at hsq
  have hratio : T*m/R^2≤4*m*L^(2*A) := by
    rw [div_le_iff₀ (pow_pos hR₀ _)]
    nlinarith only [mul_le_mul_of_nonneg_left hsq hb]
  have hLpow : L^(2*A)≤C^(2*A)*s^(4*A) := by
    calc _ ≤ (C*s^2)^(2*A) := pow_le_pow_left₀ hL.le hlog _
         _ = _ := by rw [mul_pow,←pow_mul s,show 2*(2*A)=4*A by omega]
  have hbound : 1+T*m/R^2≤B*s^(4*A) := by
    have h1 := mul_le_mul_of_nonneg_left hLpow (show 0≤4*m by positivity)
    have h2 : 1≤s^(4*A) := one_le_pow₀ hs
    dsimp [B]
    nlinarith only [hratio,h1,h2]
  have h1 := Real.log_le_log (by positivity : 0<1+T*m/R^2) hbound
  rw [Real.log_mul hB₀.ne' (by positivity),Real.log_pow] at h1
  have hlog₀ : 0≤Real.log s := Real.log_nonneg hs
  have hBp : 0≤Real.log B := Real.log_nonneg hB
  push_cast at h1 ⊢
  nlinarith only [h1,mul_nonneg hlog₀ hBp,hlog₀,show (0:ℝ)≤A by positivity]

end OrientedLines
