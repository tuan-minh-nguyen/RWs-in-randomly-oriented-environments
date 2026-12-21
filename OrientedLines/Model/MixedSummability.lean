module
public import OrientedLines.Model.MixedTimeScales
public import OrientedLines.Analysis.Summability

/-! # Summability at dyadic observation times -/
@[expose] public section
open Filter
open scoped Topology
namespace OrientedLines

theorem exists_mixed_dyadic_lower {dfix : ℕ} (hd : dfix=2∨dfix=3) (A : ℕ) :
    ∃ c>0, ∀ᶠ n : ℕ in atTop,
      c*Real.sqrt n≤dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A ((2:ℝ)^n)) := by
  obtain ⟨C,hC,h⟩ := exists_mixed_normalization_bounds hd A
  have hdyt := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  refine ⟨Real.sqrt (Real.log 2)/C,by positivity,?_⟩
  filter_upwards [hdyt.eventually h, eventually_ge_atTop (2:ℕ)] with n hn hn₂
  dsimp only at hn ⊢
  let T := (2:ℝ)^n
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)
  have hT : 0<T := by positivity
  have hL : 0<Real.log T := by
    rw [show T=(2:ℝ)^n by rfl,Real.log_pow];positivity
  have hL₁ : 1≤Real.log T := by
    rw [show T=(2:ℝ)^n by rfl,Real.log_pow]
    have hlog : (1:ℝ)/2≤Real.log 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : 0<(1:ℝ)/2)
      rw [one_div,Real.log_inv] at this
      linarith
    have hnreal : (2:ℝ)≤n := by exact_mod_cast hn₂
    nlinarith only [mul_le_mul_of_nonneg_left hlog (show 0≤(n:ℝ) by positivity),hnreal]
  have hpow : (1:ℝ)/2≤1/iterationPower dfix := by
    rcases hd with rfl|rfl <;> norm_num [iterationPower]
  have hh : Real.sqrt (Real.log T)≤(Real.log T)^(1/iterationPower dfix) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL₁ hpow
  have hnorm := hn.2
  rw [Real.sq_sqrt (mul_nonneg hT.le (Real.rpow_nonneg hL.le _))] at hnorm
  have hnorm' : (Real.log T)^(1/iterationPower dfix)≤C*s := by
    apply le_of_mul_le_mul_left _ hT
    nlinarith only [hnorm]
  have hlog : Real.sqrt (Real.log T)=Real.sqrt n*Real.sqrt (Real.log 2) := by
    rw [show T=(2:ℝ)^n by rfl,Real.log_pow,Real.sqrt_mul (by positivity : 0≤(n:ℝ))]
  rw [hlog] at hh
  have hfin := hh.trans hnorm'
  rw [div_mul_eq_mul_div,div_le_iff₀ hC]
  simpa only [mul_comm (Real.sqrt (Real.log 2)),mul_comm C s] using hfin

theorem exists_mixed_dyadic_inv_pow_twelve {dfix : ℕ} (hd : dfix=2∨dfix=3) (A : ℕ) :
    ∃ C>0, ∀ᶠ n : ℕ in atTop,
      (dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A ((2:ℝ)^n))^12)⁻¹
      ≤ C*((n:ℝ)^6)⁻¹ := by
  obtain ⟨c,hc,h⟩ := exists_mixed_dyadic_lower hd A
  refine ⟨(c^12)⁻¹,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hn₁
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A ((2:ℝ)^n))
  have hs : 0<s := dyadicDiffusivity_pos _ _ _
  have hn₀ : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp := pow_le_pow_left₀ (show 0≤c*Real.sqrt n by positivity) hn 12
  rw [mul_pow,show (Real.sqrt (n:ℝ))^12=(n:ℝ)^6 by
    rw [show (12:ℕ)=2*6 by decide,pow_mul,Real.sq_sqrt hn₀.le]] at hp
  exact (inv_anti₀ (by positivity) hp).trans_eq (by rw [mul_inv_rev,mul_comm])

theorem summable_mixed_dyadic_inv_pow_twelve {dfix : ℕ} (hd : dfix=2∨dfix=3) (A : ℕ) :
    Summable (fun n : ℕ=>(dyadicDiffusivity (show 0<dfix by omega) zero_lt_one
      (mixedCutoffIndex A ((2:ℝ)^n))^12)⁻¹) := by
  obtain ⟨C,hC,h⟩ := exists_mixed_dyadic_inv_pow_twelve hd A
  have hs := (summable_one_div_nat_pow_six.mul_left C)
  simp only [one_div] at hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  apply (summable_nat_add_iff N).1
  exact Summable.of_nonneg_of_le (fun n=>by positivity)
    (fun n=>hN (n+N) (by omega)) ((summable_nat_add_iff N).2 hs)

end OrientedLines
