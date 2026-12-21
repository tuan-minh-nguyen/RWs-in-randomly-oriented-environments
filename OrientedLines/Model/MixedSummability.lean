module
public import OrientedLines.Model.MixedTimeScales
public import OrientedLines.Analysis.Summability

/-! # Summability at dyadic observation times -/
@[expose] public section
open Filter
open scoped Topology ENNReal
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

theorem summable_mixed_dyadic_lowFrequency {dfix : ℕ} (hd : dfix=2∨dfix=3) (A : ℕ) :
    Summable (fun n : ℕ=>
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A ((2:ℝ)^n))
      (1+Real.log s)^4/s^4) := by
  obtain ⟨c,hc,h⟩ := exists_mixed_dyadic_lower hd A
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have hsum : Summable (fun n : ℕ=> (625/c^3)*(1/(n:ℝ)^((3:ℝ)/2))) :=
    (Real.summable_one_div_nat_rpow.2 (by norm_num)).mul_left _
  apply (summable_nat_add_iff (N+1)).1
  refine Summable.of_nonneg_of_le (fun n=>by dsimp;positivity) (fun n=>?_)
    ((summable_nat_add_iff (N+1)).2 hsum)
  let k := n+(N+1)
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A ((2:ℝ)^k))
  have hs : 1≤s := dyadicDiffusivity_ge _ _ _
  have hs₀ : 0<s := by linarith
  have hk : 0<(k:ℝ) := by exact_mod_cast (show 0<k by dsimp [k];omega)
  have hp : 1≤s^((1:ℝ)/4) := Real.one_le_rpow hs (by norm_num)
  have hl := log_le_rpow_div hs₀ (show (0:ℝ)<1/4 by norm_num)
  have hlog : 1+Real.log s≤5*s^((1:ℝ)/4) := by linarith
  have hpow := pow_le_pow_left₀ (show 0≤1+Real.log s by linarith [Real.log_nonneg hs]) hlog 4
  have heq : (5*s^((1:ℝ)/4))^4=625*s := by
    rw [mul_pow,←Real.rpow_natCast (s^((1:ℝ)/4)) 4,←Real.rpow_mul hs₀.le]
    norm_num
  rw [heq] at hpow
  have hks : c*Real.sqrt k≤s := hN k (by dsimp [k];omega)
  have hcub := pow_le_pow_left₀ (show 0≤c*Real.sqrt k by positivity) hks 3
  rw [mul_pow,Real.sqrt_eq_rpow,←Real.rpow_natCast ((k:ℝ)^((1:ℝ)/2)) 3,←Real.rpow_mul hk.le] at hcub
  norm_num at hcub
  change (1+Real.log s)^4/s^4≤(625/c^3)*(1/(k:ℝ)^((3:ℝ)/2))
  calc
    _ ≤ 625*s/s^4 := div_le_div_of_nonneg_right hpow (by positivity)
    _ = 625/s^3 := by field_simp
    _ ≤ 625/(c^3*(k:ℝ)^((3:ℝ)/2)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hcub
    _ = _ := by field_simp

theorem summable_mixed_dyadic_exponential {dfix : ℕ} (hd : dfix=2∨dfix=3) (A : ℕ)
    {β k : ℝ} (hβ : 0<β) (hk : 0<k) :
    Summable (fun n : ℕ=>Real.exp (-(k*dyadicDiffusivity (show 0<dfix by omega) zero_lt_one
      (mixedCutoffIndex A ((2:ℝ)^n))^β))) := by
  obtain ⟨c,hc,h⟩ := exists_mixed_dyadic_lower hd A
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have hsum := summable_exp_neg_rpow (c:=k*c^β) (a:=β/2) (by positivity) (by positivity)
  apply (summable_nat_add_iff N).1
  refine Summable.of_nonneg_of_le (fun n=>by positivity) (fun n=>?_) ((summable_nat_add_iff N).2 hsum)
  have hh := Real.rpow_le_rpow (show 0≤c*Real.sqrt (n+N:ℕ) by positivity) (hN (n+N) (by omega)) hβ.le
  rw [Real.mul_rpow hc.le (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)] at hh
  apply Real.exp_le_exp.mpr
  rw [show (1:ℝ)/2*β=β/2 by ring] at hh
  have h' := mul_le_mul_of_nonneg_left hh hk.le
  simpa only [mul_assoc] using neg_le_neg h'

/-- An eventually summable real bound for finite extended-real terms. -/
theorem tsum_ennreal_lt_top_of_eventually_le (p : ℕ→ℝ≥0∞) (hp : ∀ n,p n≠∞)
    {f : ℕ→ℝ} (hf : Summable f) (h : ∀ᶠ n : ℕ in atTop,0≤f n ∧ p n≤ENNReal.ofReal (f n)) :
    (∑' n,p n)<∞ := by
  have hreal : Summable (fun n=>(p n).toReal) := by
    apply hf.of_norm_bounded_eventually_nat
    filter_upwards [h] with n hn
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.2).trans_eq (ENNReal.toReal_ofReal hn.1)
  have hh := hreal.tsum_ofReal_lt_top
  simp_rw [ENNReal.ofReal_toReal (hp _)] at hh
  exact hh

end OrientedLines
