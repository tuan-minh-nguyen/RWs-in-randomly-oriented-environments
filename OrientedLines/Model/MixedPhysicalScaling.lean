module
public import OrientedLines.Model.MixedQuenchedLimit
public import OrientedLines.Model.OneDirectionTimeScaling

/-! # The logarithmic normalization between successive dyadic times -/
@[expose] public section
open Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace OrientedLines
open Analysis

noncomputable def mixedTimeCoeff (dfix : ℕ) (T : ℝ≥0) (i : Axis) : ℝ :=
  spatialScale dfix (1/iterationPower dfix) ((2:ℝ)^dyadicTimeIndex T) i /
    spatialScale dfix (1/iterationPower dfix) T i

theorem mixed_dyadicTimeIndex_pos {T : ℝ≥0} (hT : 2≤T) : 0<dyadicTimeIndex T := by
  by_contra! h
  have hu := dyadicTimeIndex_upper T
  rw [Nat.eq_zero_of_le_zero h] at hu
  norm_num at hu
  exact (not_lt_of_ge (by exact_mod_cast hT : (2:ℝ)≤T)) hu

theorem mixed_dyadicScale_pos (dfix : ℕ) {T : ℝ≥0} (hT : 2≤T) (i : Axis) :
    0<spatialScale dfix (1/iterationPower dfix) ((2:ℝ)^dyadicTimeIndex T) i := by
  unfold spatialScale
  have h : 1<(2:ℝ)^dyadicTimeIndex T := one_lt_pow₀ (by norm_num) (mixed_dyadicTimeIndex_pos hT).ne'
  split_ifs
  · exact Real.sqrt_pos.2 (mul_pos (by positivity) (Real.rpow_pos_of_pos (Real.log_pos h) _))
  · positivity

theorem mixedTimeCoeff_mul_inv (dfix : ℕ) {T : ℝ≥0} (hT : 2≤T) (i : Axis) :
    mixedTimeCoeff dfix T i*(spatialScale dfix (1/iterationPower dfix) ((2:ℝ)^dyadicTimeIndex T) i)⁻¹=
      (spatialScale dfix (1/iterationPower dfix) T i)⁻¹ := by
  unfold mixedTimeCoeff
  rw [div_eq_mul_inv,mul_comm _ (spatialScale _ _ _ _)⁻¹,←mul_assoc,
    inv_mul_cancel₀ (mixed_dyadicScale_pos dfix hT i).ne',one_mul]

theorem tendsto_mixedTimeCoeff (dfix : ℕ) {T : ℕ→ℝ≥0} (hT : Tendsto T atTop atTop)
    {r : ℝ} (hr : 0<r) (hR : Tendsto (fun n=>dyadicTimeRatio (T n)) atTop (𝓝 r)) (i : Axis) :
    Tendsto (fun n=>mixedTimeCoeff dfix (T n) i) atTop (𝓝 (Real.sqrt r)⁻¹) := by
  let N n := dyadicTimeIndex (T n)
  let D n := dyadicTimeRatio (T n)
  have hTreal : Tendsto (fun n=>(T n:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 hT
  have hlogT := Real.tendsto_log_atTop.comp hTreal
  have hlogD := (Real.continuousAt_log hr.ne').tendsto.comp hR
  have hd := hlogD.mul (tendsto_inv_atTop_zero.comp hlogT)
  rw [mul_zero] at hd
  have hlog : Tendsto (fun n=>Real.log ((2:ℝ)^N n)/Real.log (T n)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub hd
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hT.eventually_ge_atTop 2] with n hn
    have hD : 0<D n := zero_lt_one.trans_le (dyadicTimeRatio_mem ((by norm_num : (1:ℝ≥0)≤2).trans hn)).1
    have hS : 0<(2:ℝ)^N n := by positivity
    have hT2 : (2:ℝ)≤T n := by exact_mod_cast hn
    have hlt : 0<Real.log (T n) := Real.log_pos (by linarith)
    have he : Real.log (T n)=Real.log (D n)+Real.log ((2:ℝ)^N n) := by
      rw [←Real.log_mul hD.ne' hS.ne']
      exact congrArg Real.log (dyadicTimeRatio_mul (T n)).symm
    change 1-Real.log (D n)*(Real.log (T n))⁻¹=_
    field_simp [hlt.ne']
    linarith
  have hDinv := hR.inv₀ hr.ne'
  have hρ := (Real.continuous_sqrt.continuousAt.tendsto).comp hDinv
  rw [Real.sqrt_inv] at hρ
  by_cases hi : i.val<dfix
  · have hpow := (Real.continuousAt_rpow_const 1 (1/iterationPower dfix) (Or.inl one_ne_zero)).tendsto.comp hlog
    rw [Real.one_rpow] at hpow
    have h := (Real.continuous_sqrt.continuousAt.tendsto).comp (hDinv.mul hpow)
    rw [mul_one,Real.sqrt_inv] at h
    refine h.congr' ?_
    filter_upwards [hT.eventually_ge_atTop 2] with n hn
    have hS : 1<(2:ℝ)^N n := one_lt_pow₀ (by norm_num) (mixed_dyadicTimeIndex_pos hn).ne'
    have hT2 : (2:ℝ)≤T n := by exact_mod_cast hn
    have hl : 0<Real.log (T n) := Real.log_pos (by linarith)
    have hTpos : 0<(T n:ℝ) := by linarith
    have hD : 0<D n := zero_lt_one.trans_le (dyadicTimeRatio_mem ((by norm_num : (1:ℝ≥0)≤2).trans hn)).1
    have hratio : ((2:ℝ)^N n)/(T n:ℝ)=(D n)⁻¹ := by
      have he := dyadicTimeRatio_mul (T n)
      change D n*(2:ℝ)^N n=(T n:ℝ) at he
      field_simp [hD.ne',hTpos.ne']
      linarith
    change Real.sqrt ((D n)⁻¹*(Real.log ((2:ℝ)^N n)/Real.log (T n))^(1/iterationPower dfix))=_
    unfold mixedTimeCoeff spatialScale
    simp only [if_pos hi]
    rw [←hratio,Real.div_rpow (Real.log_pos hS).le hl.le,←mul_div_mul_comm,
      Real.sqrt_div (mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_pos hS).le _))]
  · refine hρ.congr' ?_
    filter_upwards [hT.eventually_ge_atTop 2] with n hn
    have hD : 0<D n := zero_lt_one.trans_le (dyadicTimeRatio_mem ((by norm_num : (1:ℝ≥0)≤2).trans hn)).1
    have he := dyadicTimeRatio_mul (T n)
    change D n*(2:ℝ)^N n=(T n:ℝ) at he
    change Real.sqrt ((D n)⁻¹)=_
    unfold mixedTimeCoeff spatialScale
    simp only [if_neg hi]
    rw [←he,Real.sqrt_mul hD.le,Real.sqrt_inv]
    field_simp [show Real.sqrt ((2:ℝ)^N n)≠0 by positivity,(Real.sqrt_pos.2 hD).ne']
    rfl

end OrientedLines
