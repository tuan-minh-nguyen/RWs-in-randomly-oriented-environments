module

public import OrientedLines.Model.OneDirectionDyadicLimit
public import OrientedLines.Model.LineModel
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Dyadic reduction and the manuscript's one-direction divisors -/

@[expose] public section
open Filter
open scoped Topology NNReal
namespace OrientedLines

theorem dyadicTimeUpper.exists (T : ℝ≥0) : ∃ n : ℕ, (T:ℝ) < (2:ℝ)^(n+1) := by
  have h : Tendsto (fun n : ℕ => (2:ℝ)^(n+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp (tendsto_add_atTop_nat 1)
  exact (h.eventually_gt_atTop (T:ℝ)).exists

/-- The dyadic interval containing a time (at times below one the index
is set to zero by the same formula). -/
noncomputable def dyadicTimeIndex (T : ℝ≥0) : ℕ := Nat.find (dyadicTimeUpper.exists T)

theorem dyadicTimeIndex_upper (T : ℝ≥0) : (T:ℝ) < (2:ℝ)^(dyadicTimeIndex T+1) :=
  Nat.find_spec (dyadicTimeUpper.exists T)

theorem dyadicTimeIndex_lower {T : ℝ≥0} (hT : 1 ≤ T) :
    (2:ℝ)^dyadicTimeIndex T ≤ (T:ℝ) := by
  cases hn : dyadicTimeIndex T with
  | zero => simpa using (show (1:ℝ) ≤ T by exact_mod_cast hT)
  | succ n =>
    exact le_of_not_gt (Nat.find_min (dyadicTimeUpper.exists T) (show n < dyadicTimeIndex T by omega))

theorem tendsto_dyadicTimeIndex : Tendsto dyadicTimeIndex atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop ((2:ℝ≥0)^m)] with T hT
  by_contra! hm
  have hT' : (2:ℝ)^m ≤ (T:ℝ) := by exact_mod_cast hT
  exact (not_lt_of_ge hT') ((dyadicTimeIndex_upper T).trans_le
    (pow_le_pow_right₀ (by norm_num) (by omega)))

/-- Ratio between a time and the left endpoint of its dyadic interval. -/
noncomputable def dyadicTimeRatio (T : ℝ≥0) : ℝ := (T:ℝ) / (2:ℝ)^dyadicTimeIndex T

theorem dyadicTimeRatio_mem {T : ℝ≥0} (hT : 1 ≤ T) : dyadicTimeRatio T ∈ Set.Icc (1:ℝ) 2 := by
  have hp : 0 < (2:ℝ)^dyadicTimeIndex T := by positivity
  refine ⟨(le_div_iff₀ hp).2 (by simpa only [one_mul] using dyadicTimeIndex_lower hT),?_⟩
  exact (div_le_iff₀ hp).2 ((dyadicTimeIndex_upper T).le.trans_eq (by rw [pow_succ,mul_comm]))

theorem dyadicTimeRatio_mul (T : ℝ≥0) : dyadicTimeRatio T * (2:ℝ)^dyadicTimeIndex T = T :=
  div_mul_cancel₀ _ (by positivity)

/-- Ratio of the internal row divisor to the manuscript's physical divisor. -/
noncomputable def oneDirectionTimeCoeff (T : ℝ≥0) (a : Axis) : ℝ :=
  vectorArrayScale 1 a (dyadicTimeIndex T) /
    spatialScale LineModel.one.dfix LineModel.one.logExponent T a

theorem oneDirection_axial_scale (T : ℝ≥0) :
    spatialScale LineModel.one.dfix LineModel.one.logExponent T 0 =
      Real.sqrt ((T:ℝ)*Real.log T) := by
  simp [spatialScale,LineModel.dfix,LineModel.logExponent]

theorem oneDirection_free_scale (T : ℝ≥0) (a : Axis) (ha : a ≠ 0) :
    spatialScale LineModel.one.dfix LineModel.one.logExponent T a = Real.sqrt T := by
  have h : ¬ (a:ℕ) < 1 := by
    intro h
    exact ha (Fin.ext (by omega))
  simp only [spatialScale,LineModel.dfix,h,if_false]

theorem oneDirection_axial_coeff :
    LineModel.one.limitCoeff 0 = (Real.sqrt Real.pi)⁻¹ := by
  simp only [LineModel.limitCoeff,LineModel.dfix,Fin.val_zero, Nat.zero_lt_one,if_true,
    LineModel.limitDeviation,Real.sqrt_eq_rpow,Real.rpow_neg Real.pi_pos.le]

theorem oneDirection_free_coeff (a : Axis) (ha : a ≠ 0) : LineModel.one.limitCoeff a = 1 := by
  have h : ¬ (a:ℕ) < 1 := by
    intro h
    exact ha (Fin.ext (by omega))
  simp only [LineModel.limitCoeff,LineModel.dfix,h,if_false]

theorem vectorArrayScale_one_pos (a : Axis) (n : ℕ) : 0 < vectorArrayScale 1 a n := by
  unfold vectorArrayScale
  split_ifs
  · exact axialArrayScale_pos (by decide) n
  · exact freeArrayScale_pos (by decide) n

theorem oneDirectionTimeCoeff_mul_inv (T : ℝ≥0) (a : Axis) :
    oneDirectionTimeCoeff T a * (vectorArrayScale 1 a (dyadicTimeIndex T))⁻¹ =
      (spatialScale LineModel.one.dfix LineModel.one.logExponent T a)⁻¹ := by
  unfold oneDirectionTimeCoeff
  rw [div_eq_mul_inv,mul_comm _ (vectorArrayScale _ _ _)⁻¹,← mul_assoc,
    inv_mul_cancel₀ (vectorArrayScale_one_pos a _).ne',one_mul]

private theorem tendsto_log_div_dyadicTimeIndex {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop)
    {r : ℝ} (hr : 0 < r) (hR : Tendsto (fun n => dyadicTimeRatio (T n)) atTop (𝓝 r)) :
    Tendsto (fun n => Real.log (T n) / ((dyadicTimeIndex (T n):ℝ)+1)) atTop (𝓝 (Real.log 2)) := by
  let N n := dyadicTimeIndex (T n)
  have hN : Tendsto N atTop atTop := tendsto_dyadicTimeIndex.comp hT
  have hS : Tendsto (fun n => (N n:ℝ)+1) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).comp hN
  have hSinv := tendsto_inv_atTop_zero.comp hS
  have hNdiv : Tendsto (fun n => (N n:ℝ)/((N n:ℝ)+1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub hSinv
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    field_simp [show (N n:ℝ)+1 ≠ 0 by positivity]
    ring
  have hlogR := (Real.continuousAt_log hr.ne').tendsto.comp hR
  have hh := (hlogR.mul hSinv).add (hNdiv.mul (tendsto_const_nhds (x := Real.log 2)))
  rw [mul_zero,one_mul,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [hT.eventually_ge_atTop 1] with n hn
  have hpos := zero_lt_one.trans_le ((dyadicTimeRatio_mem hn).1)
  have hpow : (0:ℝ) < 2^N n := by positivity
  have he := dyadicTimeRatio_mul (T n)
  rw [← he,Real.log_mul hpos.ne' hpow.ne',Real.log_pow,add_div]
  simp only [Function.comp_apply,div_eq_mul_inv]
  ring

/-- Along every convergent ratio subsequence the manuscript's divisors are
a deterministic time-and-space change of the standardised dyadic polygon. -/
theorem tendsto_oneDirectionTimeCoeff {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop)
    {r : ℝ} (hr : 0 < r) (hR : Tendsto (fun n => dyadicTimeRatio (T n)) atTop (𝓝 r))
    (a : Axis) :
    Tendsto (fun n => oneDirectionTimeCoeff (T n) a) atTop
      (𝓝 ((Real.sqrt r)⁻¹*LineModel.one.limitCoeff a)) := by
  let N n := dyadicTimeIndex (T n)
  let D n := dyadicTimeRatio (T n)
  have hlog := tendsto_log_div_dyadicTimeIndex hT hr hR
  by_cases ha : a = 0
  · subst a
    have hl := (Real.continuous_sqrt.continuousAt.tendsto).comp
      ((tendsto_const_nhds (x := axialVarianceFactor 1)).div (hR.mul hlog)
        (mul_pos hr (Real.log_pos (by norm_num))).ne')
    have hlim : Real.sqrt (axialVarianceFactor 1/(r*Real.log 2)) =
        (Real.sqrt r)⁻¹*LineModel.one.limitCoeff 0 := by
      rw [oneDirection_axial_coeff,axialVarianceFactor,Nat.cast_one,one_mul]
      have hlog₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
      rw [show Real.log 2 / Real.pi / (r*Real.log 2) = 1 / (r*Real.pi) by
        field_simp [hr.ne',hlog₂.ne',Real.pi_pos.ne']]
      rw [Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_mul hr.le,one_div,mul_inv]
    rw [hlim] at hl
    refine hl.congr' ?_
    filter_upwards [hT.eventually_ge_atTop 2] with n hn
    have hi : 0 < Real.log (T n) := Real.log_pos (by
      have hT₂ : (2:ℝ) ≤ T n := by exact_mod_cast hn
      linarith)
    have hD : 0 < D n := by
      exact zero_lt_one.trans_le (dyadicTimeRatio_mem ((by norm_num : (1:ℝ≥0) ≤ 2).trans hn)).1
    have hT' : 0 < (T n:ℝ) := by
      have hT₂ : (2:ℝ) ≤ T n := by exact_mod_cast hn
      linarith
    have hc : 0 ≤ axialVarianceFactor 1 := (axialVarianceFactor_pos (by decide)).le
    have hpos : 0 < (2:ℝ)^N n * ((N n:ℝ)+1) := by positivity
    have hb : 0 ≤ D n * (Real.log (T n) / ((N n:ℝ)+1)) := by positivity
    have he : (T n:ℝ)*Real.log (T n) =
        ((2:ℝ)^N n * ((N n:ℝ)+1)) * (D n * (Real.log (T n) / ((N n:ℝ)+1))) := by
      have hh := dyadicTimeRatio_mul (T n)
      change D n * (2:ℝ)^N n = (T n:ℝ) at hh
      rw [← hh]
      field_simp [show (N n:ℝ)+1 ≠ 0 by positivity]
    change Real.sqrt (axialVarianceFactor 1 / (D n * (Real.log (T n) / ((N n:ℝ)+1)))) =
      oneDirectionTimeCoeff (T n) 0
    unfold oneDirectionTimeCoeff
    rw [oneDirection_axial_scale,he,Real.sqrt_mul hpos.le,Real.sqrt_div hc,vectorArrayScale,
      if_pos rfl,axialArrayScale,axialDyadicScale]
    change _ = Real.sqrt (axialVarianceFactor 1) * Real.sqrt ((2:ℝ)^N n * ((N n:ℝ)+1)) /
      (Real.sqrt ((2:ℝ)^N n * ((N n:ℝ)+1)) * Real.sqrt (D n * (Real.log (T n) / ((N n:ℝ)+1))))
    field_simp [(Real.sqrt_pos.2 hpos).ne']
  · have hl := ((Real.continuous_sqrt.continuousAt.tendsto).comp hR).inv₀ (Real.sqrt_pos.2 hr).ne'
    rw [oneDirection_free_coeff a ha,mul_one]
    refine hl.congr' ?_
    filter_upwards [hT.eventually_ge_atTop 1] with n hn
    have hD : 0 < D n := zero_lt_one.trans_le (dyadicTimeRatio_mem hn).1
    have he := dyadicTimeRatio_mul (T n)
    change D n * (2:ℝ)^N n = (T n:ℝ) at he
    change (Real.sqrt (D n))⁻¹ = oneDirectionTimeCoeff (T n) a
    unfold oneDirectionTimeCoeff
    rw [oneDirection_free_scale _ _ ha,← he,Real.sqrt_mul hD.le,vectorArrayScale,if_neg ha,
      freeArrayScale,Nat.cast_one,one_mul]
    field_simp [show Real.sqrt ((2:ℝ)^N n) ≠ 0 by positivity, (Real.sqrt_pos.2 hD).ne']
    rfl

end OrientedLines
