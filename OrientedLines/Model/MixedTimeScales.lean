module
public import OrientedLines.Model.MixedCutoffSchedule
public import OrientedLines.Model.ShiftedRewardCompensation
public import OrientedLines.Model.ScaledPath

/-! # Effective coefficient at the physical observation time -/
@[expose] public section
open Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace OrientedLines

theorem eventually_mixedCutoff_log_bounds (A : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      let L := Real.log T
      let r := Real.log ((2:ℝ)^mixedCutoffIndex A T)
      L/2-(A:ℝ)*Real.log L-Real.log 2≤r ∧ r≤L/2-(A:ℝ)*Real.log L := by
  filter_upwards [eventually_mixedCutoff_bounds A,eventually_gt_atTop (1:ℝ)] with T hR hT
  dsimp only at hR ⊢
  have hT₀ : 0<T := by linarith
  have hL : 0<Real.log T := Real.log_pos hT
  have hR₀ : 0<(2:ℝ)^mixedCutoffIndex A T := by positivity
  have h₁ := Real.log_lt_log (by positivity : 0<Real.sqrt T/(2*(Real.log T)^A)) hR.1
  have h₂ := Real.log_le_log hR₀ hR.2
  rw [Real.log_div (Real.sqrt_pos.2 hT₀).ne' (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Real.log_sqrt hT₀.le] at h₁
  rw [Real.log_div (Real.sqrt_pos.2 hT₀).ne' (by positivity),Real.log_pow,Real.log_sqrt hT₀.le] at h₂
  rw [Real.log_pow] at h₁ h₂
  rw [Real.log_pow]
  exact ⟨by linarith,h₂⟩

theorem tendsto_mixedCutoff_log_ratio (A : ℕ) :
    Tendsto (fun T : ℝ=>Real.log ((2:ℝ)^mixedCutoffIndex A T)/Real.log T) atTop (𝓝 (1/2)) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp Real.tendsto_log_atTop
  have h' := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlo : Tendsto (fun T : ℝ=>1/2-(A:ℝ)*(Real.log (Real.log T)/Real.log T)-
      Real.log 2*(Real.log T)⁻¹) atTop (𝓝 (1/2)) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ)/2)).sub (tendsto_const_nhds.mul h)).sub
      (tendsto_const_nhds.mul h')
  have hhi : Tendsto (fun T : ℝ=>1/2-(A:ℝ)*(Real.log (Real.log T)/Real.log T)) atTop (𝓝 (1/2)) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)/2)).sub (tendsto_const_nhds.mul h)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_mixedCutoff_log_bounds A,eventually_gt_atTop (1:ℝ)] with T hT hpos
    dsimp only at hT ⊢
    have hL : 0<Real.log T := Real.log_pos hpos
    rw [le_div_iff₀ hL]
    have he : (1/2-(A:ℝ)*(Real.log (Real.log T)/Real.log T)-Real.log 2*(Real.log T)⁻¹)*Real.log T =
        Real.log T/2-(A:ℝ)*Real.log (Real.log T)-Real.log 2 := by field_simp [hL.ne']
    rw [he]
    exact hT.1
  · filter_upwards [eventually_mixedCutoff_log_bounds A,eventually_gt_atTop (1:ℝ)] with T hT hpos
    dsimp only at hT ⊢
    have hL : 0<Real.log T := Real.log_pos hpos
    rw [div_le_iff₀ hL]
    have he : (1/2-(A:ℝ)*(Real.log (Real.log T)/Real.log T))*Real.log T =
        Real.log T/2-(A:ℝ)*Real.log (Real.log T) := by field_simp [hL.ne']
    rw [he]
    exact hT.2

/-- The effective coefficient tends to the explicit covariance
coefficient at real physical times, as in (covlim). -/
theorem tendsto_mixedDiffusivity_normalized {dfix : ℕ} (hd : dfix=2∨dfix=3) (A : ℕ) :
    Tendsto (fun T : ℝ=>dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)/
      (Real.log T)^(1/iterationPower dfix)) atTop
      (𝓝 (if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi))) := by
  obtain ⟨_,_,_,_,_,h⟩ := proposition_4_7 hd
  have h₁ := h.comp (tendsto_mixedCutoffIndex A)
  have h₂ := (tendsto_mixedCutoff_log_ratio A).rpow_const (p:=1/iterationPower dfix)
    (Or.inl (show (1/2:ℝ)≠0 by norm_num))
  have he : Tendsto
    (fun T : ℝ=>dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)/
      (Real.log ((2:ℝ)^mixedCutoffIndex A T))^(1/iterationPower dfix)*
      (Real.log ((2:ℝ)^mixedCutoffIndex A T)/Real.log T)^(1/iterationPower dfix))
    atTop (𝓝 ((if dfix=2 then (3/Real.pi)^(2/3:ℝ) else 2/Real.sqrt Real.pi)*(1/2:ℝ)^(1/iterationPower dfix))) := h₁.mul h₂
  have he' : Tendsto (fun T : ℝ=>
      dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)/(Real.log T)^(1/iterationPower dfix))
      atTop (𝓝 ((if dfix=2 then (3/Real.pi)^(2/3:ℝ) else 2/Real.sqrt Real.pi)*(1/2:ℝ)^(1/iterationPower dfix))) := he.congr'
    (by
      filter_upwards [(tendsto_mixedCutoffIndex A).eventually_ge_atTop 1,eventually_gt_atTop (1:ℝ)] with T hT hT₁
      have hlog : 0<Real.log ((2:ℝ)^mixedCutoffIndex A T) := by rw [Real.log_pow];positivity
      have hL := Real.log_pos hT₁
      rw [Real.div_rpow hlog.le hL.le]
      field_simp [show (Real.log ((2:ℝ)^mixedCutoffIndex A T))^(1/iterationPower dfix)≠0 from
        (Real.rpow_pos_of_pos hlog _).ne'])
  convert he' using 2
  rcases hd with rfl|rfl
  · simp only [iterationPower,if_true,show (1:ℝ)/(3/2)=2/3 by norm_num]
    rw [←Real.mul_rpow (by positivity) (by norm_num : (0:ℝ)≤1/2)]
    congr 1
    ring
  · simp only [iterationPower,show ¬(3:ℕ)=2 by decide,if_false,←Real.sqrt_eq_rpow]
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one,
      Real.sqrt_div (by norm_num : (0:ℝ)≤2)]
    have hπ := Real.sqrt_pos.2 Real.pi_pos
    have h2 := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)
    field_simp
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

/-- Comparability of the squared spatial normalisation and `T*s`. -/
theorem exists_mixed_normalization_bounds {dfix : ℕ} (hd : dfix=2∨dfix=3) (A : ℕ) :
    ∃ C>0, ∀ᶠ T : ℝ in atTop,
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      T*s≤C*a^2 ∧ a^2≤C*T*s := by
  let b := if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)
  have hb : 0<b := by dsimp [b];split <;> positivity
  have h := tendsto_mixedDiffusivity_normalized hd A
  have hlo := (tendsto_order.1 h).1 (b/2) (by linarith)
  have hhi := (tendsto_order.1 h).2 (2*b) (by linarith)
  let C := max (2*b) (2/b)
  refine ⟨C,lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  filter_upwards [hlo,hhi,eventually_gt_atTop (1:ℝ)] with T hlow hhigh hT
  dsimp only at hlow hhigh ⊢
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)
  let L := (Real.log T)^(1/iterationPower dfix)
  have hL : 0<L := Real.rpow_pos_of_pos (Real.log_pos hT) _
  have hT₀ : 0<T := by linarith
  have hs : 0<s := dyadicDiffusivity_pos _ _ _
  change b/2<s/L at hlow
  change s/L<2*b at hhigh
  rw [Real.sq_sqrt (mul_nonneg hT₀.le hL.le)]
  constructor
  · have hr : s≤C*L := ((div_lt_iff₀ hL).1 hhigh).le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hL.le)
    nlinarith only [mul_le_mul_of_nonneg_left hr hT₀.le]
  · have hr : L≤(2/b)*s := by
      have hh := (lt_div_iff₀ hL).1 hlow
      rw [show (2/b)*s=(2*s)/b by ring]
      exact (le_div_iff₀ hb).2 (by nlinarith only [hh])
    have hh : L≤C*s := hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)
    nlinarith only [mul_le_mul_of_nonneg_left hh hT₀.le]

end OrientedLines
