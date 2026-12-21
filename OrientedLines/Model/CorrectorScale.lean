module

public import OrientedLines.Model.RateOne

/-! # The scale range at the canonical rate-one coefficient -/

@[expose] public section
open Filter
open scoped Topology
namespace OrientedLines

theorem exists_corrector_scale_range {dfix : ℕ} (hd : dfix=2∨dfix=3) :
    ∃ C > 0, ∀ᶠ l : ℕ in atTop,
      let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
      if dfix=2 then 1+Real.log ((2:ℝ)^l)≤C*S^(3/2:ℝ)
      else 1+Real.log ((2:ℝ)^l)≤C*S^2 := by
  obtain ⟨A,C,hA,hC,h⟩ := exists_rate_one_coefficient_asymptotic hd
  let B := (iterationLambda dfix 1)^(-1/iterationPower dfix)
  have hB : 0<B := Real.rpow_pos_of_pos (iterationLambda_pos dfix (by norm_num)) _
  have hp : 0 < iterationPower dfix := by linarith only [(iterationPower_bounds dfix).1]
  have hlim : Tendsto (fun l : ℕ => C*(Real.log ((2:ℝ)^l))^(-A)) atTop (𝓝 0) := by
    have hlog := Real.tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
    simpa only [mul_zero,Function.comp_apply] using
      (tendsto_const_nhds (x:=C)).mul ((tendsto_rpow_neg_atTop hA).comp hlog)
  have hsmall := (tendsto_order.1 hlim).2 (B/2) (by positivity)
  let D := 1+(2/B)^iterationPower dfix
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  filter_upwards [h,hsmall,eventually_ge_atTop (1:ℕ)] with l hl he hll
  dsimp only at hl ⊢
  let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
  let L := Real.log ((2:ℝ)^l)
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  have hL : 0<L := by dsimp [L]; rw [Real.log_pow]; positivity
  have hr : B/2 ≤ S/L^(1/iterationPower dfix) := by
    have hh := hl.2
    change |S/L^(1/iterationPower dfix)-B|≤_ at hh
    have hz := (abs_le.mp hh).1
    linarith only [hz,he]
  have hpow : L^(1/iterationPower dfix) ≤ (2/B)*S := by
    have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mp hr
    rw [show (2/B)*S=S/(B/2) by field_simp]
    exact (le_div_iff₀ (show 0<B/2 by positivity)).2 (by rwa [mul_comm])
  have hLL := Real.rpow_le_rpow (Real.rpow_nonneg hL.le _) hpow hp.le
  rw [← Real.rpow_mul hL.le,one_div_mul_cancel hp.ne',Real.rpow_one,Real.mul_rpow (by positivity) (by linarith : 0≤S)] at hLL
  have hS1 : 1≤S^iterationPower dfix := Real.one_le_rpow hS hp.le
  have hres : 1+L≤D*S^iterationPower dfix := by
    dsimp [D]
    nlinarith only [hLL,hS1]
  rcases hd with rfl|rfl
  · simpa only [iterationPower,if_true] using hres
  · simpa only [iterationPower,show ¬(3:ℕ)=2 by decide,if_false,Real.rpow_two] using hres

end OrientedLines
