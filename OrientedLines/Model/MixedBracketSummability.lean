module
public import OrientedLines.Model.MixedBracketPolarization
public import OrientedLines.Model.MixedSummability

/-! # Dyadic summability of the oriented bracket probabilities -/
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete Analysis

theorem tsum_mixed_projected_bracket_tail_lt_top {dfix : ℕ} (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε)
    (p : Axis→ℝ) (hp : (∑ j,p j^2)≤4) (hp₀ : ∀ j : Axis,dfix≤j.val→p j=0) :
    (∑' n : ℕ,
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let b := if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)
      let P : Datum 3 := (p,s • p)
      shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
        ε< |walkOccupation (fun z=>shiftedBracketDensity κ P (shiftedTranslate z (q.1.1,q.2))) t q.1.2/a^2-
          (t:ℝ)/T*b*(∑ j,p j^2)|})<∞ := by
  obtain ⟨C,hC,h⟩ := exists_mixed_projected_bracket_tail hd A hA m hm he
  have hdy := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  refine tsum_ennreal_lt_top_of_eventually_le _ (fun _=>measure_ne_top _ _)
    ((summable_mixed_dyadic_inv_pow_twelve hd A).mul_left C) ?_
  filter_upwards [hdy.eventually h] with n hn
  exact ⟨by positivity,hn p hp hp₀⟩
theorem tsum_mixed_oriented_cross_tail_lt_top {dfix : ℕ} (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε)
    (p q : Axis→ℝ) (hp : (∑ j,p j^2)≤1) (hq : (∑ j,q j^2)≤1)
    (hp₀ : ∀ j : Axis,dfix ≤ j.val→p j=0) (hq₀ : ∀ j : Axis,dfix ≤ j.val→q j=0) :
    (∑' n : ℕ,
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let b := if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)
      let P : Datum 3 := (p,s • p)
      let Q : Datum 3 := (q,s • q)
      let f := shiftedRewardRate (fun w c=>shiftedProjectedCorrectedReward p (shiftedCorrector κ P) w c*
        shiftedProjectedCorrectedReward q (shiftedCorrector κ Q) w c)
      shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
        ε< |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))) t z.1.2/a^2-
          (t:ℝ)/T*b*(∑ j,p j*q j)|})<∞ := by
  obtain ⟨C,hC,h⟩ := exists_mixed_oriented_cross_tail hd A hA m hm he
  have hdy := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  refine tsum_ennreal_lt_top_of_eventually_le _ (fun _=>measure_ne_top _ _)
    ((summable_mixed_dyadic_inv_pow_twelve hd A).mul_left C) ?_
  filter_upwards [hdy.eventually h] with n hn
  exact ⟨by positivity,hn p q hp hq hp₀ hq₀⟩

theorem tsum_mixed_free_bracket_tail_lt_top {dfix : ℕ} (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε)
    (i j : Axis) (hi : i.val<dfix) (hj : dfix ≤ j.val) :
    (∑' n : ℕ,
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let p : Axis→ℝ := Pi.single i 1
      let u := shiftedCorrector (R:=R) κ (p,s • p)
      let f := shiftedRewardRate (fun w c=>shiftedProjectedCorrectedReward p u w c*
        shiftedProjectedCorrectedReward (Pi.single j 1) (fun _=>0) w c)
      shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
        ε*a*Real.sqrt T< |walkOccupation (fun z=>f (shiftedTranslate z (q.1.1,q.2))) t q.1.2|})<∞ := by
  obtain ⟨C,hC,h⟩ := exists_mixed_free_bracket_tail hd A m hm he
  have hdy := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  refine tsum_ennreal_lt_top_of_eventually_le _ (fun _=>measure_ne_top _ _)
    ((summable_mixed_dyadic_inv_pow_twelve hd A).mul_left C) ?_
  filter_upwards [hdy.eventually h,hdy.eventually (eventually_mixedCutoff_occupation_scale (show 0<dfix by omega) A hA)] with n hn hcut
  refine ⟨by positivity,(hn i j hi hj).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A ((2:ℝ)^n))
  have hs : 1≤s := dyadicDiffusivity_ge _ _ _
  have hcut' : (((2:ℕ)^mixedCutoffIndex A ((2:ℝ)^n):ℕ):ℝ)^2/(2:ℝ)^n≤(s^204)⁻¹ := by push_cast;exact hcut
  apply le_trans (b:=C*(s^204)⁻¹)
  · simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hcut' hC.le
  · exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hs (by decide))) hC.le

end OrientedLines
