module
public import OrientedLines.Model.MixedBracketCurrent

/-! # Predictable covariation with a free direction -/
@[expose] public section
open MeasureTheory Filter Finset
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {dfix R : ℕ} [NeZero R]

omit [NeZero R] in
noncomputable def shiftedFreeCrossCurrent (u : ShiftedEnvironment dfix R→ℝ) (j k : Axis)
    (w : ShiftedEnvironment dfix R) : ℝ :=
  if k=j then -(u w+u (shiftedTranslate (unitVec j) w))/2 else 0

omit [NeZero R] in
theorem shiftedRewardRate_mixed_eq (u : ShiftedEnvironment dfix R→ℝ)
    (p : Axis→ℝ) (j : Axis) (hj : dfix ≤ j.val) (hp : p j=0) (w : ShiftedEnvironment dfix R) :
    shiftedRewardRate (fun w c=>shiftedProjectedCorrectedReward p u w c*
      shiftedProjectedCorrectedReward (Pi.single j 1) (fun _=>0) w c) w=
        shiftedCurrentDivergence (shiftedFreeCrossCurrent u j) w := by
  classical
  unfold shiftedRewardRate shiftedCurrentDivergence
  rw [Fintype.sum_prod_type,Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · rw [Fintype.sum_bool]
      have hd : drift w.1 0 j=0 := by simp [drift,not_lt.mpr hj]
      simp only [shiftedProjectedCorrectedReward,projectedDisplacement_jump,hp,Pi.single_eq_same,
        mul_zero,zero_add,add_zero,sub_zero,jumpRate,hd,Int.cast_zero,sgn,shiftedFreeCrossCurrent,if_true,
        shiftedTranslate_comp]
      simp [spatialJump,sgn,shiftedTranslate_zero]
      ring
    · intro k _ hk
      simp [shiftedFreeCrossCurrent,hk]
    · simp
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro b _
    simp [shiftedProjectedCorrectedReward,projectedDisplacement_jump,Pi.single_eq_of_ne hk]
  · simp

omit [NeZero R] in
theorem shiftedRewardRate_free_eq (i j : Axis) (hi : dfix ≤ i.val)
    (w : ShiftedEnvironment dfix R) :
    shiftedRewardRate (fun w c=>shiftedProjectedCorrectedReward (Pi.single i 1) (fun _=>0) w c*
      shiftedProjectedCorrectedReward (Pi.single j 1) (fun _=>0) w c) w=if i=j then 1 else 0 := by
  classical
  unfold shiftedRewardRate
  rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
  · rw [Fintype.sum_bool]
    have hd : drift w.1 0 i=0 := by simp [drift,not_lt.mpr hi]
    by_cases h : i=j
    · subst j
      norm_num [shiftedProjectedCorrectedReward,projectedDisplacement_jump,jumpRate,sgn,hd]
    · simp [shiftedProjectedCorrectedReward,projectedDisplacement_jump,Pi.single_eq_of_ne h,h]
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro b _
    simp [shiftedProjectedCorrectedReward,projectedDisplacement_jump,Pi.single_eq_of_ne hk]
  · simp

theorem shiftedFreeCrossCurrent_memLp (u : ShiftedEnvironment dfix R→ℝ)
    (hu : MemLp u 2 (shiftedEnvironmentLaw R dfix)) (j k : Axis) :
    MemLp (shiftedFreeCrossCurrent u j k) 2 (shiftedEnvironmentLaw R dfix) := by
  by_cases h : k=j
  · subst k
    have h := ((hu.add (hu.comp_measurePreserving (measurePreserving_shiftedTranslate (unitVec j)))).neg).const_mul (2:ℝ)⁻¹
    convert h using 1
    funext w
    simp [shiftedFreeCrossCurrent,div_eq_mul_inv]
    ring
  · have he : shiftedFreeCrossCurrent u j k=(fun _ : ShiftedEnvironment dfix R=>(0:ℝ)) := by
      funext w; simp [shiftedFreeCrossCurrent,h]
    rw [he]
    exact memLp_const 0

theorem lintegral_shiftedFreeCrossCurrent_sq_le (u : ShiftedEnvironment dfix R→ℝ)
    (hu : Measurable u) (j : Axis) :
    (∑ k : Axis,∫⁻ w,ENNReal.ofReal (shiftedFreeCrossCurrent u j k w^2) ∂shiftedEnvironmentLaw R dfix)≤
      ∫⁻ w,ENNReal.ofReal (u w^2) ∂shiftedEnvironmentLaw R dfix := by
  classical
  rw [Finset.sum_eq_single j]
  · simp only [shiftedFreeCrossCurrent,if_true]
    calc
      _ ≤ ∫⁻ w,ENNReal.ofReal ((u w^2+u (shiftedTranslate (unitVec j) w)^2)/2) ∂shiftedEnvironmentLaw R dfix := by
        apply lintegral_mono
        intro w
        apply ENNReal.ofReal_le_ofReal
        nlinarith only [sq_nonneg (u w-u (shiftedTranslate (unitVec j) w))]
      _ = _ := by
        have he (w : ShiftedEnvironment dfix R) : ENNReal.ofReal ((u w^2+u (shiftedTranslate (unitVec j) w)^2)/2)=
            ENNReal.ofReal (2:ℝ)⁻¹*(ENNReal.ofReal (u w^2)+ENNReal.ofReal (u (shiftedTranslate (unitVec j) w)^2)) := by
          rw [←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        simp_rw [he]
        have ht : (∫⁻ w,ENNReal.ofReal (u (shiftedTranslate (unitVec j) w)^2) ∂shiftedEnvironmentLaw R dfix)=
            ∫⁻ w,ENNReal.ofReal (u w^2) ∂shiftedEnvironmentLaw R dfix :=
          (measurePreserving_shiftedTranslate (unitVec j)).lintegral_comp
            (show Measurable (fun w=>ENNReal.ofReal (u w^2)) from ENNReal.measurable_ofReal.comp (hu.pow_const 2))
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (f:=fun w=>ENNReal.ofReal (u w^2)) (ENNReal.measurable_ofReal.comp (hu.pow_const 2)),
          ht,←two_mul,←mul_assoc,←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by positivity)]
        norm_num
  · intro k _ hk
    simp [shiftedFreeCrossCurrent,hk]
  · simp

omit [NeZero R] in
theorem exists_mixed_free_bracket_tail (hd : dfix=2∨dfix=3) (A : ℕ) (m : ℝ≥0) (hm : 1≤m)
    {ε : ℝ} (he : 0<ε) :
    ∃ C>0, ∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      ∀ i j : Axis,i.val<dfix → dfix ≤ j.val →
        let p : Axis→ℝ := Pi.single i 1
        let u := shiftedCorrector (R:=R) κ (p,s • p)
        let f := shiftedRewardRate (fun w c=>shiftedProjectedCorrectedReward p u w c*
          shiftedProjectedCorrectedReward (Pi.single j 1) (fun _=>0) w c)
        shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
          ε*a*Real.sqrt T< |walkOccupation (fun z=>f (shiftedTranslate z (q.1.1,q.2))) t q.1.2|}≤
          ENNReal.ofReal (C*(R:ℝ)^2/T) := by
  obtain ⟨B,hB,htrans⟩ := exists_dyadic_transport_moments hd
  obtain ⟨D,hD,hnorm⟩ := exists_mixed_normalization_bounds hd A
  obtain ⟨β,H,hβ,hβ',hH,hdef⟩ := exists_mixed_defect_power_decay hd A
  have hm₀ : 0<(m:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hm)
  refine ⟨72*(m:ℝ)*B*(1+H)*D/ε^2,by positivity,?_⟩
  filter_upwards [(tendsto_mixedCutoffIndex A).eventually htrans,hnorm,hdef,eventually_gt_atTop (1:ℝ)] with T htrans hnorm hdef hT
  dsimp only at htrans hnorm hdef ⊢
  let l := mixedCutoffIndex A T
  let R := 2^l
  let : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let k := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l
  let κ := multiplierPlaquette k
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  let ν := shiftedEnvironmentLaw R dfix
  have hT₀ : 0<T := by linarith
  have ha : 0<a := Real.sqrt_pos.2 (mul_pos hT₀ (Real.rpow_pos_of_pos (Real.log_pos hT) _))
  have hs : 1≤s := dyadicDiffusivity_ge _ _ _
  have hs₀ : 0<s := by linarith
  have hR : 0<(R:ℝ) := by positivity
  intro i j hi hj
  let p : Axis→ℝ := Pi.single i 1
  let u := shiftedCorrector (R:=R) κ (p,s • p)
  let V := shiftedFreeCrossCurrent u j
  have hum : Measurable u := measurable_shiftedCorrector κ (measurable_multiplierPlaquette k) _
  have hu : MemLp u 2 ν := (htrans i hi).1
  have hVm (j' : Axis) : Measurable (V j') := by
    by_cases h : j'=j
    · subst j'
      have hfun : V j=(fun w=> -(u w+u (shiftedTranslate (unitVec j) w))/2) := by funext w; simp [V,shiftedFreeCrossCurrent]
      rw [hfun]
      exact (hum.add (hum.comp (measurePreserving_shiftedTranslate (unitVec j)).measurable)).neg.div_const (2:ℝ)
    · have hfun : V j'=(fun _ : ShiftedEnvironment dfix R=>(0:ℝ)) := by funext w; simp [V,shiftedFreeCrossCurrent,h]
      rw [hfun]
      exact measurable_const
  have hVI := shiftedFreeCrossCurrent_memLp u hu j
  have huI := (memLp_two_iff_integrable_sq hum.aestronglyMeasurable).1 hu
  have hδ : dyadicDefect (show 0<dfix by omega) zero_lt_one l≤H :=
    hdef.trans (mul_le_of_le_one_right hH.le (Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)))
  have hmoment : (∫ w,u w^2 ∂ν)≤B*(1+H)*(R:ℝ)^2*s := by
    have h := (htrans i hi).2.2.1
    let v := cutoffLowDrift (lineStreamDiagonal dfix s 1)
      (fun j=>ballComplCutoff (T:=2*Real.pi) (lineStreamDiagonal_pos (dfix:=dfix) hs₀ zero_lt_one j)
        (inv_pos.mpr (show 0<(2:ℝ)^l by positivity)))
    let d := shiftedTransportDensity v u
    have hd : 0≤∫ w,d w ∂ν := integral_nonneg fun w=>Finset.sum_nonneg fun _ _=>add_nonneg (sq_nonneg _) (sq_nonneg _)
    change (∫ w,u w^2 ∂ν)/(R:ℝ)^2+(∫ w,d w ∂ν)≤B*(1+s*dyadicDefect (show 0<dfix by omega) zero_lt_one l) at h
    have h' := (div_le_iff₀ (sq_pos_of_pos hR)).1 (show (∫ w,u w^2 ∂ν)/(R:ℝ)^2≤B*(1+s*dyadicDefect (show 0<dfix by omega) zero_lt_one l) by linarith only [h,hd])
    have h'' := mul_le_mul_of_nonneg_left hδ hs₀.le
    have hb : 1+s*dyadicDefect (show 0<dfix by omega) zero_lt_one l≤(1+H)*s := by linarith
    nlinarith only [h',mul_le_mul_of_nonneg_right hb (show 0≤B*(R:ℝ)^2 by positivity)]
  have hlin := lintegral_shiftedFreeCrossCurrent_sq_le u hum j
  rw [←ofReal_integral_eq_lintegral_ofReal huI (Eventually.of_forall fun _=>sq_nonneg _)] at hlin
  have hlin' := hlin.trans (ENNReal.ofReal_le_ofReal hmoment)
  have ht := measure_shifted_current_occupation_tail_le V hVm hVI (T.toNNReal*m)
    (show 0<ε*a*Real.sqrt T by positivity)
  have hp : p j=0 := by
    apply Pi.single_eq_of_ne
    intro h; subst j; omega
  rw [show shiftedRewardRate (fun w c=>shiftedProjectedCorrectedReward p u w c*
    shiftedProjectedCorrectedReward (Pi.single j 1) (fun _=>0) w c)=shiftedCurrentDivergence V from
      funext (shiftedRewardRate_mixed_eq u p j hj hp)]
  refine ht.trans ((ENNReal.div_le_div_right (mul_le_mul_right hlin' _) _).trans ?_)
  rw [show ((T.toNNReal*m:ℝ≥0):ℝ≥0∞)=ENNReal.ofReal (T*(m:ℝ)) by
      rw [←ENNReal.ofReal_coe_nnreal,NNReal.coe_mul,Real.coe_toNNReal T hT₀.le],
      show (72:ℝ≥0∞)=ENNReal.ofReal 72 by norm_num,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_div_of_pos (show 0<(ε*a*Real.sqrt T)^2 by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change 72*(T*(m:ℝ))*(B*(1+H)*(R:ℝ)^2*s)/(ε*a*Real.sqrt T)^2 ≤
    (72*(m:ℝ)*B*(1+H)*D/ε^2)*(R:ℝ)^2/T
  rw [mul_pow,mul_pow,Real.sq_sqrt hT₀.le]
  have hn : T*s≤D*a^2 := hnorm.1
  have h := mul_le_mul_of_nonneg_left hn (show 0≤72*(m:ℝ)*B*(1+H)*(R:ℝ)^2 by positivity)
  calc
    _ = (72*(m:ℝ)*B*(1+H)*(R:ℝ)^2*(T*s))/(ε^2*a^2*T) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by field_simp

end OrientedLines
