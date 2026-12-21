module
public import OrientedLines.Model.MixedDriftTail

/-! # The divergence term in the bracket density -/
@[expose] public section
open MeasureTheory Filter Finset Set
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {dfix R : ℕ} [NeZero R]

theorem measure_shifted_current_occupation_tail_le
    (V : Axis→ShiftedEnvironment dfix R→ℝ) (hV : ∀ j,Measurable (V j))
    (hI : ∀ j,MemLp (V j) 2 (shiftedEnvironmentLaw R dfix))
    (S : ℝ≥0) {a : ℝ} (ha : 0<a) :
    shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤S,
      a< |walkOccupation (fun z=>shiftedCurrentDivergence V (shiftedTranslate z (q.1.1,q.2))) t q.1.2|}≤
      (72*(S:ℝ≥0∞)*∑ j : Axis,∫⁻ w,ENNReal.ofReal (V j w^2) ∂shiftedEnvironmentLaw R dfix)/ENNReal.ofReal (a^2) := by
  have hm : Measurable (shiftedCurrentDivergence V) := Finset.measurable_sum _ fun j _=>
    ((hV j).comp (measurePreserving_shiftedTranslate _).measurable).sub (hV j)
  exact (measure_shifted_occupation_tail_le _ hm S ha).trans
    (ENNReal.div_le_div_right (lintegral_shifted_currentDivergenceRunningSquare_le V hV hI S) _)

omit [NeZero R] in
theorem exists_mixed_bracketCurrent_tail (hd : dfix=2∨dfix=3) (A : ℕ)
    (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε) :
    ∃ C>0, ∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      ∀ p : Axis→ℝ,(∑ i,p i^2)≤4 → (∀ i : Axis,dfix ≤ i.val → p i=0) →
        let P : Datum 3 := (p,s • p)
        let V := fun j (w : ShiftedEnvironment dfix R)=> -(drift w.1 0 j:ℝ)*shiftedCorrectedGradient κ P w j^2/2
        shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
          ε*a^2< |walkOccupation (fun z=>shiftedCurrentDivergence V (shiftedTranslate z (q.1.1,q.2))) t q.1.2|}≤
          ENNReal.ofReal (C*(R:ℝ)^2/T*s^4) := by
  obtain ⟨B,hB,hfour⟩ := exists_shifted_corrected_gradient_and_residual_four hd
  obtain ⟨D,hD,hnorm⟩ := exists_mixed_normalization_bounds hd A
  have hm₀ : 0<(m:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hm)
  refine ⟨72*(m:ℝ)*B*D^2/ε^2,by positivity,?_⟩
  filter_upwards [(tendsto_mixedCutoffIndex A).eventually hfour,hnorm,eventually_gt_atTop (1:ℝ)] with T hfour hnorm hT
  dsimp only at hfour hnorm ⊢
  let l := mixedCutoffIndex A T
  let R := 2^l
  let : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let k := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l
  let κ := multiplierPlaquette k
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  have hT₀ : 0<T := by linarith
  have ha : 0<a := Real.sqrt_pos.2 (mul_pos hT₀ (Real.rpow_pos_of_pos (Real.log_pos hT) _))
  intro p hp hp₀
  let P : Datum 3 := (p,s • p)
  let F := shiftedCorrectedGradient (R:=R) κ P
  let u := shiftedCorrector (R:=R) κ P
  let V := fun j (w : ShiftedEnvironment dfix R)=> -(drift w.1 0 j:ℝ)*F w j^2/2
  let ν := shiftedEnvironmentLaw R dfix
  have hFm (j : Axis) : Measurable (fun w=>F w j) := by
    have hu := measurable_shiftedCorrector (R:=R) κ (measurable_multiplierPlaquette k) P
    exact (measurable_const.add (hu.comp (measurePreserving_shiftedTranslate _).measurable)).sub hu
  have hVm (j : Axis) : Measurable (V j) :=
    ((((Int.cast_continuous.measurable.comp (measurable_drift 0 j)).comp measurable_fst).neg).mul ((hFm j).pow_const 2)).div_const _
  have hFI : Integrable (fun w=>∑ j : Axis,F w j^4) ν := (hfour p hp hp₀).1.1
  have hle (j : Axis) (w : ShiftedEnvironment dfix R) : V j w^2≤F w j^4 := by
    have hd := pow_le_pow_left₀ (abs_nonneg (drift w.1 0 j:ℝ)) (abs_drift_le w.1 0 j) 2
    rw [sq_abs] at hd
    simp only [one_pow] at hd
    have h := mul_le_mul_of_nonneg_right hd (show 0≤F w j^4 by positivity)
    calc
      V j w^2 = (drift w.1 0 j:ℝ)^2*F w j^4/4 := by dsimp only [V];ring
      _ ≤ F w j^4 := by nlinarith only [h,show 0≤F w j^4 by positivity]
  have hi (j : Axis) : MemLp (V j) 2 ν := by
    apply (memLp_two_iff_integrable_sq (hVm j).aestronglyMeasurable).2
    apply hFI.mono' ((hVm j).pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun w=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (hle j w).trans (single_le_sum (f:=fun j=>F w j^4) (fun _ _=>by positivity) (mem_univ j))
  have hlem : (∑ j : Axis,∫⁻ w,ENNReal.ofReal (V j w^2) ∂ν)≤ENNReal.ofReal (B*(R:ℝ)^2*s^6) := by
    rw [←lintegral_finsetSum (μ:=ν) univ (f:=fun j w=>ENNReal.ofReal (V j w^2))
      (fun j _=>ENNReal.measurable_ofReal.comp ((hVm j).pow_const 2))]
    calc
      _ ≤ ∫⁻ w,ENNReal.ofReal (∑ j : Axis,F w j^4) ∂ν := by
        apply lintegral_mono
        intro w
        change (∑ j : Axis,ENNReal.ofReal (V j w^2))≤ENNReal.ofReal (∑ j : Axis,F w j^4)
        rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg (V j w))]
        exact ENNReal.ofReal_le_ofReal (sum_le_sum fun j _=>hle j w)
      _ = ENNReal.ofReal (∫ w,∑ j : Axis,F w j^4 ∂ν) := by
        rw [ofReal_integral_eq_lintegral_ofReal hFI (Eventually.of_forall fun _=>sum_nonneg fun _ _=>by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hfour p hp hp₀).1.2
  have ht := measure_shifted_current_occupation_tail_le V hVm hi (T.toNNReal*m) (show 0<ε*a^2 by positivity)
  refine ht.trans ((ENNReal.div_le_div_right (mul_le_mul_right hlem _) _).trans ?_)
  rw [show ((T.toNNReal*m:ℝ≥0):ℝ≥0∞)=ENNReal.ofReal (T*(m:ℝ)) by
    rw [←ENNReal.ofReal_coe_nnreal,NNReal.coe_mul,Real.coe_toNNReal T hT₀.le],
    show (72:ℝ≥0∞)=ENNReal.ofReal 72 by norm_num,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_div_of_pos (show 0<(ε*a^2)^2 by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hs₀ : 0<s := dyadicDiffusivity_pos _ _ _
  have hsquare := pow_le_pow_left₀ (show 0≤T*s by positivity) hnorm.1 2
  have hh : T^2*s^2≤D^2*a^4 := by nlinarith only [hsquare]
  change 72*(T*(m:ℝ))*(B*(R:ℝ)^2*s^6)/(ε*a^2)^2≤
    (72*(m:ℝ)*B*D^2/ε^2)*(R:ℝ)^2/T*s^4
  rw [mul_pow,←pow_mul]
  have hmul := mul_le_mul_of_nonneg_left hh (show 0≤72*(m:ℝ)*B*(R:ℝ)^2*s^4 by positivity)
  calc
    _ = (72*(m:ℝ)*B*(R:ℝ)^2*s^4*(T^2*s^2))/(ε^2*a^4*T) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hmul (by positivity)
    _ = _ := by field_simp
end OrientedLines
