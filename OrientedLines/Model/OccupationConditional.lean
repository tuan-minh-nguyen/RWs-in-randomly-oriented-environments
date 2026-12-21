module
public import OrientedLines.Model.OccupationTail
public import OrientedLines.Model.StationaryRestriction

/-! # Conditional finite-line approximation along the actual walk -/
@[expose] public section
open MeasureTheory Set Finset Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Discrete
variable {dfix R : ℕ} [NeZero R]

theorem integral_shiftedCurrentDivergence_eq_zero
    (V : Axis→ShiftedEnvironment dfix R→ℝ)
    (hV : ∀ j,Integrable (V j) (shiftedEnvironmentLaw R dfix)) :
    (∫ w,shiftedCurrentDivergence V w ∂shiftedEnvironmentLaw R dfix)=0 := by
  unfold shiftedCurrentDivergence
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro j hj
    have hMp := measurePreserving_shiftedTranslate (dfix:=dfix) (R:=R) (-unitVec j)
    change (∫ w,(V j ∘ shiftedTranslate (-unitVec j)) w-V j w ∂shiftedEnvironmentLaw R dfix)=0
    rw [integral_sub (hMp.integrable_comp_of_integrable (hV j)) (hV j)]
    have hm : AEStronglyMeasurable (V j) (Measure.map (shiftedTranslate (-unitVec j)) (shiftedEnvironmentLaw R dfix)) := by
      rw [hMp.map_eq]
      exact (hV j).aestronglyMeasurable
    have he := integral_map hMp.measurable.aemeasurable hm
    rw [hMp.map_eq] at he
    change (∫ w,V j (shiftedTranslate (-unitVec j) w) ∂shiftedEnvironmentLaw R dfix)-_=0
    rw [←he,sub_self]
  · intro j hj
    exact ((measurePreserving_shiftedTranslate (-unitVec j)).integrable_comp_of_integrable (hV j)).sub (hV j)

theorem norm_sq_toLp_shifted {b : ShiftedEnvironment dfix R→ℝ}
    (hb : MemLp b 2 (shiftedEnvironmentLaw R dfix)) :
    ‖hb.toLp b‖^2=∫ w,(b w)^2 ∂shiftedEnvironmentLaw R dfix := by
  rw [← real_inner_self_eq_norm_sq,inner_shifted_toLp_eq_integral]
  simp only [pow_two]

/-- Occupation probability with the conditional expectation of the bulk.
This uses the actual centering of the original observable, as in Lemma 6.2. -/
theorem measure_shifted_centered_occupation_conditional_le
    (f b : ShiftedEnvironment dfix R→ℝ)
    (V : Axis→ShiftedEnvironment dfix R→ℝ)
    (h : ∀ w,f w=b w+shiftedCurrentDivergence V w)
    (D : ℝ) (hD : (R:ℝ)≤D) (hb : Measurable b)
    (hb₂ : MemLp b 2 (shiftedEnvironmentLaw R dfix))
    (hV : ∀ j,Measurable (V j))
    (hV₂ : ∀ j,MemLp (V j) 2 (shiftedEnvironmentLaw R dfix))
    (S : ℝ≥0) (hS : 0<S) {a : ℝ} (ha : 0<a) :
    let ν := shiftedEnvironmentLaw R dfix
    let c := ν[b | finiteLineSigma dfix R D]
    shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤S,
      3*a < |walkOccupation (fun x=>f (shiftedTranslate x (q.1.1,q.2))-
        (∫ w,f w ∂ν)) t q.1.2|}≤
    ENNReal.ofReal (107136*(S:ℝ)*D^2*(1+Real.log (1+(S:ℝ)/D^2))*
      (∫ w,(c w)^2 ∂ν)/a^2+
      72*(S:ℝ)*(∫ w,∑ j : Axis,(V j w)^2 ∂ν)/a^2+
      (S:ℝ)*lpNorm (b-c) 1 ν/a) := by
  dsimp only
  let ν := shiftedEnvironmentLaw R dfix
  let c := ν[b | finiteLineSigma dfix R D]
  let e := fun w=>b w-c w
  have hs := finiteLineSigma_le (dfix:=dfix) R D
  have hc : Measurable[finiteLineSigma dfix R D] c := stronglyMeasurable_condExp.measurable
  have hc' : Measurable c := hc.mono hs le_rfl
  have hc₂ : MemLp c 2 ν := hb₂.condExp (by norm_num)
  have he : Measurable e := hb.sub hc'
  have heI : MemLp e 2 ν := hb₂.sub hc₂
  have hVI j := (hV₂ j).integrable (by norm_num)
  have hGI : Integrable (shiftedCurrentDivergence V) ν :=
    integrable_finsetSum _ fun j _=>((measurePreserving_shiftedTranslate _).integrable_comp_of_integrable (hVI j)).sub (hVI j)
  have hm : (∫ w,f w ∂ν)=(∫ w,c w ∂ν) := by
    simp_rw [h]
    rw [integral_add (hb₂.integrable (by norm_num)) hGI,
      integral_shiftedCurrentDivergence_eq_zero V hVI,add_zero,integral_condExp hs]
  have hsplit w : f w-(∫ w,f w ∂ν)=c w-(∫ w,c w ∂ν)+shiftedCurrentDivergence V w+e w := by
    rw [h,hm]
    dsimp [e]
    ring
  have heF : (fun w=>f w-(∫ w,f w ∂ν)) = fun w=>c w-(∫ w,c w ∂ν)+shiftedCurrentDivergence V w+e w := funext hsplit
  change shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤S,
    3*a < |walkOccupation (fun x=>(fun w=>f w-(∫ w,f w ∂ν)) (shiftedTranslate x (q.1.1,q.2))) t q.1.2|}≤_
  rw [heF]
  refine (measure_shifted_occupation_decomposition_le c e V D hD hc hc₂ he hV hV₂ S hS ha).trans_eq ?_
  rw [norm_sq_toLp_shifted hc₂]
  have hVeq (j : Axis) : (∫⁻ w,ENNReal.ofReal ((V j w)^2) ∂ν)=
      ENNReal.ofReal (∫ w,(V j w)^2 ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal (hV₂ j).integrable_sq (Eventually.of_forall fun _=>sq_nonneg _)).symm
  have heq : (∫⁻ w,ENNReal.ofReal |e w| ∂ν)=ENNReal.ofReal (lpNorm (b-c) 1 ν) := by
    rw [lpNorm_one_eq_integral_norm (hb₂.sub hc₂).aestronglyMeasurable]
    simp_rw [Real.norm_eq_abs]
    exact (ofReal_integral_eq_lintegral_ofReal (heI.integrable (by norm_num) |>.abs)
      (Eventually.of_forall fun _=>abs_nonneg _)).symm
  change ENNReal.ofReal (107136*(S:ℝ)*D^2*(1+Real.log (1+(S:ℝ)/D^2))*(∫ w,(c w)^2 ∂ν))/ENNReal.ofReal (a^2)+
    (72*(S:ℝ≥0∞)*∑ j : Axis,∫⁻ w,ENNReal.ofReal ((V j w)^2) ∂ν)/ENNReal.ofReal (a^2)+
    (S:ℝ≥0∞)*(∫⁻ w,ENNReal.ofReal |e w| ∂ν)/ENNReal.ofReal a=_
  simp_rw [hVeq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _=>integral_nonneg fun _=>sq_nonneg _),←integral_finsetSum _ (fun j _=>(hV₂ j).integrable_sq),heq]
  have hL : 0≤Real.log (1+(S:ℝ)/D^2) := Real.log_nonneg (by linarith [show 0≤(S:ℝ)/D^2 by positivity])
  have hA : 0≤107136*(S:ℝ)*D^2*(1+Real.log (1+(S:ℝ)/D^2))*(∫ w,(c w)^2 ∂ν) := by positivity
  have hB : 0≤(∫ w,∑ j : Axis,(V j w)^2 ∂ν) := integral_nonneg fun _=>Finset.sum_nonneg fun _ _=>sq_nonneg _
  rw [←ENNReal.ofReal_div_of_pos (by positivity : 0<a^2),
    show (S:ℝ≥0∞)=ENNReal.ofReal (S:ℝ) by simp,
    show (72:ℝ≥0∞)=ENNReal.ofReal 72 by norm_num,
    ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤72),
    ←ENNReal.ofReal_mul (by positivity : 0≤72*(S:ℝ)),
    ←ENNReal.ofReal_div_of_pos (by positivity : 0<a^2),
    ←ENNReal.ofReal_mul S.coe_nonneg,←ENNReal.ofReal_div_of_pos ha,
    ←ENNReal.ofReal_add (div_nonneg hA (sq_nonneg _)) (div_nonneg (mul_nonneg (by positivity) hB) (sq_nonneg _)),
    ←ENNReal.ofReal_add (add_nonneg (div_nonneg hA (sq_nonneg _)) (div_nonneg (mul_nonneg (by positivity) hB) (sq_nonneg _))) (div_nonneg (mul_nonneg S.coe_nonneg lpNorm_nonneg) ha.le)]
end OrientedLines
