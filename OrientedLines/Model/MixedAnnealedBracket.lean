module
public import OrientedLines.Model.MixedBracketEstimates
public import OrientedLines.Model.MixedMeanEnergy
public import OrientedLines.Model.MixedBracketPolarization
public import OrientedLines.Model.OccupationConditional
public import OrientedLines.Model.ShiftedRewardCompensation
public import OrientedLines.Model.MixedDefectDecay

/-! # Mean of the predictable bracket of the mixed-direction corrected walk -/
@[expose] public section
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {dfix R : ℕ} [NeZero R]

theorem integral_shiftedBracket_error_le
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ) {s : ℝ} (hs : 0<s)
    (p : Axis→ℝ) (hp : ∀ i : Axis,dfix ≤ i.val → p i=0) (hp₂ : (∑ i,p i^2)≤4)
    (hκ : ∀ x i j,Measurable (fun ω=>κ ω x i j)) {b : ℝ} (hb : 0<b) :
    let U := Box.originCube R
    let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
    let d := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumDensity hU (κ ω) (p,s • p))
    let g := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
    let J := fun w i=>(drift w.1 0 i:ℝ)*shiftedCorrectedGradient κ (p,s • p) w i^2
    let q := shiftedBracketDensity (R:=R) κ (p,s • p)
    let μ := shiftedEnvironmentLaw R dfix
    Integrable d μ → Integrable g μ → (∀ i : Axis,Integrable (fun w=>J w i) μ) →
    Measurable q ∧ (∀ w,0≤q w) ∧ Integrable q μ ∧
      |(∫ w,q w ∂μ)-(∫ w,d w ∂μ)/2|≤b*s*(∫ w,g w ∂μ)+(∫ w,d w ∂μ)/b := by
  dsimp only
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  let d := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumDensity hU (κ ω) (p,s • p))
  let g := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
  let F := shiftedCorrectedGradient (R:=R) κ (p,s • p)
  let J := fun w i=>(drift w.1 0 i:ℝ)*F w i^2
  let q := shiftedBracketDensity (R:=R) κ (p,s • p)
  let μ := shiftedEnvironmentLaw R dfix
  let e := fun w=>q w-d w/2+shiftedDivergence J w/2
  intro hd hg hJ
  change Integrable d μ at hd
  change Integrable g μ at hg
  change ∀ i : Axis,Integrable (fun w=>J w i) μ at hJ
  have hu := measurable_shiftedCorrector (R:=R) κ hκ (p,s • p)
  have hFm (i : Axis) : Measurable (fun w=>F w i) :=
    (measurable_const.add (hu.comp (measurePreserving_shiftedTranslate _).measurable)).sub hu
  have hφ (i : Axis) : Measurable (fun w : ShiftedEnvironment dfix R=>(drift w.1 0 i:ℝ)) :=
    (Int.cast_continuous.measurable.comp (measurable_drift 0 i)).comp measurable_fst
  have hqm : Measurable q := by
    unfold q shiftedBracketDensity
    exact (Finset.measurable_sum _ fun i _=>((measurable_const.add (hφ i)).mul ((hFm i).pow_const 2)).add
      ((measurable_const.sub (hφ i)).mul (((hFm i).comp (measurePreserving_shiftedTranslate _).measurable).pow_const 2))).div_const _
  have hq₀ (w : ShiftedEnvironment dfix R) : 0≤q w := by
    unfold q shiftedBracketDensity
    apply div_nonneg _ (by norm_num)
    apply sum_nonneg
    intro i hi
    have hb := abs_le.mp (abs_drift_le w.1 0 i)
    exact add_nonneg (mul_nonneg (by linarith only [hb.1]) (sq_nonneg _))
      (mul_nonneg (by linarith only [hb.2]) (sq_nonneg _))
  have hdiv : Integrable (shiftedDivergence J) μ := by
    unfold shiftedDivergence
    exact integrable_finsetSum _ fun i _=>((measurePreserving_shiftedTranslate (-unit i)).integrable_comp_of_integrable (hJ i)).sub (hJ i)
  have hdivmean : (∫ w,shiftedDivergence J w ∂μ)=0 :=
    integral_shiftedCurrentDivergence_eq_zero (fun i w=>J w i) hJ
  have he : ∀ w,|e w|≤b*s*g w+d w/b := by
    intro w
    obtain ⟨x,hx,hx'⟩ := shiftedBracket_error_bound (R:=R) κ hs p hp hp₂ w
    have hx'' : e w=x := by
      change q w-d w/2+shiftedDivergence J w/2=x
      change q w=d w/2-shiftedDivergence J w/2+x at hx
      linarith only [hx]
    have hg₀ : 0≤g w := shiftedVertexDensity_nonneg _ (fun ω x i _=>U.localDefectDensity_nonneg hU (κ ω) _ x i) w
    have hd₀ : 0≤d w := shiftedVertexDensity_nonneg _ (fun ω x i _=>by simp only [Box.localDatumDensity,Pi.add_apply,Pi.mul_apply]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) w
    have h1 : (b*(s*g w))*(d w/b)=s*g w*d w := by field_simp
    have h2 := sq_nonneg (b*(s*g w)-d w/b)
    have h3 : Real.sqrt (s*g w*d w)≤(b*(s*g w)+d w/b)/2 := Real.sqrt_le_iff.mpr
      ⟨by positivity,by nlinarith only [h1,h2]⟩
    rw [hx'']
    change |x|≤_
    change |x|≤2*Real.sqrt (s*g w*d w) at hx'
    nlinarith only [hx',h3]
  have heI : Integrable e μ := by
    refine ((hg.const_mul (b*s)).add (hd.div_const b)).mono' ?_ ?_
    · exact (hqm.aestronglyMeasurable.sub (hd.div_const 2).aestronglyMeasurable).add (hdiv.div_const 2).aestronglyMeasurable
    · exact Eventually.of_forall fun w=>by rw [Real.norm_eq_abs]; exact he w
  have hqI : Integrable q μ := by
    have heq : q=(fun w=>d w/2-shiftedDivergence J w/2+e w) := by
      funext w; dsimp only [e]; ring
    rw [heq]
    exact ((hd.div_const 2).sub (hdiv.div_const 2)).add heI
  refine ⟨hqm,hq₀,hqI,?_⟩
  have hmean : (∫ w,e w ∂μ)=(∫ w,q w ∂μ)-(∫ w,d w ∂μ)/2 := by
    unfold e
    rw [integral_add (f:=fun w=>q w-d w/2) (g:=fun w=>shiftedDivergence J w/2) (hqI.sub (hd.div_const 2)) (hdiv.div_const 2),
      integral_sub (f:=q) (g:=fun w=>d w/2) hqI (hd.div_const 2),integral_div,integral_div,hdivmean,zero_div,add_zero]
  rw [←hmean]
  calc
    _ ≤ ∫ w,|e w| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ w,b*s*g w+d w/b ∂μ := integral_mono heI.abs ((hg.const_mul (b*s)).add (hd.div_const b)) he
    _ = _ := by rw [integral_add (hg.const_mul (b*s)) (hd.div_const b),integral_const_mul,integral_div]


theorem exists_mixed_annealed_bracket_mean_bound (hd : dfix=2∨dfix=3) :
    ∃ β C : ℝ,0<β ∧ 0<C ∧ ∀ᶠ l : ℕ in atTop,
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      ∀ p : Axis→ℝ,(∑ j,p j^2)≤4 → (∀ j : Axis,dfix≤j.val → p j=0) →
        let q := shiftedBracketDensity (R:=R) κ (p,s • p)
        let μ := shiftedEnvironmentLaw R dfix
        Measurable q ∧ (∀ w,0≤q w) ∧ Integrable q μ ∧
          |(∫ w,q w ∂μ)/s-∑ j,p j^2|≤C*s^(-β/2) := by
  obtain ⟨β,H,hβ,_,hH,hdef⟩ := exists_dyadic_defect_power_decay hd
  obtain ⟨_,_,hmean⟩ := exists_stationary_dyadic_energy hd
  obtain ⟨_,_,hgmean⟩ := exists_stationary_dyadic_defect hd
  obtain ⟨_,_,hfour⟩ := exists_shifted_corrected_gradient_and_residual_four hd
  refine ⟨β,8+7*H,hβ,by positivity,?_⟩
  filter_upwards [hdef,hmean,hgmean,hfour] with l hdef hmean hgmean hfour
  dsimp only at hmean hgmean hfour ⊢
  let R := 2^l
  let : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let k := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l
  let κ := multiplierPlaquette k
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  let δ := dyadicDefect (show 0<dfix by omega) zero_lt_one l
  let b := s^(β/2)
  have hs : 0<s := dyadicDiffusivity_pos _ _ _
  have hs₁ : 1≤s := dyadicDiffusivity_ge _ _ _
  have hb : 0<b := Real.rpow_pos_of_pos hs _
  have hδ : 0≤δ := dyadicDefect_nonneg _ _ _
  have hδH : δ≤H := hdef.trans (by
    change H*s^(-β)≤H
    have h := Real.rpow_le_rpow_of_exponent_le hs₁ (show -β≤0 by linarith)
    rw [Real.rpow_zero] at h
    nlinarith only [mul_le_mul_of_nonneg_left h hH.le])
  intro p hp hp₀
  let P : Datum 3 := (p,s • p)
  let ν := shiftedEnvironmentLaw R dfix
  let d := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumDensity hU (κ ω) P)
  let g := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
  let F := shiftedCorrectedGradient (R:=R) κ P
  let q := shiftedBracketDensity (R:=R) κ P
  let J := fun w i=>(drift w.1 0 i:ℝ)*F w i^2
  let L := ∫ w,d w ∂ν
  have hdatum : CorrectorDatum dfix s p (s • p) := Or.inl ⟨hp,hp₀,rfl⟩
  have hdI : Integrable d ν := (hmean p (s • p) hdatum).2.1
  have hgI : Integrable g ν := hgmean.2.1
  have hgM : (∫ w,g w ∂ν)=δ := hgmean.2.2.2.2.2.2
  have hMeq := (hmean p (s • p) hdatum).2.2.2.2.2.2
  have hL := dyadic_physical_mean_bounds (show 0<dfix by omega) l p hp₀
  dsimp only at hL
  change L=_ at hMeq
  rw [←hMeq] at hL
  have hL₀ : 0≤L/2-s*(∑ j,p j^2) := hL.1
  have hL₁ : L/2-s*(∑ j,p j^2)≤2*s*δ := by
    nlinarith only [hL.2,mul_le_mul_of_nonneg_left hp (show 0≤s*δ by positivity)]
  have hL₂ : L≤(8+4*H)*s := by
    nlinarith only [hL₁,mul_le_mul_of_nonneg_left hp hs.le,mul_le_mul_of_nonneg_left hδH hs.le]
  have hFm (j : Axis) : Measurable (fun w=>F w j) := by
    have hu := measurable_shiftedCorrector (R:=R) κ (measurable_multiplierPlaquette k) P
    exact (measurable_const.add (hu.comp (measurePreserving_shiftedTranslate _).measurable)).sub hu
  have hJm (j : Axis) : Measurable (fun w=>J w j) :=
    (((Int.cast_continuous.measurable.comp (measurable_drift 0 j)).comp measurable_fst).mul ((hFm j).pow_const 2))
  have hFI : Integrable (fun w=>∑ j : Axis,F w j^4) ν := (hfour p hp hp₀).1.1
  have hJ₂ (j : Axis) : MemLp (fun w=>J w j) 2 ν := by
    apply (memLp_two_iff_integrable_sq (hJm j).aestronglyMeasurable).2
    apply hFI.mono' ((hJm j).pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun w=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hd := pow_le_pow_left₀ (abs_nonneg (drift w.1 0 j:ℝ)) (abs_drift_le w.1 0 j) 2
      rw [sq_abs,one_pow] at hd
      refine le_trans ?_ (single_le_sum (f:=fun j=>F w j^4) (fun _ _=>by positivity) (mem_univ j))
      change ((drift w.1 0 j:ℝ)*F w j^2)^2≤F w j^4
      nlinarith only [mul_le_mul_of_nonneg_right hd (show 0≤F w j^4 by positivity)]
  have hJ (j : Axis) : Integrable (fun w=>J w j) ν := (hJ₂ j).integrable (by norm_num)
  obtain ⟨hqm,hq₀,hqI,herr⟩ := integral_shiftedBracket_error_le (R:=R) κ hs p hp₀ hp
    (measurable_multiplierPlaquette k) hb hdI hgI hJ
  change |(∫ w,q w ∂ν)-L/2|≤b*s*(∫ w,g w ∂ν)+L/b at herr
  rw [hgM] at herr
  refine ⟨hqm,hq₀,hqI,?_⟩
  have heq : (∫ w,q w ∂ν)/s-∑ j,p j^2=((∫ w,q w ∂ν)-s*(∑ j,p j^2))/s := by field_simp
  change |(∫ w,q w ∂ν)/s-∑ j,p j^2|≤_
  rw [heq,abs_div,abs_of_pos hs,div_le_iff₀ hs]
  have hTri : |(∫ w,q w ∂ν)-s*(∑ j,p j^2)|≤|(∫ w,q w ∂ν)-L/2|+|L/2-s*(∑ j,p j^2)| := by
    have hEq : (∫ w,q w ∂ν)-s*(∑ j,p j^2)=((∫ w,q w ∂ν)-L/2)+(L/2-s*(∑ j,p j^2)) := by ring
    rw [hEq]
    exact abs_add_le _ _
  have hpow : s^(-β)≤s^(-β/2) := Real.rpow_le_rpow_of_exponent_le hs₁ (by linarith)
  have hbpow : b*s^(-β)=s^(-β/2) := by
    dsimp [b]; rw [←Real.rpow_add hs]; congr 1; ring
  have hbinv : b⁻¹=s^(-β/2) := by
    dsimp [b]; rw [←Real.rpow_neg hs.le]; congr 1; ring
  have hB : b*s*δ≤H*s*s^(-β/2) := by
    have hd : δ≤H*s^(-β) := hdef
    calc
      _ ≤ b*s*(H*s^(-β)) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by rw [←hbpow]; ring
  have hD : L/b≤(8+4*H)*s*s^(-β/2) := by
    rw [div_eq_mul_inv,hbinv]
    exact mul_le_mul_of_nonneg_right hL₂ (by positivity)
  have hE : 2*s*δ≤2*H*s*s^(-β/2) := by
    have hh := (show δ≤H*s^(-β) from hdef).trans (mul_le_mul_of_nonneg_left hpow hH.le)
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤2*s by positivity)]
  rw [abs_of_nonneg hL₀] at hTri
  nlinarith only [hTri,herr,hL₁,hB,hD,hE]

theorem integral_shifted_stationaryOccupation_nonneg (f : ShiftedEnvironment dfix R→ℝ)
    (hf : Measurable f) (h₀ : ∀ w,0≤f w) (hI : Integrable f (shiftedEnvironmentLaw R dfix)) (S : ℝ≥0) :
    let F := fun q : ShiftedWalkSpace dfix R=>walkOccupation (fun z=>f (shiftedTranslate z (q.1.1,q.2))) S q.1.2
    Integrable F (shiftedAnnealedLaw dfix R) ∧
      (∫ q,F q ∂shiftedAnnealedLaw dfix R)=(S:ℝ)*(∫ w,f w ∂shiftedEnvironmentLaw R dfix) := by
  dsimp only
  let F := fun q : ShiftedWalkSpace dfix R=>walkOccupation (fun z=>f (shiftedTranslate z (q.1.1,q.2))) S q.1.2
  have hF : Measurable F := measurable_shifted_stationaryOccupation f hf S
  have hF₀ (q : ShiftedWalkSpace dfix R) : 0≤F q := by
    simpa only [F,walkOccupation_zero] using
      walkOccupation_mono (fun z=>f (shiftedTranslate z (q.1.1,q.2))) (fun _=>h₀ _) (show (0:ℝ≥0)≤S from bot_le) q.1.2
  have he := lintegral_shifted_stationaryOccupation f hf h₀ S
  change (∫⁻ q,ENNReal.ofReal (F q) ∂shiftedAnnealedLaw dfix R)=_ at he
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall h₀),
    ←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_mul S.coe_nonneg] at he
  have hFI : Integrable F (shiftedAnnealedLaw dfix R) := ⟨hF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF₀)).2 (he ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hFI,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hFI (Eventually.of_forall hF₀)] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hF₀) (mul_nonneg S.coe_nonneg (integral_nonneg h₀))).1 he

theorem integral_shifted_stationaryOccupation (f : ShiftedEnvironment dfix R→ℝ)
    (hf : Measurable f) (hI : Integrable f (shiftedEnvironmentLaw R dfix)) (S : ℝ≥0) :
    let F := fun q : ShiftedWalkSpace dfix R=>walkOccupation (fun z=>f (shiftedTranslate z (q.1.1,q.2))) S q.1.2
    Integrable F (shiftedAnnealedLaw dfix R) ∧
      (∫ q,F q ∂shiftedAnnealedLaw dfix R)=(S:ℝ)*(∫ w,f w ∂shiftedEnvironmentLaw R dfix) := by
  let g := fun w=>f w+|f w|
  let h := fun w=>|f w|
  obtain ⟨hgI,hgm⟩ := integral_shifted_stationaryOccupation_nonneg g (hf.add hf.abs)
    (fun w=>by linarith only [neg_abs_le (f w)]) (hI.add hI.abs) S
  obtain ⟨hhI,hhm⟩ := integral_shifted_stationaryOccupation_nonneg h hf.abs (fun _=>abs_nonneg _) hI.abs S
  dsimp only at hgI hgm hhI hhm ⊢
  let F := fun q : ShiftedWalkSpace dfix R=>walkOccupation (fun z=>f (shiftedTranslate z (q.1.1,q.2))) S q.1.2
  let G := fun q : ShiftedWalkSpace dfix R=>walkOccupation (fun z=>g (shiftedTranslate z (q.1.1,q.2))) S q.1.2
  let H := fun q : ShiftedWalkSpace dfix R=>walkOccupation (fun z=>h (shiftedTranslate z (q.1.1,q.2))) S q.1.2
  have he : F=fun q=>G q-H q := by
    funext q
    dsimp only [F,G,H,g,h]
    rw [walkOccupation_add_fun,add_sub_cancel_right]
  change Integrable F _ ∧ (∫ q,F q ∂_) = _
  rw [he]
  refine ⟨hgI.sub hhI,?_⟩
  rw [integral_sub (f:=G) (g:=H) hgI hhI,hgm,hhm]
  dsimp only [g,h]
  rw [integral_add hI hI.abs]
  ring

theorem tendsto_mixed_annealed_bracket_density (hd : dfix=2∨dfix=3) (A : ℕ)
    (p : Axis→ℝ) (hp : (∑ j,p j^2)≤4) (hp₀ : ∀ j : Axis,dfix≤j.val → p j=0) :
    Tendsto (fun T : ℝ=>
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let q := shiftedBracketDensity (R:=R) κ (p,s • p)
      (∫ w,q w ∂shiftedEnvironmentLaw R dfix)*T/a^2) atTop
      (𝓝 ((if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi))*(∑ j,p j^2))) := by
  obtain ⟨β,C,hβ,hC,h⟩ := exists_mixed_annealed_bracket_mean_bound hd
  let s (T : ℝ) := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)
  let Q (T : ℝ) : ℝ :=
    let l := mixedCutoffIndex A T
    let R := 2^l
    letI : NeZero R := ⟨by dsimp [R];positivity⟩
    let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s T) zero_lt_one l)
    ∫ w,shiftedBracketDensity (R:=R) κ (p,s T • p) w ∂shiftedEnvironmentLaw R dfix
  have hs : Tendsto s atTop atTop := (tendsto_dyadicDiffusivity_atTop hd).comp (tendsto_mixedCutoffIndex A)
  have hlim₀ := (tendsto_rpow_neg_atTop (show 0<β/2 by positivity)).comp hs
  have hlim : Tendsto (fun T=>C*s T^(-β/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,show -(β/2)=-β/2 by ring] using tendsto_const_nhds (x:=C) |>.mul hlim₀
  have hQ : Tendsto (fun T=>Q T/s T) atTop (𝓝 (∑ j,p j^2)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [(tendsto_mixedCutoffIndex A).eventually h,
      (tendsto_order.1 hlim).2 ε hε] with T hT hεT
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hT p hp hp₀).2.2.2 hεT
  have hcov := tendsto_mixedDiffusivity_normalized hd A
  refine (hcov.mul hQ).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hT₀ : 0<T := by linarith
  have hL : 0<(Real.log T)^(1/iterationPower dfix) := Real.rpow_pos_of_pos (Real.log_pos hT) _
  have hs₀ : 0<s T := dyadicDiffusivity_pos _ _ _
  change s T/(Real.log T)^(1/iterationPower dfix)*(Q T/s T)=Q T*T/(Real.sqrt (T*(Real.log T)^(1/iterationPower dfix)))^2
  rw [Real.sq_sqrt (by positivity)]
  field_simp

theorem tendsto_mixed_annealed_projected_bracket (hd : dfix=2∨dfix=3) (A : ℕ)
    (p : Axis→ℝ) (hp : (∑ j,p j^2)≤4) (hp₀ : ∀ j : Axis,dfix≤j.val → p j=0) :
    Tendsto (fun T : ℝ=>
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      (∫ q : ShiftedWalkSpace dfix R,walkOccupation
        (fun z=>shiftedBracketDensity κ (p,s • p) (shiftedTranslate z (q.1.1,q.2))) T.toNNReal q.1.2
          ∂shiftedAnnealedLaw dfix R)/a^2) atTop
      (𝓝 ((if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi))*(∑ j,p j^2))) := by
  obtain ⟨_,_,_,_,h⟩ := exists_mixed_annealed_bracket_mean_bound hd
  refine (tendsto_mixed_annealed_bracket_density hd A p hp hp₀).congr' ?_
  filter_upwards [(tendsto_mixedCutoffIndex A).eventually h,eventually_gt_atTop (1:ℝ)] with T hT hT₁
  dsimp only at hT ⊢
  obtain ⟨hm,h₀,hI,_⟩ := hT p hp hp₀
  rw [(integral_shifted_stationaryOccupation_nonneg _ hm h₀ hI T.toNNReal).2,Real.coe_toNNReal T (by linarith),mul_comm]

theorem integral_shiftedFree_cross_bracket (p : Axis→ℝ)
    (u : ShiftedEnvironment dfix R→ℝ) (hu : Measurable u)
    (hI : MemLp u 2 (shiftedEnvironmentLaw R dfix))
    (j : Axis) (hj : dfix≤j.val) (hp : p j=0) (S : ℝ≥0) :
    (∫ q : ShiftedWalkSpace dfix R,walkOccupation (fun x=>shiftedRewardRate
      (fun w c=>shiftedProjectedCorrectedReward p u w c*
        shiftedProjectedCorrectedReward (Pi.single j 1) (fun _=>0) w c)
      (shiftedTranslate x (q.1.1,q.2))) S q.1.2 ∂shiftedAnnealedLaw dfix R)=0 := by
  let V := shiftedFreeCrossCurrent u j
  have hV (k : Axis) : Measurable (V k) := by
    change Measurable (fun w : ShiftedEnvironment dfix R=>if k=j then -(u w+u (shiftedTranslate (unitVec j) w))/2 else 0)
    by_cases hk : k=j
    · simp only [if_pos hk]
      exact
        ((hu.add (hu.comp (measurePreserving_shiftedTranslate (unitVec j)).measurable)).neg.div_const 2)
    · simp only [if_neg hk]
      exact
        (measurable_const : Measurable (fun _ : ShiftedEnvironment dfix R=>(0:ℝ)))
  have hVI (k : Axis) : Integrable (V k) (shiftedEnvironmentLaw R dfix) :=
    (shiftedFreeCrossCurrent_memLp u hI j k).integrable (by norm_num)
  have hdivM : Measurable (shiftedCurrentDivergence V) := by
    unfold shiftedCurrentDivergence
    exact Finset.measurable_sum _ fun k _=>((hV k).comp (measurePreserving_shiftedTranslate _).measurable).sub (hV k)
  have hdivI : Integrable (shiftedCurrentDivergence V) (shiftedEnvironmentLaw R dfix) := by
    unfold shiftedCurrentDivergence
    exact integrable_finsetSum _ fun k _=>((measurePreserving_shiftedTranslate _).integrable_comp_of_integrable (hVI k)).sub (hVI k)
  simp_rw [shiftedRewardRate_mixed_eq u p j hj hp]
  change (∫ q : ShiftedWalkSpace dfix R,walkOccupation (fun x=>shiftedCurrentDivergence V (shiftedTranslate x (q.1.1,q.2))) S q.1.2 ∂shiftedAnnealedLaw dfix R)=0
  rw [(integral_shifted_stationaryOccupation _ hdivM hdivI S).2,
    integral_shiftedCurrentDivergence_eq_zero V hVI,mul_zero]

theorem tendsto_mixed_annealed_oriented_cross_bracket (hd : dfix=2∨dfix=3) (A : ℕ)
    (p q : Axis→ℝ) (hp : (∑ j,p j^2)≤1) (hq : (∑ j,q j^2)≤1)
    (hp₀ : ∀ j : Axis,dfix≤j.val → p j=0) (hq₀ : ∀ j : Axis,dfix≤j.val → q j=0) :
    Tendsto (fun T : ℝ=>
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let P : Datum 3 := (p,s • p)
      let Q : Datum 3 := (q,s • q)
      let f := shiftedRewardRate (fun (w : ShiftedEnvironment dfix R) c=>shiftedProjectedCorrectedReward p (shiftedCorrector κ P) w c*
          shiftedProjectedCorrectedReward q (shiftedCorrector κ Q) w c)
      (∫ z : ShiftedWalkSpace dfix R,walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))) T.toNNReal z.1.2
          ∂shiftedAnnealedLaw dfix R)/a^2) atTop
      (𝓝 ((if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi))*(∑ j,p j*q j))) := by
  have hpq : (∑ j,(p+q) j^2)≤4 := by
    calc
      _ ≤ ∑ j : Axis,2*(p j^2+q j^2) := sum_le_sum fun j _=>by simp only [Pi.add_apply];nlinarith only [sq_nonneg (p j-q j)]
      _ = 2*((∑ j,p j^2)+(∑ j,q j^2)) := by rw [←mul_sum,sum_add_distrib]
      _ ≤ _ := by linarith
  have hpq₀ (j : Axis) (hj : dfix≤j.val) : (p+q) j=0 := by simp [hp₀ j hj,hq₀ j hj]
  have h₁ := tendsto_mixed_annealed_projected_bracket hd A p (hp.trans (by norm_num)) hp₀
  have h₂ := tendsto_mixed_annealed_projected_bracket hd A q (hq.trans (by norm_num)) hq₀
  have h₃ := tendsto_mixed_annealed_projected_bracket hd A (p+q) hpq hpq₀
  have h := ((h₃.sub h₁).sub h₂).div_const 2
  have he : (∑ j,(p+q) j^2)=(∑ j,p j^2)+(∑ j,q j^2)+2*(∑ j,p j*q j) := by
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun _ _=>by simp only [Pi.add_apply];ring
  let b := if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)
  have hb : (b*(∑ j,(p+q) j^2)-b*(∑ j,p j^2)-b*(∑ j,q j^2))/2=b*(∑ j,p j*q j) := by rw [he];ring
  change Tendsto _ atTop (𝓝 ((b*(∑ j,(p+q) j^2)-b*(∑ j,p j^2)-b*(∑ j,q j^2))/2)) at h
  rw [hb] at h
  obtain ⟨_,_,_,_,hm⟩ := exists_mixed_annealed_bracket_mean_bound hd
  refine h.congr' ?_
  filter_upwards [(tendsto_mixedCutoffIndex A).eventually hm] with T hT
  dsimp only at hT ⊢
  let l := mixedCutoffIndex A T
  let R := 2^l
  let : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let κ := multiplierPlaquette (dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  let P : Datum 3 := (p,s • p)
  let Q : Datum 3 := (q,s • q)
  let f := shiftedRewardRate (fun (w : ShiftedEnvironment dfix R) c=>shiftedProjectedCorrectedReward p (shiftedCorrector κ P) w c*
    shiftedProjectedCorrectedReward q (shiftedCorrector κ Q) w c)
  let G := fun r (z : ShiftedWalkSpace dfix R)=>walkOccupation (fun x=>shiftedBracketDensity κ (r,s • r) (shiftedTranslate x (z.1.1,z.2))) T.toNNReal z.1.2
  let F := fun z : ShiftedWalkSpace dfix R=>walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))) T.toNNReal z.1.2
  have hpol : ∀ z,G (p+q) z=G p z+G q z+2*F z := by
    intro z
    have hPQ : ((p+q,s • (p+q)):Datum 3)=P+Q := by simp [P,Q,smul_add]
    have hh : (fun x=>shiftedBracketDensity κ (p+q,s • (p+q)) (shiftedTranslate x (z.1.1,z.2)))=
        fun x=>shiftedBracketDensity κ P (shiftedTranslate x (z.1.1,z.2))+shiftedBracketDensity κ Q (shiftedTranslate x (z.1.1,z.2))+2*f (shiftedTranslate x (z.1.1,z.2)) := by
      funext x; rw [hPQ]; exact shiftedBracketDensity_polarization κ P Q _
    dsimp only [G,F]
    rw [hh,walkOccupation_add_fun,walkOccupation_add_fun,walkOccupation_const_mul_fun]
  have hGI (r : Axis→ℝ) (hr : (∑ j,r j^2)≤4) (hr₀ : ∀ j : Axis,dfix≤j.val→ r j=0) :
      Integrable (G r) (shiftedAnnealedLaw dfix R) := by
    obtain ⟨hm,h₀,hI,_⟩ := hT r hr hr₀
    exact (integral_shifted_stationaryOccupation_nonneg _ hm h₀ hI T.toNNReal).1
  have hP := hGI p (hp.trans (by norm_num)) hp₀
  have hQ := hGI q (hq.trans (by norm_num)) hq₀
  have hPQ := hGI (p+q) hpq hpq₀
  have hF : F=fun z=>(G (p+q) z-G p z-G q z)/2 := by
    funext z; linarith only [hpol z]
  have hInt : (∫ z,F z ∂shiftedAnnealedLaw dfix R)=((∫ z,G (p+q) z ∂shiftedAnnealedLaw dfix R)-
      (∫ z,G p z ∂shiftedAnnealedLaw dfix R)-(∫ z,G q z ∂shiftedAnnealedLaw dfix R))/2 := by
    rw [hF,integral_div,integral_sub (f:=fun z=>G (p+q) z-G p z) (g:=G q) (hPQ.sub hP) hQ,integral_sub hPQ hP]
  change (((∫ z,G (p+q) z ∂shiftedAnnealedLaw dfix R)/a^2-
    (∫ z,G p z ∂shiftedAnnealedLaw dfix R)/a^2)-
    (∫ z,G q z ∂shiftedAnnealedLaw dfix R)/a^2)/2=(∫ z,F z ∂shiftedAnnealedLaw dfix R)/a^2
  rw [hInt]
  ring
end OrientedLines
