module
public import OrientedLines.Model.MixedBracketCurrent
public import OrientedLines.Model.MixedSummability

/-! # Concentration of the predictable bracket in oriented directions -/
@[expose] public section
open MeasureTheory Filter Finset Set
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem exists_mixed_projected_bracket_tail {dfix : ℕ} (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε) :
    ∃ C>0, ∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let b := if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)
      ∀ p : Axis→ℝ,(∑ j,p j^2)≤4 → (∀ j : Axis,dfix ≤ j.val → p j=0) →
        let P : Datum 3 := (p,s • p)
        shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
          ε< |walkOccupation (fun z=>shiftedBracketDensity κ P (shiftedTranslate z (q.1.1,q.2))) t q.1.2/a^2-
            (t:ℝ)/T*b*(∑ j,p j^2)|}≤ENNReal.ofReal (C*(s^12)⁻¹) := by
  obtain ⟨β,G,Dg,hβ,hβ',hG,hDg,hg⟩ := exists_mixed_defect_occupation_upper hd A hA
  obtain ⟨E,De,hE,hDe,hd'⟩ := exists_mixed_energy_occupation_upper hd A hA
  obtain ⟨Dc,hDc,hcent⟩ := exists_mixed_energy_summav hd A hA
  obtain ⟨B,hB,hcur⟩ := exists_mixed_bracketCurrent_tail hd A m hm (show 0<ε/4 by positivity)
  obtain ⟨γ,H,hγ,hγ',hH,hδ⟩ := exists_mixed_defect_power_decay hd A
  obtain ⟨N,hN,hnorm⟩ := exists_mixed_normalization_bounds hd A
  obtain ⟨_,_,hmean⟩ := exists_stationary_dyadic_energy hd
  let sT (T : ℝ) := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)
  let b := if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)
  have hsLim : Tendsto sT atTop atTop := (tendsto_dyadicDiffusivity_atTop hd).comp (tendsto_mixedCutoffIndex A)
  have hm₀ : 0<(m:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hm)
  let J := (G*(m:ℝ)+1)+(E*(m:ℝ)+1)
  have hJ : 0<J := by dsimp [J];positivity
  have hsm₁ := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hsLim).eventually
    (gt_mem_nhds (show 0<ε/(4*N) by positivity))
  have hsm₂ := ((tendsto_rpow_neg_atTop hγ).comp hsLim).eventually
    (gt_mem_nhds (show 0<ε/(16*(m:ℝ)*N*H) by positivity))
  have hsm₃ := ((tendsto_rpow_neg_atTop (show 0<β/2 by positivity)).comp hsLim).eventually
    (gt_mem_nhds (show 0<ε/(4*J*N) by positivity))
  have hcov := Metric.tendsto_nhds.1 (tendsto_mixedDiffusivity_normalized hd A)
    (ε/(16*(m:ℝ))) (by positivity)
  let K := (Dg+De+Dc)*(m:ℝ)*(964224*(1+2*Real.sqrt (1+(m:ℝ)))+648+3)
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨K+B,by positivity,?_⟩
  filter_upwards [hg,hd',hcent,hcur,hδ,hnorm,(tendsto_mixedCutoffIndex A).eventually hmean,
    hsm₁,hsm₂,hsm₃,hcov,eventually_gt_atTop (1:ℝ),
    eventually_mixedCutoff_occupation_scale (show 0<dfix by omega) A hA] with T hg hd' hcent hcur hδ hnorm hmean hsm₁ hsm₂ hsm₃ hcov hT hcut
  dsimp only at hg hd' hcent hcur hδ hnorm hmean ⊢
  let l := mixedCutoffIndex A T
  let R := 2^l
  let : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := sT T
  let κ := multiplierPlaquette (dyadicMultipliers dfix
    (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  let U := dyadicBox l
  let hU := dyadicBox_pos l
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  let S := T.toNNReal*m
  have hT₀ : 0<T := by linarith
  have ha : 0<a := Real.sqrt_pos.2 (mul_pos hT₀ (Real.rpow_pos_of_pos (Real.log_pos hT) _))
  have hs : 1≤s := dyadicDiffusivity_ge _ _ _
  have hs₀ : 0<s := by linarith
  have hS : (S:ℝ)=T*(m:ℝ) := by rw [show S=T.toNNReal*m by rfl,NNReal.coe_mul,Real.coe_toNNReal T hT₀.le]
  have hnorm' : T*s≤N*a^2 := hnorm.1
  have hcut' : (R:ℝ)^2/T≤(s^204)⁻¹ := by
    dsimp only [R]
    push_cast
    exact hcut
  have hpow : (R:ℝ)^2/T*s^4≤(s^12)⁻¹ := by
    calc
      _ ≤ (s^204)⁻¹*s^4 := mul_le_mul_of_nonneg_right hcut' (by positivity)
      _ = (s^200)⁻¹ := by field_simp
      _ ≤ (s^12)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hs (by decide))
  change s^(-(1:ℝ))<ε/(4*N) at hsm₁
  rw [Real.rpow_neg_one] at hsm₁
  change s^(-γ)<ε/(16*(m:ℝ)*N*H) at hsm₂
  change s^(-(β/2))<ε/(4*J*N) at hsm₃
  rw [Real.dist_eq] at hcov
  change |s/(Real.log T)^(1/iterationPower dfix)-b|<ε/(16*(m:ℝ)) at hcov
  have hratio : T*s/a^2=s/(Real.log T)^(1/iterationPower dfix) := by
    dsimp only [a]
    rw [Real.sq_sqrt (mul_nonneg hT₀.le (Real.rpow_nonneg (Real.log_pos hT).le _))]
    field_simp
  rw [←hratio] at hcov
  have hsmall₁ : T/2≤ε*a^2/8 := by
    have h := (lt_div_iff₀ (show 0<4*N by positivity)).1 hsm₁
    have h' := mul_le_mul_of_nonneg_right hnorm' (inv_nonneg.mpr hs₀.le)
    have h'' := mul_le_mul_of_nonneg_right h.le (show 0≤a^2 by positivity)
    rw [mul_assoc,mul_inv_cancel₀ hs₀.ne',mul_one] at h'
    nlinarith only [h',h'']
  have hsmall₂ : 2*T*(m:ℝ)*s*dyadicDefect (show 0<dfix by omega) zero_lt_one l≤ε*a^2/8 := by
    have hd : dyadicDefect (show 0<dfix by omega) zero_lt_one l≤H*s^(-γ) := hδ
    have h := (lt_div_iff₀ (show 0<16*(m:ℝ)*N*H by positivity)).1 hsm₂
    have h' := mul_le_mul_of_nonneg_right hnorm' (show 0≤2*(m:ℝ)*H*s^(-γ) by positivity)
    have h'' := mul_le_mul_of_nonneg_right h.le (show 0≤a^2 by positivity)
    have h''' := mul_le_mul_of_nonneg_left hd (show 0≤2*T*(m:ℝ)*s by positivity)
    nlinarith only [h',h'',h''']
  have hsmall₃ : J*T*s^(1-β/2)≤ε*a^2/4 := by
    rw [show 1-β/2=1+ -(β/2) by ring,Real.rpow_add hs₀,Real.rpow_one]
    have h := (lt_div_iff₀ (show 0<4*J*N by positivity)).1 hsm₃
    have h' := mul_le_mul_of_nonneg_right hnorm' (show 0≤J*s^(-(β/2)) by positivity)
    have h'' := mul_le_mul_of_nonneg_right h.le (show 0≤a^2 by positivity)
    nlinarith only [h',h'']
  intro p hp hp₀
  let P : Datum 3 := (p,s • p)
  let d := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumDensity hU (κ ω) P)
  let g := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
  let L := ∫ w,d w ∂shiftedEnvironmentLaw R dfix
  let J₀ := fun (w : ShiftedEnvironment dfix R) j=>(drift w.1 0 j:ℝ)*shiftedCorrectedGradient κ P w j^2
  let V := fun j (w : ShiftedEnvironment dfix R)=> -(drift w.1 0 j:ℝ)*shiftedCorrectedGradient κ P w j^2/2
  let e := fun (w : ShiftedEnvironment dfix R)=>shiftedBracketDensity κ P w-d w/2+shiftedDivergence J₀ w/2
  have hdatum : CorrectorDatum dfix s p (s • p) := Or.inl ⟨hp,hp₀,rfl⟩
  have hMeq := (hmean p (s • p) hdatum).2.2.2.2.2.2
  have hL := dyadic_physical_mean_bounds (show 0<dfix by omega) l p hp₀
  dsimp only at hL
  change L=_ at hMeq
  rw [←hMeq] at hL
  have hL₀ : 0≤L/2-s*(∑ j,p j^2) := hL.1
  have hL₁ : L/2-s*(∑ j,p j^2)≤2*s*dyadicDefect (show 0<dfix by omega) zero_lt_one l := by
    have hdef : 0≤dyadicDefect (show 0<dfix by omega) zero_lt_one l := dyadicDefect_nonneg _ _ _
    have h := mul_le_mul_of_nonneg_left hp (show 0≤s*dyadicDefect (show 0<dfix by omega) zero_lt_one l by positivity)
    linarith only [hL.2,h]
  let Gbad := {q : ShiftedWalkSpace dfix R | (G*(m:ℝ)+1)*T*s^(-β) <
    walkOccupation (fun z=>g (shiftedTranslate z (q.1.1,q.2))) S q.1.2}
  let Dbad := {q : ShiftedWalkSpace dfix R | (E*(m:ℝ)+1)*T*s <
    walkOccupation (fun z=>d (shiftedTranslate z (q.1.1,q.2))) S q.1.2}
  let Cbad := {q : ShiftedWalkSpace dfix R | ∃ t≤S,T <
    |walkOccupation (fun z=>d (shiftedTranslate z (q.1.1,q.2))-L) t q.1.2|}
  let Vbad := {q : ShiftedWalkSpace dfix R | ∃ t≤S,ε/4*a^2 <
    |walkOccupation (fun z=>shiftedCurrentDivergence V (shiftedTranslate z (q.1.1,q.2))) t q.1.2|}
  have hgB : shiftedAnnealedLaw dfix R Gbad≤ENNReal.ofReal (Dg*(m:ℝ)*(964224*(1+2*Real.sqrt (1+(m:ℝ)))+648+3)*(s^12)⁻¹) := hg m hm
  have hdB : shiftedAnnealedLaw dfix R Dbad≤ENNReal.ofReal (De*(m:ℝ)*(964224*(1+2*Real.sqrt (1+(m:ℝ)))+648+3)*(s^12)⁻¹) := hd' p hp hp₀ m hm 0 le_rfl (by norm_num)
  have hcB : shiftedAnnealedLaw dfix R Cbad≤ENNReal.ofReal (Dc*(m:ℝ)*(964224*(1+2*Real.sqrt (1+(m:ℝ)))+648+3)*(s^12)⁻¹) := by
    have h := hcent p (s • p) hdatum m hm 0 (by norm_num)
    simpa only [neg_zero,Real.rpow_zero,mul_one] using h
  have hvB : shiftedAnnealedLaw dfix R Vbad≤ENNReal.ofReal (B*(s^12)⁻¹) :=
    (hcur p hp hp₀).trans (ENNReal.ofReal_le_ofReal (by
      change B*(R:ℝ)^2/T*s^4≤B*(s^12)⁻¹
      simpa only [mul_assoc,mul_div_assoc] using mul_le_mul_of_nonneg_left hpow hB.le))
  refine (measure_mono (t:=Gbad∪Dbad∪Cbad∪Vbad) ?_).trans ?_
  · intro q hq
    by_contra hh
    obtain ⟨⟨⟨hgq,hdq⟩,hcq⟩,hvq⟩ : ((q∉Gbad ∧ q∉Dbad) ∧ q∉Cbad) ∧ q∉Vbad := by simpa only [Set.mem_union,not_or] using hh
    obtain ⟨t,ht,hbad⟩ := hq
    let w : ShiftedEnvironment dfix R := (q.1.1,q.2)
    have hgt : walkOccupation (fun z=>g (shiftedTranslate z w)) S q.1.2≤(G*(m:ℝ)+1)*T*s^(-β) := le_of_not_gt hgq
    have hdt : walkOccupation (fun z=>d (shiftedTranslate z w)) S q.1.2≤(E*(m:ℝ)+1)*T*s := le_of_not_gt hdq
    have herror := walkOccupation_shiftedBracket_error_on_good κ hs₀ p hp₀ hp w q.1.2 S T β (G*(m:ℝ)+1) (E*(m:ℝ)+1)
    dsimp only at herror
    have hErr : |walkOccupation (fun z=>e (shiftedTranslate z w)) t q.1.2|≤ε*a^2/4 := by
      refine (abs_walkOccupation_le_abs_fun _ _ _).trans ((walkOccupation_mono _ (fun _=>abs_nonneg _) ht _).trans ?_)
      exact (herror hgt hdt).trans hsmall₃
    have hct : |walkOccupation (fun z=>d (shiftedTranslate z w)-L) t q.1.2|≤T :=
      le_of_not_gt (fun he=>hcq ⟨t,ht,he⟩)
    have hvt : |walkOccupation (fun z=>shiftedCurrentDivergence V (shiftedTranslate z w)) t q.1.2|≤ε/4*a^2 :=
      le_of_not_gt (fun he=>hvq ⟨t,ht,he⟩)
    have ht' : (t:ℝ)≤T*(m:ℝ) := by rw [←hS];exact_mod_cast ht
    have hdmean : |walkOccupation (fun z=>d (shiftedTranslate z w)) t q.1.2/2-(t:ℝ)*s*(∑ j,p j^2)|≤ε*a^2/4 := by
      rw [walkOccupation_centered] at hct
      have heq : walkOccupation (fun z=>d (shiftedTranslate z w)) t q.1.2/2-(t:ℝ)*s*(∑ j,p j^2)=
          (walkOccupation (fun z=>d (shiftedTranslate z w)) t q.1.2-(t:ℝ)*L)/2+(t:ℝ)*(L/2-s*(∑ j,p j^2)) := by ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_mul,abs_of_nonneg t.coe_nonneg,abs_of_nonneg hL₀]
      have h := mul_le_mul_of_nonneg_left hL₁ t.coe_nonneg
      have h' := mul_le_mul_of_nonneg_right ht' (show 0≤2*s*dyadicDefect (show 0<dfix by omega) zero_lt_one l by
        exact mul_nonneg (by positivity) (dyadicDefect_nonneg _ _ _))
      nlinarith only [h,h',hct,hsmall₁,hsmall₂]
    have hcovt : |(t:ℝ)*s*(∑ j,p j^2)-(t:ℝ)/T*a^2*b*(∑ j,p j^2)|≤ε*a^2/4 := by
      have hsum : 0≤∑ j,p j^2 := sum_nonneg fun _ _=>sq_nonneg _
      have ht'' : (t:ℝ)/T≤(m:ℝ) := (div_le_iff₀ hT₀).2 (by simpa only [mul_comm] using ht')
      rw [show (t:ℝ)*s*(∑ j,p j^2)-(t:ℝ)/T*a^2*b*(∑ j,p j^2)=
        ((t:ℝ)/T*a^2*(∑ j,p j^2))*(T*s/a^2-b) by field_simp]
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤(t:ℝ)/T*a^2*(∑ j,p j^2))]
      have hh := mul_le_mul_of_nonneg_left hcov.le (show 0≤(t:ℝ)/T*a^2*(∑ j,p j^2) by positivity)
      have h' := mul_le_mul ht'' hp hsum (by positivity : 0≤(m:ℝ))
      have h'' := mul_le_mul_of_nonneg_right h' (show 0≤a^2*(ε/(16*(m:ℝ))) by positivity)
      rw [show (m:ℝ)*4*(a^2*(ε/(16*(m:ℝ))))=ε*a^2/4 by field_simp <;> norm_num] at h''
      nlinarith only [hh,h'']
    have heq (z : Lattice) : shiftedBracketDensity κ P (shiftedTranslate z w)=
        d (shiftedTranslate z w)/2+shiftedCurrentDivergence V (shiftedTranslate z w)+e (shiftedTranslate z w) := by
      have hV : shiftedCurrentDivergence V (shiftedTranslate z w)=-shiftedDivergence J₀ (shiftedTranslate z w)/2 := by
        simp only [shiftedCurrentDivergence,shiftedDivergence,V,J₀,unitVec,unit,←sub_div,←Finset.sum_div,←Finset.sum_neg_distrib]
        ring
      dsimp only [e]
      rw [hV]
      ring
    change ε< |walkOccupation (fun z=>shiftedBracketDensity κ P (shiftedTranslate z w)) t q.1.2/a^2-
      (t:ℝ)/T*b*(∑ j,p j^2)| at hbad
    have hqeq := congrArg (fun f=>walkOccupation f t q.1.2) (funext heq)
    rw [walkOccupation_add_fun,walkOccupation_add_fun] at hqeq
    simp_rw [div_eq_mul_inv, mul_comm _ (2:ℝ)⁻¹] at hqeq
    rw [walkOccupation_const_mul_fun] at hqeq
    have hsplit : walkOccupation (fun z=>shiftedBracketDensity κ P (shiftedTranslate z w)) t q.1.2-
        (t:ℝ)/T*a^2*b*(∑ j,p j^2) =
      ((walkOccupation (fun z=>d (shiftedTranslate z w)) t q.1.2/2-(t:ℝ)*s*(∑ j,p j^2))+
        ((t:ℝ)*s*(∑ j,p j^2)-(t:ℝ)/T*a^2*b*(∑ j,p j^2)))+
        walkOccupation (fun z=>shiftedCurrentDivergence V (shiftedTranslate z w)) t q.1.2+
        walkOccupation (fun z=>e (shiftedTranslate z w)) t q.1.2 := by rw [hqeq];ring
    have htot : |walkOccupation (fun z=>shiftedBracketDensity κ P (shiftedTranslate z w)) t q.1.2-
        (t:ℝ)/T*a^2*b*(∑ j,p j^2)|≤ε*a^2 := by
      rw [hsplit]
      have hh := abs_add_le ((walkOccupation (fun z=>d (shiftedTranslate z w)) t q.1.2/2-(t:ℝ)*s*(∑ j,p j^2))) ((t:ℝ)*s*(∑ j,p j^2)-(t:ℝ)/T*a^2*b*(∑ j,p j^2))
      have hh' := abs_add_le ((walkOccupation (fun z=>d (shiftedTranslate z w)) t q.1.2/2-(t:ℝ)*s*(∑ j,p j^2))+((t:ℝ)*s*(∑ j,p j^2)-(t:ℝ)/T*a^2*b*(∑ j,p j^2))) (walkOccupation (fun z=>shiftedCurrentDivergence V (shiftedTranslate z w)) t q.1.2)
      have hh'' := abs_add_le (((walkOccupation (fun z=>d (shiftedTranslate z w)) t q.1.2/2-(t:ℝ)*s*(∑ j,p j^2))+((t:ℝ)*s*(∑ j,p j^2)-(t:ℝ)/T*a^2*b*(∑ j,p j^2)))+
        walkOccupation (fun z=>shiftedCurrentDivergence V (shiftedTranslate z w)) t q.1.2) (walkOccupation (fun z=>e (shiftedTranslate z w)) t q.1.2)
      linarith only [hh,hh',hh'',hdmean,hcovt,hvt,hErr]
    rw [show walkOccupation (fun z=>shiftedBracketDensity κ P (shiftedTranslate z w)) t q.1.2/a^2-
      (t:ℝ)/T*b*(∑ j,p j^2) =
      (walkOccupation (fun z=>shiftedBracketDensity κ P (shiftedTranslate z w)) t q.1.2-(t:ℝ)/T*a^2*b*(∑ j,p j^2))/a^2 by field_simp,
      abs_div,abs_of_nonneg (sq_nonneg a)] at hbad
    exact (not_lt_of_ge htot) ((lt_div_iff₀ (sq_pos_of_pos ha)).1 hbad)
  · refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add hgB hdB)) hcB)) hvB) |>.trans ?_
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity),
      ←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change _≤(K+B)*(s^12)⁻¹
    dsimp only [K]
    apply le_of_eq
    ring
end OrientedLines
