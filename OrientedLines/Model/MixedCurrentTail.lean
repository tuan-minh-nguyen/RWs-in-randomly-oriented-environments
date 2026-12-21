module
public import OrientedLines.Model.MixedCurrentOccupation
public import OrientedLines.Model.MixedDriftMoments
public import OrientedLines.Model.MixedTailAlgebra
public import OrientedLines.Model.ShiftedCurrentTruncation

/-! # Tail bound for the current part of the corrected drift -/
@[expose] public section
open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem exists_mixed_corrected_current_tail {dfix : ℕ} (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε) :
    ∃ β C k : ℝ,0<β ∧ β<1/4 ∧ 0<C ∧ 0<k ∧ ∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let σ := lineStreamDiagonal dfix s 1
      let K := fun i : OrientedAxis dfix=>ballComplCutoff (T:=2*Real.pi)
        (lineStreamDiagonal_pos (dfix:=dfix) (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one i)
        (inv_pos.mpr (show 0<(2:ℝ)^l by positivity))
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let U := Box.originCube R
      let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      ∀ i : Axis,i.val<dfix →
        let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
        let r := shiftedEdgeField (R:=R) (fun ω=>U.correctorDifference hU (κ ω) P)
        let u := shiftedCorrector (R:=R) κ P
        let c := shiftedTransportCurrent (cutoffLowDrift σ K) u
        let V := fun j w=>-r w j/2+c w j
        shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
          2*ε*a< |walkOccupation (fun z=>shiftedCurrentDivergence V (shiftedTranslate z (q.1.1,q.2))) t q.1.2|}≤
          ENNReal.ofReal (C*(s^12)⁻¹)+4*ENNReal.ofReal (Real.exp (-(k*s^β))) := by
  obtain ⟨β,C,D,hβ,hβ',hC,hD,hocc⟩ := exists_mixed_current_occupation_upper hd A hA
  obtain ⟨B,hB,hfour⟩ := exists_mixed_dyadic_current_four hd
  obtain ⟨F,hF,hnorm⟩ := exists_mixed_normalization_bounds hd A
  let Q := D*(m:ℝ)*(964224*(1+2*Real.sqrt (1+(m:ℝ)))+648+3)
  let H := 72*(m:ℝ)*B*F^2/ε^2
  let c₀ := ε^2/(32*(C*((m:ℝ)+1)*F+ε))
  have hm₀ : 0<(m:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hm)
  have hQ : 0<Q := by dsimp [Q];positivity
  have hH : 0<H := by dsimp [H];positivity
  refine ⟨β,Q+H,c₀,hβ,hβ',by positivity,by dsimp [c₀];positivity,?_⟩
  filter_upwards [hocc,(tendsto_mixedCutoffIndex A).eventually hfour,hnorm,
    eventually_mixedCutoff_occupation_scale (show 0<dfix by omega) A hA,eventually_gt_atTop (1:ℝ)] with T hocc hfour hnorm hcut hT
  dsimp only at hocc hfour hnorm hcut ⊢
  let l := mixedCutoffIndex A T
  let R := 2^l
  let : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let σ := lineStreamDiagonal dfix s 1
  let K := fun i : OrientedAxis dfix=>ballComplCutoff (T:=2*Real.pi)
        (lineStreamDiagonal_pos (dfix:=dfix) (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one i)
        (inv_pos.mpr (show 0<(2:ℝ)^l by positivity))
  let κ := multiplierPlaquette (dyadicMultipliers dfix
    (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  have hT₀ : 0<T := by linarith
  have hs : 1≤s := dyadicDiffusivity_ge _ _ _
  have hs₀ : 0<s := by linarith
  have ha : 0<a := Real.sqrt_pos.2 (mul_pos hT₀ (Real.rpow_pos_of_pos (Real.log_pos hT) _))
  have hcut' : (R:ℝ)^2/T≤(s^204)⁻¹ := by simpa [R,l] using hcut
  intro i hi
  let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
  let r := shiftedEdgeField (R:=R) (fun ω=>U.correctorDifference hU (κ ω) P)
  let u := shiftedCorrector (R:=R) κ P
  let c := shiftedTransportCurrent (cutoffLowDrift σ K) u
  let V := fun j w=>-r w j/2+c w j
  let S := T.toNNReal*m
  let b := a*s^(-β)
  let x := ε*a
  let v := C*((m:ℝ)+1)*T*s^(1-β)
  have hb : 0<b := by dsimp [b];positivity
  have hx : 0<x := by dsimp [x];positivity
  have hv : 0<v := by dsimp [v];positivity
  have hV j : Measurable (V j) := ((hfour i hi).1 j).1
  have hI j : MemLp (V j) 2 (shiftedEnvironmentLaw R dfix) := ((hfour i hi).1 j).2
  have h4 : (∑ j : Axis,∫⁻ w,ENNReal.ofReal ((V j w)^4) ∂shiftedEnvironmentLaw R dfix)≤
      ENNReal.ofReal (B*(R:ℝ)^2*s^6) := by
    rw [←lintegral_finsetSum (μ:=shiftedEnvironmentLaw R dfix) Finset.univ (f:=fun j w=>ENNReal.ofReal (V j w^4)) (fun j _=>ENNReal.measurable_ofReal.comp ((hV j).pow_const 4))]
    have hh (w : ShiftedEnvironment dfix R) :
        (∑ j : Axis,ENNReal.ofReal (V j w^4))=ENNReal.ofReal (∑ j : Axis,V j w^4) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>show 0≤V j w^4 by positivity)]
    simp_rw [hh]
    rw [←ofReal_integral_eq_lintegral_ofReal (hfour i hi).2.1
      (Eventually.of_forall fun _=>Finset.sum_nonneg fun _ _=>by positivity)]
    exact ENNReal.ofReal_le_ofReal (hfour i hi).2.2
  let E := {q : ShiftedWalkSpace dfix R | v <
      walkOccupation (fun z=>shiftedCurrentDensity V (shiftedTranslate z (q.1.1,q.2))) S q.1.2}
  let G := {q : ShiftedWalkSpace dfix R | (∃ t≤S,2*x< |walkOccupation
        (fun z=>shiftedCurrentDivergence V (shiftedTranslate z (q.1.1,q.2))) t q.1.2|) ∧
      walkOccupation (fun z=>shiftedCurrentDensity V (shiftedTranslate z (q.1.1,q.2))) S q.1.2≤v}
  have hE : shiftedAnnealedLaw dfix R E≤ENNReal.ofReal (Q*(s^12)⁻¹) := hocc i hi m hm
  have hG := measure_shiftedCurrentDivergence_tail_truncated V hV hI hb hx hv S
  have hExp : 4*ENNReal.ofReal (Real.exp (-(x^2/(32*(v+b*x)))))≤
      4*ENNReal.ofReal (Real.exp (-(c₀*s^β))) := by
    have hh := mixed_current_exponential_scale (β:=β) hT₀ hs₀ ha hF hC m.coe_nonneg he hnorm.1
    change c₀*s^β≤x^2/(32*(v+b*x)) at hh
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hh))) _
  have hRem : (72*(S:ℝ≥0∞)*ENNReal.ofReal ((b^2)⁻¹)*
      (∑ j : Axis,∫⁻ w,ENNReal.ofReal ((V j w)^4) ∂shiftedEnvironmentLaw R dfix))/ENNReal.ofReal (x^2)≤
      ENNReal.ofReal (H*(s^12)⁻¹) := by
    refine (ENNReal.div_le_div_right (mul_le_mul_right h4 _) _).trans ?_
    rw [show (S:ℝ≥0∞)=ENNReal.ofReal (T*(m:ℝ)) by
      rw [←ENNReal.ofReal_coe_nnreal,NNReal.coe_mul,Real.coe_toNNReal T hT₀.le],
      show (72:ℝ≥0∞)=ENNReal.ofReal 72 by norm_num,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_div_of_pos (pow_pos hx _)]
    exact ENNReal.ofReal_le_ofReal (mixed_current_remainder_scale hT₀ (by positivity : 0≤(R:ℝ)) hs ha hF hB m.coe_nonneg he
      (by linarith) hnorm.1 hcut')
  refine (measure_mono (t:=E∪G) ?_).trans ((measure_union_le E G).trans
    ((add_le_add hE (hG.trans (add_le_add hExp hRem))).trans_eq ?_))
  · intro q hq
    by_cases hq' : q∈E
    · exact Or.inl hq'
    · apply Or.inr
      refine ⟨?_,le_of_not_gt hq'⟩
      change ∃ t≤S,2*ε*a< |walkOccupation (fun z=>shiftedCurrentDivergence V (shiftedTranslate z (q.1.1,q.2))) t q.1.2| at hq
      simpa only [x,mul_assoc] using hq
  · rw [show ENNReal.ofReal (Q*(s^12)⁻¹)+(4*ENNReal.ofReal (Real.exp (-(c₀*s^β)))+ENNReal.ofReal (H*(s^12)⁻¹)) =
        ENNReal.ofReal (Q*(s^12)⁻¹)+ENNReal.ofReal (H*(s^12)⁻¹)+4*ENNReal.ofReal (Real.exp (-(c₀*s^β))) by ac_rfl,
      ←ENNReal.ofReal_add (by positivity) (by positivity),←add_mul]
end OrientedLines
