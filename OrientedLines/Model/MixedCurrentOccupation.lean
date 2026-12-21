module
public import OrientedLines.Model.MixedOccupationBounds
public import OrientedLines.Model.MixedDriftCurrent

/-! # The occupation probability of the corrected drift current -/
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem exists_mixed_current_occupation_upper {dfix : ℕ} (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) :
    ∃ β C D : ℝ,0<β ∧ β<1/4 ∧ 0<C ∧ 0<D ∧ ∀ᶠ T : ℝ in atTop,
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
      ∀ i : Axis,i.val<dfix →
        let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
        let r := shiftedEdgeField (R:=R) (fun ω=>U.correctorDifference hU (κ ω) P)
        let u := shiftedCorrector (R:=R) κ P
        let c := shiftedTransportCurrent (cutoffLowDrift σ K) u
        let V := fun j w=>-r w j/2+c w j
        ∀ m : ℝ≥0,1≤m →
          shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R |
            C*((m:ℝ)+1)*T*s^(1-β) <
              walkOccupation (fun x=>shiftedCurrentDensity V (shiftedTranslate x (q.1.1,q.2))) (T.toNNReal*m) q.1.2} ≤
            ENNReal.ofReal (D*(m:ℝ)*(964224*(1+2*Real.sqrt (1+(m:ℝ)))+648+3)*(s^12)⁻¹) := by
  obtain ⟨b,C,D,hb,hb',hC,hD,hg⟩ := exists_mixed_defect_occupation_upper hd A hA
  obtain ⟨b',C',D',hb₁,hb₁',hC',hD',ha⟩ := exists_mixed_transport_occupation_upper hd A hA
  let β := min b b'
  have hβ : 0<β := lt_min hb hb₁
  refine ⟨β,2*(C+C'+2),D+D',hβ,(min_le_left _ _).trans_lt hb',by positivity,by positivity,?_⟩
  filter_upwards [hg,ha,eventually_gt_atTop (0:ℝ)] with T hg ha hT₀
  dsimp only at hg ha ⊢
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
  have hs : 1≤s := dyadicDiffusivity_ge _ _ _
  have hs₀ : 0<s := by linarith
  intro i hi m hm
  let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
  let r := shiftedEdgeField (R:=R) (fun ω=>U.correctorDifference hU (κ ω) P)
  let u := shiftedCorrector (R:=R) κ P
  let c := shiftedTransportCurrent (cutoffLowDrift σ K) u
  let V := fun j w=>-r w j/2+c w j
  let g := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
  let a := shiftedTransportDensity (cutoffLowDrift σ K) u
  let S := T.toNNReal*m
  let E := {q : ShiftedWalkSpace dfix R | (C*(m:ℝ)+1)*T*s^(-b) <
      walkOccupation (fun x=>g (shiftedTranslate x (q.1.1,q.2))) S q.1.2}
  let F := {q : ShiftedWalkSpace dfix R | (C'*(m:ℝ)+1)*T*s^(1-b') <
      walkOccupation (fun x=>a (shiftedTranslate x (q.1.1,q.2))) S q.1.2}
  have hE := hg m hm
  have hF := ha i hi m hm
  have hsub : shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R |
      2*(C+C'+2)*((m:ℝ)+1)*T*s^(1-β) <
        walkOccupation (fun x=>shiftedCurrentDensity V (shiftedTranslate x (q.1.1,q.2))) S q.1.2} ≤
        shiftedAnnealedLaw dfix R (E∪F) := by
    apply measure_mono
    intro q hq
    by_contra! hn
    have hG : walkOccupation (fun x=>g (shiftedTranslate x (q.1.1,q.2))) S q.1.2≤
        (C*(m:ℝ)+1)*T*s^(-b) := le_of_not_gt (fun h=>hn (Or.inl h))
    have hA : walkOccupation (fun x=>a (shiftedTranslate x (q.1.1,q.2))) S q.1.2≤
        (C'*(m:ℝ)+1)*T*s^(1-b') := le_of_not_gt (fun h=>hn (Or.inr h))
    have hcur := walkOccupation_mono_fun (fun x=>shiftedCurrentDensity V (shiftedTranslate x (q.1.1,q.2)))
      (fun x=>2*s*g (shiftedTranslate x (q.1.1,q.2))+2*a (shiftedTranslate x (q.1.1,q.2)))
      (fun x=>shifted_correctedDrift_currentDensity_le κ hs₀ (cutoffLowDrift σ K) i hi (shiftedTranslate x (q.1.1,q.2))) S q.1.2
    rw [walkOccupation_add_fun,walkOccupation_const_mul_fun,walkOccupation_const_mul_fun] at hcur
    have hh := hcur.trans (add_le_add (mul_le_mul_of_nonneg_left hG (by positivity))
      (mul_le_mul_of_nonneg_left hA (by norm_num)))
    have hpow : s*s^(-b)=s^(1-b) := by nth_rw 1 [←Real.rpow_one s];rw [←Real.rpow_add hs₀];congr 1
    have hpow₁ : s^(1-b)≤s^(1-β) := Real.rpow_le_rpow_of_exponent_le hs (by linarith [min_le_left b b'])
    have hpow₂ : s^(1-b')≤s^(1-β) := Real.rpow_le_rpow_of_exponent_le hs (by linarith [min_le_right b b'])
    have h1 : 2*s*((C*(m:ℝ)+1)*T*s^(-b))≤2*(C*(m:ℝ)+1)*T*s^(1-β) := by
      calc _ = 2*(C*(m:ℝ)+1)*T*(s*s^(-b)) := by ring
           _ ≤ _ := by rw [hpow];exact mul_le_mul_of_nonneg_left hpow₁ (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hpow₂ (show 0≤2*(C'*(m:ℝ)+1)*T by positivity)
    have h3 : 2*(C*(m:ℝ)+1)*T*s^(1-β)+2*(C'*(m:ℝ)+1)*T*s^(1-β)≤
        2*(C+C'+2)*((m:ℝ)+1)*T*s^(1-β) := by
      have he : 2*(C*(m:ℝ)+1)+2*(C'*(m:ℝ)+1)≤2*(C+C'+2)*((m:ℝ)+1) := by
        nlinarith only [hC,hC',NNReal.coe_nonneg m]
      nlinarith only [mul_le_mul_of_nonneg_right he (show 0≤T*s^(1-β) by positivity)]
    change 2*(C+C'+2)*((m:ℝ)+1)*T*s^(1-β) <
        walkOccupation (fun x=>shiftedCurrentDensity V (shiftedTranslate x (q.1.1,q.2))) S q.1.2 at hq
    linarith only [hh,hq,h1,h2,h3]
  refine hsub.trans ((measure_union_le E F).trans ((add_le_add hE hF).trans_eq ?_))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring
end OrientedLines
