module
public import OrientedLines.Model.MixedCurrentTail
public import OrientedLines.Model.MixedLowFrequencyTail
public import OrientedLines.Model.DyadicScaledEnergy

/-! # Time integral of the drift of the corrected walk -/
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {dfix R : ℕ} [NeZero R]

theorem shifted_occupation_tail_add_of_ae
    (f g h : ShiftedEnvironment dfix R→ℝ)
    (heq : f=ᵐ[shiftedEnvironmentLaw R dfix]fun w=>g w+h w)
    (S : ℝ≥0) (x y : ℝ) :
    shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤S,
      x+y< |walkOccupation (fun z=>f (shiftedTranslate z (q.1.1,q.2))) t q.1.2|}≤
    shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤S,
      x< |walkOccupation (fun z=>g (shiftedTranslate z (q.1.1,q.2))) t q.1.2|}+
    shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤S,
      y< |walkOccupation (fun z=>h (shiftedTranslate z (q.1.1,q.2))) t q.1.2|} := by
  let E := {q : ShiftedWalkSpace dfix R | ∃ t≤S,
      x< |walkOccupation (fun z=>g (shiftedTranslate z (q.1.1,q.2))) t q.1.2|}
  let F := {q : ShiftedWalkSpace dfix R | ∃ t≤S,
      y< |walkOccupation (fun z=>h (shiftedTranslate z (q.1.1,q.2))) t q.1.2|}
  have ha : ∀ᵐ q : ShiftedWalkSpace dfix R ∂shiftedAnnealedLaw dfix R,
      ∀ n,f (shiftedEnvAtJump n q)=g (shiftedEnvAtJump n q)+h (shiftedEnvAtJump n q) :=
    ae_all_iff.2 fun n =>
      (show MeasurePreserving (shiftedEnvAtJump n) (shiftedAnnealedLaw dfix R)
        (shiftedEnvironmentLaw R dfix) from
          ⟨measurable_shiftedEnvAtJump n,map_shiftedEnvAtJump n⟩).quasiMeasurePreserving.ae heq
  refine (measure_mono_ae (t:=E∪F) ?_).trans (measure_union_le E F)
  filter_upwards [ha] with q hq
  rintro ⟨t,ht,hx⟩
  have hh : walkOccupation (fun z=>f (shiftedTranslate z (q.1.1,q.2))) t q.1.2=
      walkOccupation (fun z=>g (shiftedTranslate z (q.1.1,q.2))+h (shiftedTranslate z (q.1.1,q.2))) t q.1.2 := by
    unfold walkOccupation
    apply intervalIntegral.integral_congr
    intro s hs
    exact hq ((realizedJumpClock q.1.2.1).count s)
  rw [hh,walkOccupation_add_fun] at hx
  by_cases hE : q∈E
  · exact Or.inl hE
  · apply Or.inr
    refine ⟨t,ht,?_⟩
    have hg := le_of_not_gt (fun hh=>hE ⟨t,ht,hh⟩)
    linarith only [hx,abs_add_le (walkOccupation (fun z=>g (shiftedTranslate z (q.1.1,q.2))) t q.1.2)
      (walkOccupation (fun z=>h (shiftedTranslate z (q.1.1,q.2))) t q.1.2),hg]

theorem exists_mixed_corrected_drift_tail (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε) :
    ∃ β C D k : ℝ,0<β ∧ β<1/4 ∧ 0<C ∧ 0<D ∧ 0<k ∧ ∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      ∀ i : Axis,i.val<dfix →
        let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
        let u := shiftedCorrector (R:=R) κ P
        shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
          ε*a< |walkOccupation (fun z=>drift (shiftedTranslate z (q.1.1,q.2)).1 0 i+
              shiftedGenerator u (shiftedTranslate z (q.1.1,q.2))) t q.1.2|}≤
          ENNReal.ofReal (C*(s^12)⁻¹)+4*ENNReal.ofReal (Real.exp (-(k*s^β)))+
            ENNReal.ofReal (D*(1+Real.log s)^4/s^4) := by
  obtain ⟨β,C,k,hβ,hβ',hC,hk,hcur⟩ := exists_mixed_corrected_current_tail hd A hA m hm (show 0<ε/4 by positivity)
  obtain ⟨D,hD,hlow⟩ := exists_mixed_lowFrequency_tail hd A m hm (show 0<ε/2 by positivity)
  refine ⟨β,C,D,k,hβ,hβ',hC,hD,hk,?_⟩
  filter_upwards [hcur,hlow] with T hcur hlow
  dsimp only at hcur hlow ⊢
  let l := mixedCutoffIndex A T
  let R := 2^l
  let : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let hs : 0<s := dyadicDiffusivity_pos _ _ _
  let σ := lineStreamDiagonal dfix s 1
  let K := fun i : OrientedAxis dfix=>ballComplCutoff (T:=2*Real.pi)
    (lineStreamDiagonal_pos (dfix:=dfix) hs zero_lt_one i) (inv_pos.mpr (show 0<(2:ℝ)^l by positivity))
  let κ := multiplierPlaquette (dyadicMultipliers dfix hs zero_lt_one l)
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  intro i hi
  let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
  let u := shiftedCorrector (R:=R) κ P
  let r := shiftedEdgeField (R:=R) (fun ω=>U.correctorDifference hU (κ ω) P)
  let v := cutoffLowDrift σ K
  let c := shiftedTransportCurrent v u
  let V := fun j w=>-r w j/2+c w j
  let f := fun w : ShiftedEnvironment dfix R=> (drift w.1 0 i : ℝ)+shiftedGenerator u w
  let g := fun w : ShiftedEnvironment dfix R=>shiftedCurrentDivergence V w
  let h := fun w : ShiftedEnvironment dfix R=>v w.1 i
  have hκ : κ=multiplierPlaquette (fun j k=>cutLp (K j) k) := by
    unfold κ
    rw [dyadicMultipliers_eq_cutoff]
    rfl
  have ha := (measurePreserving_fst (μ:=environmentLaw dfix) (ν:=cellShiftLaw R)).quasiMeasurePreserving.ae
    (ae_shifted_corrector_drift (R:=R) σ K s)
  have heq : f=ᵐ[shiftedEnvironmentLaw R dfix]fun w=>g w+h w := by
    filter_upwards [ha] with w hw
    have hh := hw w.2 i
    dsimp only at hh
    change f w=g w+h w
    dsimp only [f,g,h,V,c,r,u,v]
    rw [hκ]
    exact hh.trans (by rw [add_comm];rfl)
  have htail := shifted_occupation_tail_add_of_ae f g h heq (T.toNNReal*m) (2*(ε/4)*a) (ε/2*a)
  have he' : 2*(ε/4)*a+ε/2*a=ε*a := by ring
  rw [he'] at htail
  exact htail.trans (add_le_add (hcur i hi) (hlow i hi))
end OrientedLines
