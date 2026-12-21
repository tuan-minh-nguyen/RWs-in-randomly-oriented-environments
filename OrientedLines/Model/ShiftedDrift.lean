module

public import OrientedLines.Model.ShiftedStream
public import OrientedLines.Model.ShiftedBracketMoments

/-! # Generator identity for the corrected walk -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


variable {R : ℕ} [NeZero R]

/-- The environment generator with the independent shift translated together
with the orientations. -/
noncomputable def shiftedGenerator (f : ShiftedEnvironment dfix R→ℝ)
    (w : ShiftedEnvironment dfix R) : ℝ :=
  ∑ c : Choice,jumpRate w.1 0 c*(f (shiftedTranslate (spatialJump c) w)-f w)

/-- The bracket density is the actual rate-weighted squared displacement. -/
theorem shiftedBracketDensity_eq_jumpRate
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ) (P : Datum 3)
    (w : ShiftedEnvironment dfix R) :
    shiftedBracketDensity κ P w =
      ∑ c : Choice,jumpRate w.1 0 c*((sgn c.2:ℝ)*P.1 c.1+
        shiftedCorrector κ P (shiftedTranslate (spatialJump c) w)-shiftedCorrector κ P w)^2 := by
  rw [shiftedBracketDensity,Fintype.sum_prod_type,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _=>?_
  simp only [Fintype.sum_bool,jumpRate,spatialJump,sgn,Int.cast_one,Int.cast_neg,one_zsmul,
    neg_one_zsmul,shiftedCorrectedGradient,shiftedTranslate_comp,add_neg_cancel,shiftedTranslate_zero]
  norm_num [unitVec,unit,sgn]
  ring

theorem shiftedEdgeField_constField (p : Axis→ℝ) (w : ShiftedEnvironment dfix R) (i : Axis) :
    shiftedEdgeField (fun _=>constField p) w i=p i := by
  unfold shiftedEdgeField
  simp only [constField,← Finset.sum_mul,sum_shiftEdgeWeight,one_mul]

/-- The stationary extension of the minimizing flux has zero divergence. -/
theorem shiftedDivergence_minimiser_snd
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ) (P : Datum 3)
    (w : ShiftedEnvironment dfix R) :
    shiftedDivergence (shiftedEdgeField (fun ω=>
      ((Box.originCube R).minimiser ((Box.originCube R).volume_pos_iff.mpr fun _=>NeZero.pos R)
        (fun _ _=>zero_lt_one) (κ ω) P).2)) w=0 := by
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  let γ := fun ω=>(U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) P).2
  let a := fun ω=>γ ω-constField P.2
  have ha (ω : Environment dfix) (η : Site 3→ℝ) :
      U.edgeInner (edgeAvg η) 0=U.edgeInner (edgeAvg η) 0+U.edgeInner (grad η) (a ω) := by
    rw [U.edgeInner_zero_right,U.edgeInner_comm (grad η),zero_add]
    exact ((U.isAdmissible_minimiser hU (fun _ _=>zero_lt_one) (κ ω) P).2.2 η).symm
  have h := shifted_local_identity (R:=R) (fun _=>0) (fun _=>0) a ha w
  have he (v : ShiftedEnvironment dfix R) (i : Axis) :
      shiftedEdgeField a v i=shiftedEdgeField γ v i-P.2 i := by
    dsimp only [a]
    rw [shiftedEdgeField_sub,shiftedEdgeField_constField]
  unfold shiftedDivergence at h ⊢
  simp only [he,sub_sub_sub_cancel_right] at h
  change (∑ j : Axis,(shiftedEdgeField γ (shiftedTranslate (-unit j) w) j-shiftedEdgeField γ w j))=0
  linarith only [h]

/-- The stationary residual and full stream have identical divergences. -/
theorem shiftedDivergence_correctorDifference
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ) (P : Datum 3)
    (hκ : ∀ ω x y i j,κ (translate (-x) ω) (x+y) i j=κ ω y i j)
    (hskew : ∀ ω x i j,κ ω x i j= -κ ω x j i)
    (w : ShiftedEnvironment dfix R) :
    let U := Box.originCube R
    let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
    let r := shiftedEdgeField (fun ω=>U.correctorDifference hU (κ ω) P)
    let A := fun x j=>shiftedCorrectedGradient κ P (shiftedTranslate x w) j
    shiftedDivergence r w=adjDivFull (A+streamFull (κ w.1) A) 0 := by
  dsimp only
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  let Z := fun ω=>U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) P
  let F := fun ω=>(Z ω).1
  let Γ := fun ω=>(Z ω).2
  let A := fun x j=>shiftedCorrectedGradient κ P (shiftedTranslate x w) j
  let r := shiftedEdgeField (R:=R) (fun ω=>U.correctorDifference hU (κ ω) P)
  have hF (v : ShiftedEnvironment dfix R) (j : Axis) : shiftedEdgeField F v j=shiftedCorrectedGradient κ P v j := by
    simpa using shiftedEdgeField_correctedGradient_pow κ P v j 1
  have hS (x : Site 3) (j : Axis) :
      shiftedEdgeField (fun ω=>U.streamOp (κ ω) (F ω)) (shiftedTranslate x w) j =
        streamFull (κ w.1) A x j := by
    rw [shiftedEdgeField_streamOp_eq κ F (shiftedCorrectedGradient κ P) hκ hskew
      (fun v k y hy=>(shiftedCorrectedGradient_eq_cell κ P v k hy).symm)]
    unfold streamFull
    congr 1
    refine Finset.sum_congr rfl fun k _=>?_
    simp only [shiftedTranslate_comp,zero_add,zero_sub,A]
    have hh (z : Site 3) (a b : Axis) : κ (shiftedTranslate x w).1 z a b=κ w.1 (z+x) a b := by
      have h := hκ w.1 (-x) (z+x) a b
      simpa only [shiftedTranslate,neg_neg,show -x+(z+x)=z by abel] using h
    simp only [hh,zero_add,add_comm (unit j) x,show -unit k+x=x-unit k by abel,
      show -unit k+unit j+x=x-unit k+unit j by abel]
  have hr (x : Site 3) (j : Axis) :
      r (shiftedTranslate x w) j = A x j+streamFull (κ w.1) A x j-
        shiftedEdgeField Γ (shiftedTranslate x w) j := by
    have h : (fun ω=>U.correctorDifference hU (κ ω) P) =
        fun ω=>F ω+U.streamOp (κ ω) (F ω)-Γ ω := by
      funext ω
      simp only [Box.correctorDifference,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.fst_apply,
        Box.residualHom_apply,F,Γ,Z]
      abel
    dsimp only [r]
    rw [h,shiftedEdgeField_sub,shiftedEdgeField_add,hF,hS]
  have hd := shiftedDivergence_minimiser_snd κ P w
  change shiftedDivergence r w=_
  unfold shiftedDivergence at hd ⊢
  unfold adjDivFull
  have hr0 (j : Axis) := hr 0 j
  simp only [shiftedTranslate_zero] at hr0
  simp only [zero_sub,Pi.add_apply,hr,hr0]
  rw [show (∑ j : Axis, (A (-unit j) j + streamFull (κ w.1) A (-unit j) j -
      shiftedEdgeField Γ (shiftedTranslate (-unit j) w) j -
      (A 0 j + streamFull (κ w.1) A 0 j - shiftedEdgeField Γ w j)))=
      (∑ j : Axis,(A (-unit j) j + streamFull (κ w.1) A (-unit j) j -
        (A 0 j + streamFull (κ w.1) A 0 j))) -
      (∑ j : Axis,(shiftedEdgeField Γ (shiftedTranslate (-unit j) w) j - shiftedEdgeField Γ w j)) by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _=>by ring]
  change _ - _ = _
  rw [show (∑ j : Axis,(shiftedEdgeField Γ (shiftedTranslate (-unit j) w) j - shiftedEdgeField Γ w j))=0 from hd,sub_zero]

/-- The low-frequency correction current in the drift identity. -/
noncomputable def shiftedTransportCurrent
    (v : Environment dfix→Axis→ℝ) (u : ShiftedEnvironment dfix R→ℝ)
    (w : ShiftedEnvironment dfix R) (i : Axis) : ℝ :=
  -v w.1 i*(u w+u (shiftedTranslate (unit i) w))/2

theorem shiftedDivergence_transportCurrent (v : Environment dfix→Axis→ℝ)
    (u : ShiftedEnvironment dfix R→ℝ) (w : ShiftedEnvironment dfix R)
    (hv : ∀ i : Axis,v (translate (-unit i) w.1) i=v w.1 i) :
    shiftedDivergence (shiftedTransportCurrent v u) w=
      (∑ i : Axis,v w.1 i*(u (shiftedTranslate (unit i) w)-u (shiftedTranslate (-unit i) w)))/2 := by
  unfold shiftedDivergence shiftedTransportCurrent
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _=>?_
  simp only [shiftedTranslate_comp,add_neg_cancel,shiftedTranslate_zero]
  change -v (translate (-unit i) w.1) i * _ / 2 - _ = _
  rw [hv]
  ring

/-- The low-frequency part of the drift at the chosen Fourier cutoff. -/
noncomputable def cutoffLowDrift
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi))
    (ω : Environment dfix) (j : Axis) : ℝ :=
  if hj : j.val<dfix then realPartLp (lowFreqDrift ⟨j,hj⟩ (K ⟨j,hj⟩)) ω else 0

/-- Equation (equation) of the manuscript, with the actual cell minimizers,
Fourier stream and independent uniform shift. -/
theorem ae_shifted_corrector_drift
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (S : ℝ) :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ θ : CellShift R, ∀ i : Axis,
      let κ := multiplierPlaquette (fun j k=>cutLp (K j) k)
      let P : Datum 3 := (Pi.single i 1,S • Pi.single i 1)
      let w : ShiftedEnvironment dfix R := (ω,θ)
      let u := shiftedCorrector (R:=R) κ P
      let U := Box.originCube R
      let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
      let r := shiftedEdgeField (fun ω=>U.correctorDifference hU (κ ω) P)
      let v := cutoffLowDrift σ K
      let c := shiftedTransportCurrent v u
      (drift ω 0 i : ℝ)+shiftedGenerator u w =
        v ω i+shiftedDivergence (fun w j=>-r w j/2+c w j) w := by
  let m : StreamMultipliers dfix (2*Real.pi) := fun j k=>cutLp (K j) k
  let κ := multiplierPlaquette m
  let v := cutoffLowDrift σ K
  filter_upwards [ae_auxLatticeGenerator_cutoff σ K,ae_cutoff_stream_curl σ K,ae_cutoffFineDrift_eq σ K]
    with ω hgen hcurl hfine
  dsimp only at hgen hcurl
  intro θ i
  dsimp only
  let w : ShiftedEnvironment dfix R := (ω,θ)
  let P : Datum 3 := (Pi.single i 1,S • Pi.single i 1)
  let u := shiftedCorrector (R:=R) κ P
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  let r := shiftedEdgeField (R:=R) (fun ω=>U.correctorDifference hU (κ ω) P)
  let c := shiftedTransportCurrent v u
  let f := fun x : Site 3=>(x i:ℝ)+u (shiftedTranslate x w)
  have hstat (ω' : Environment dfix) (x y : Site 3) (j k : Axis) :
      κ (translate (-x) ω') (x+y) j k=κ ω' y j k := by
    simp only [κ,multiplierPlaquette,stationaryPlaquette,translate_translate,show x+y + -x=y by abel]
  have hskew := multiplierPlaquette_antisymm m
  have hgrad : grad f=fun x j=>shiftedCorrectedGradient κ P (shiftedTranslate x w) j := by
    funext x j
    simp only [grad,f,shiftedCorrectedGradient,u,P,shiftedTranslate_comp,Pi.add_apply,
      Int.cast_add,unit,Pi.single_apply]
    by_cases h : i=j
    · subst j; simp; ring
    · simp [h,Ne.symm h,add_comm x (Pi.single j 1)]
  have hr := shiftedDivergence_correctorDifference κ P hstat hskew w
  dsimp only at hr
  change shiftedDivergence r w=adjDivFull _ 0 at hr
  rw [←hgrad] at hr
  have hlow (j : Axis) : v (translate (-unit j) ω) j=v ω j := by
    by_cases hj : j.val<dfix
    · have h1 := hfine (-unit j) ⟨j,hj⟩
      have h2 := hfine 0 ⟨j,hj⟩
      have h3 := hcurl.2.1 (-unit j) j
      rw [neg_add_cancel,translate_zero] at h3
      rw [translate_zero] at h2
      have h4 : drift ω (-unit j) j=drift ω 0 j := by
        simpa [zero_add,neg_one_zsmul,unitVec,unit] using drift_add_zsmul_unitVec ω 0 j (-1)
      rw [h4] at h1
      dsimp only [v,cutoffLowDrift]
      rw [dif_pos hj,dif_pos hj]
      linarith only [h1,h2,h3]
    · simp [v,cutoffLowDrift,hj]
  have hc := shiftedDivergence_transportCurrent v u w hlow
  have hL : auxLatticeGenerator 1 ω f 0=(drift ω 0 i:ℝ)+shiftedGenerator u w := by
    rw [← auxLatticeGenerator_coord 1 ω 0 i]
    unfold auxLatticeGenerator shiftedGenerator
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _=>?_
    simp only [f,auxJumpRate,sub_self,zero_div,add_zero,zero_add,shiftedTranslate_zero]
    ring
  have hlin : (∑ j : Axis,v ω j*((unit j i:ℝ)-(-unit j i:ℝ)) /2)=v ω i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [unit_self]; ring
    · intro j _ hji
      simp [unit_of_ne hji.symm]
  have hlowpart : (∑ j : Axis,v ω j/2*(f (0+unit j)-f (0-unit j)))=
      v ω i+shiftedDivergence c w := by
    rw [hc]
    dsimp only [f]
    rw [← hlin,Finset.sum_div,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _=>?_
    simp only [zero_add,zero_sub,Pi.neg_apply,Int.cast_neg]
    ring
  have hG := hgen 1 f 0
  have hvdef (j : Axis) : (if hj : j.val<dfix then realPartLp (lowFreqDrift ⟨j,hj⟩ (K ⟨j,hj⟩)) (translate 0 ω)/2 else 0)=v ω j/2 := by
    by_cases hj : j.val<dfix <;> simp [v,cutoffLowDrift,hj]
  simp only [one_mul,hvdef] at hG
  change auxLatticeGenerator 1 ω f 0 = -(1/2)*adjDivFull
      (fun y j=>grad f y j+streamFull (κ ω) (grad f) y j) 0 +
      ∑ j : Axis,(v ω j/2)*(f (0+unit j)-f (0-unit j)) at hG
  have hG' : auxLatticeGenerator 1 ω f 0 = -shiftedDivergence r w/2+
      (v ω i+shiftedDivergence c w) := by
    rw [hG,hlowpart,hr]
    change -(1/2)*adjDivFull (grad f+streamFull (κ ω) (grad f)) 0+_ =
      -adjDivFull (grad f+streamFull (κ ω) (grad f)) 0/2+_
    ring
  change (drift ω 0 i:ℝ)+shiftedGenerator u w=v ω i+shiftedDivergence (fun w j=>-r w j/2+c w j) w
  rw [← hL,hG']
  unfold shiftedDivergence
  calc
    _ = v ω i+∑ j : Axis, (-(r (shiftedTranslate (-unit j) w) j-r w j)/2+
        (c (shiftedTranslate (-unit j) w) j-c w j)) := by
      rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_neg_distrib]
      ring
    _ = _ := by
      congr 1
      exact Finset.sum_congr rfl fun j _=>by ring

end OrientedLines

