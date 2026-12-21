module
public import OrientedLines.Model.MixedCutoffSchedule
public import OrientedLines.Model.ShiftedBracketMoments

/-! # Integrated bracket error for the mixed-direction corrector -/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete Analysis
variable {dfix R : ℕ} [NeZero R]

theorem walkOccupation_const_mul_fun (a : ℝ) (f : Lattice→ℝ) (t : ℝ≥0) (z : WalkSpace) :
    walkOccupation (fun x=>a*f x) t z=a*walkOccupation f t z := by
  unfold walkOccupation
  exact intervalIntegral.integral_const_mul a _

private theorem two_sqrt_le_weighted {x y b : ℝ} (hx : 0≤x) (hy : 0≤y) (hb : 0<b) :
    2*Real.sqrt (x*y)≤b*x+y/b := by
  have hh : (b*x)*(y/b)=x*y := by field_simp
  have h₀ : 0≤b*x+y/b := by positivity
  have h₁ := sq_nonneg (b*x-y/b)
  have h₂ := Real.sq_sqrt (mul_nonneg hx hy)
  have h₃ : Real.sqrt (x*y)≤(b*x+y/b)/2 := (Real.sqrt_le_iff.mpr
    ⟨by positivity,by nlinarith only [hh,h₁]⟩)
  linarith only [h₃]

/-- Integration of the pointwise bracket error, with any positive weight
for the defect and the reciprocal weight for the energy. -/
theorem walkOccupation_shiftedBracket_error_le
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ) {s : ℝ} (hs : 0<s)
    (p : Axis→ℝ) (hp : ∀ i : Axis,dfix ≤ i.val → p i=0) (hp₂ : (∑ i,p i^2)≤4)
    (w : ShiftedEnvironment dfix R) (z : WalkSpace) (t : ℝ≥0)
    {b : ℝ} (hb : 0<b) :
    let U := Box.originCube R
    let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
    let d := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumDensity hU (κ ω) (p,s • p))
    let g := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
    let J := fun (w : ShiftedEnvironment dfix R) i=>(drift w.1 0 i:ℝ)*shiftedCorrectedGradient κ (p,s • p) w i^2
    let ε := fun (w : ShiftedEnvironment dfix R)=>shiftedBracketDensity κ (p,s • p) w-d w/2+shiftedDivergence J w/2
    walkOccupation (fun x=>|ε (shiftedTranslate x w)|) t z ≤
      (b*s)*walkOccupation (fun x=>g (shiftedTranslate x w)) t z+
      b⁻¹*walkOccupation (fun x=>d (shiftedTranslate x w)) t z := by
  dsimp only
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  let d := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumDensity hU (κ ω) (p,s • p))
  let g := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
  let J := fun (w : ShiftedEnvironment dfix R) i=>(drift w.1 0 i:ℝ)*shiftedCorrectedGradient κ (p,s • p) w i^2
  let ε := fun (w : ShiftedEnvironment dfix R)=>shiftedBracketDensity κ (p,s • p) w-d w/2+shiftedDivergence J w/2
  have hg (v : ShiftedEnvironment dfix R) : 0≤g v := shiftedVertexDensity_nonneg _ (fun ω x i _=>
    U.localDefectDensity_nonneg hU (κ ω) _ x i) v
  have hd (v : ShiftedEnvironment dfix R) : 0≤d v := shiftedVertexDensity_nonneg _ (fun ω x i _=>by
    dsimp only [Box.localDatumDensity,Pi.add_apply,Pi.mul_apply]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) v
  have hε (v : ShiftedEnvironment dfix R) : |ε v|≤(b*s)*g v+b⁻¹*d v := by
    obtain ⟨e,he,hE⟩ := shiftedBracket_error_bound κ hs p hp hp₂ v
    have heq : ε v=e := by dsimp only [ε]; linarith only [he]
    rw [heq]
    refine hE.trans ?_
    have hh := two_sqrt_le_weighted (mul_nonneg hs.le (hg v)) (hd v) hb
    change 2*Real.sqrt (s*g v*d v)≤(b*s)*g v+b⁻¹*d v
    simpa only [mul_assoc,div_eq_mul_inv,mul_comm,mul_left_comm] using hh
  change walkOccupation (fun x=>|ε (shiftedTranslate x w)|) t z≤_
  refine (walkOccupation_mono_fun _ _ (fun x=>hε (shiftedTranslate x w)) t z).trans_eq ?_
  rw [walkOccupation_add_fun,walkOccupation_const_mul_fun,walkOccupation_const_mul_fun]

/-- On the occupation event used in Section 6.2 the integrated
bracket error is of order `T*s^(1-β/2)`. -/
theorem walkOccupation_shiftedBracket_error_on_good
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ) {s : ℝ} (hs : 0<s)
    (p : Axis→ℝ) (hp : ∀ i : Axis,dfix ≤ i.val → p i=0) (hp₂ : (∑ i,p i^2)≤4)
    (w : ShiftedEnvironment dfix R) (z : WalkSpace) (t : ℝ≥0)
    (T β C D : ℝ) :
    let U := Box.originCube R
    let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
    let d := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumDensity hU (κ ω) (p,s • p))
    let g := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
    let J := fun (w : ShiftedEnvironment dfix R) i=>(drift w.1 0 i:ℝ)*shiftedCorrectedGradient κ (p,s • p) w i^2
    let ε := fun (w : ShiftedEnvironment dfix R)=>shiftedBracketDensity κ (p,s • p) w-d w/2+shiftedDivergence J w/2
    walkOccupation (fun x=>g (shiftedTranslate x w)) t z≤C*T*s^(-β) →
    walkOccupation (fun x=>d (shiftedTranslate x w)) t z≤D*T*s →
    walkOccupation (fun x=>|ε (shiftedTranslate x w)|) t z≤(C+D)*T*s^(1-β/2) := by
  dsimp only
  intro hg hd
  let b := s^(β/2)
  have hb : 0<b := Real.rpow_pos_of_pos hs _
  have h := walkOccupation_shiftedBracket_error_le κ hs p hp hp₂ w z t hb
  dsimp only at h
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hg (mul_nonneg hb.le hs.le))
    (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hb.le))).trans_eq ?_)
  have h₁ : b*s*s^(-β)=s^(1-β/2) := by
    dsimp [b]
    nth_rw 2 [←Real.rpow_one s]
    rw [←Real.rpow_add hs,←Real.rpow_add hs]
    congr 1
    ring
  have h₂ : b⁻¹*s=s^(1-β/2) := by
    dsimp [b]
    rw [←Real.rpow_neg hs.le]
    nth_rw 2 [←Real.rpow_one s]
    rw [←Real.rpow_add hs]
    congr 1
    ring
  calc
    _ = C*T*(b*s*s^(-β))+D*T*(b⁻¹*s) := by ring
    _ = _ := by rw [h₁,h₂];ring

end OrientedLines
