module

public import OrientedLines.Model.ShiftedDensityInequalities

/-! # Bracket identity for the corrected walk and its paired defect -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

variable {R : ℕ} [NeZero R]

/-- The predictable bracket density of a corrected coordinate at unit rate. -/
noncomputable def shiftedBracketDensity
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ) (P : Datum 3)
    (w : ShiftedEnvironment dfix R) : ℝ :=
  (∑ i : Axis, ((1+(drift w.1 0 i:ℝ))*shiftedCorrectedGradient κ P w i^2+
    (1-(drift w.1 0 i:ℝ))*shiftedCorrectedGradient κ P (shiftedTranslate (-unit i) w) i^2))/2

theorem shiftedBracketDensity_eq_split
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ) (P : Datum 3)
    (w : ShiftedEnvironment dfix R) :
    let U := Box.originCube R
    let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
    let F := fun ω x i=>(U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) P).1 x i
    let J := fun w i=>(drift w.1 0 i:ℝ)*shiftedCorrectedGradient κ P w i^2
    shiftedBracketDensity κ P w = shiftedVertexDensity (fun ω x i=>F ω x i^2) w-
      shiftedDivergence J w/2 := by
  dsimp only
  have hφ (i : Axis) : drift (shiftedTranslate (-unit i) w).1 0 i=drift w.1 0 i := by
    change drift (translate (-unit i) w.1) 0 i=_
    rw [drift_translate,add_zero]
    simpa only [zero_add,neg_one_zsmul,unitVec,unit] using drift_add_zsmul_unitVec w.1 0 i (-1)
  unfold shiftedBracketDensity shiftedVertexDensity shiftedDivergence
  simp_rw [shiftedEdgeField_correctedGradient_pow κ P, hφ,← sub_div,← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _=>by ring

/-- The pointwise stationary bound (rpoint) for the extended difference of
the two minimizing gradients. -/
theorem shifted_correctorDifference_sq_le
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ) {S : ℝ} (hS : 0<S)
    (p : Axis→ℝ) (hp : ∀ i : Axis,dfix ≤ i.val → p i=0)
    (w : ShiftedEnvironment dfix R) :
    let U := Box.originCube R
    let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
    let r := shiftedEdgeField (fun ω=>U.correctorDifference hU (κ ω) (p,S • p))
    let g := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix S 1))
    (∑ i : Axis,(r w i^2+r (shiftedTranslate (-unit i) w) i^2))≤4*S*(∑ i,p i^2)*g w := by
  dsimp only
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  let a := fun ω=>U.correctorDifference hU (κ ω) (p,S • p)
  let b := fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix S 1)
  let r := shiftedEdgeField (R:=R) a
  let C := 2*S*(∑ i,p i^2)
  have h (ω : Environment dfix) (x : Site 3) (i : Axis) (he : (x,i)∈U.edges) :
      a ω x i^2≤(C • b ω) x i :=
    U.physical_corrector_difference_sq_le (fun _=>NeZero.pos R) hU (κ ω) hS p hp he
  have he (w : ShiftedEnvironment dfix R) (i : Axis) : r w i^2≤C*shiftedEdgeField b w i := by
    refine (shiftedEdgeField_sq_le a w i).trans ?_
    refine (shiftedEdgeField_mono (fun ω x i=>a ω x i^2) (fun ω=>C • b ω) h w i).trans_eq ?_
    exact shiftedEdgeField_smul C b w i
  change (∑ i : Axis,(r w i^2+r (shiftedTranslate (-unit i) w) i^2))≤4*S*(∑ i,p i^2)*shiftedVertexDensity b w
  calc
    _ ≤ ∑ i : Axis,(C*shiftedEdgeField b w i+C*shiftedEdgeField b (shiftedTranslate (-unit i) w) i) :=
      Finset.sum_le_sum fun i _=>add_le_add (he w i) (he _ i)
    _ = _ := by simp only [shiftedVertexDensity,← mul_add,← Finset.mul_sum,C]; ring

/-- The error term in the bracket splitting, with the actual stationary
energy and defect in the pointwise bound. -/
theorem shiftedBracket_error_bound
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ) {S : ℝ} (hS : 0<S)
    (p : Axis→ℝ) (hp : ∀ i : Axis,dfix ≤ i.val → p i=0)
    (hp2 : (∑ i,p i^2)≤4)
    (w : ShiftedEnvironment dfix R) :
    let U := Box.originCube R
    let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
    let d := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumDensity hU (κ ω) (p,S • p))
    let g := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix S 1))
    let J := fun w i=>(drift w.1 0 i:ℝ)*shiftedCorrectedGradient κ (p,S • p) w i^2
    ∃ ε : ℝ, shiftedBracketDensity κ (p,S • p) w=d w/2-shiftedDivergence J w/2+ε ∧
      |ε|≤2*Real.sqrt (S*g w*d w) := by
  dsimp only
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  let P : Datum 3 := (p,S • p)
  let F := fun ω=>(U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) P).1
  let G := fun ω=>grad (U.secondMinimisingPotential hU zero_lt_one (κ ω) P)
  let a := fun ω=>F ω-G ω
  let b := fun ω=>F ω+G ω
  let d := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumDensity hU (κ ω) P)
  let g := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix S 1))
  let M := fun (f : Environment dfix→Site 3→Axis→ℝ)=>shiftedVertexDensity f w
  let ε := M (fun ω x i=>F ω x i^2)-d w/2
  have hsplit := shiftedBracketDensity_eq_split κ P w
  refine ⟨ε,?_,?_⟩
  · dsimp only [ε,M]
    exact hsplit.trans (by ring)
  · have ha (ω : Environment dfix) (x : Site 3) (i : Axis) (he : (x,i)∈U.edges) :
        a ω x i^2≤((8*S) • U.localDefectDensity hU (κ ω) (lineWeights dfix S 1)) x i := by
      have ht := U.physical_corrector_difference_sq_le (fun _=>NeZero.pos R) hU (κ ω) hS p hp he
      rw [U.correctorDifference_apply (fun _=>NeZero.pos R) hU (κ ω) P he] at ht
      refine ht.trans ?_
      change 2*S*(∑ i,p i^2)*U.localDefectDensity hU (κ ω) (lineWeights dfix S 1) x i≤
        8*S*U.localDefectDensity hU (κ ω) (lineWeights dfix S 1) x i
      exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hp2 (by positivity : 0≤2*S)])
        (U.localDefectDensity_nonneg hU (κ ω) _ _ _)
    have haM : M (fun ω x i=>a ω x i^2)≤8*S*g w := by
      refine (shiftedVertexDensity_mono _ _ ha w).trans_eq ?_
      exact shiftedVertexDensity_smul (8*S) _ w
    have hbM : M (fun ω x i=>b ω x i^2)≤2*d w := by
      refine (shiftedVertexDensity_mono _ (fun ω=>(2:ℝ) • U.localDatumDensity hU (κ ω) P) ?_ w).trans_eq
        (shiftedVertexDensity_smul 2 _ w)
      intro ω x i _
      change (F ω x i+G ω x i)^2≤2*(F ω x i*F ω x i+G ω x i*G ω x i)
      nlinarith only [sq_nonneg (F ω x i-G ω x i)]
    have he : ε = M (fun ω=>a ω*b ω)/2 := by
      have hD : (fun ω=>U.localDatumDensity hU (κ ω) P) =
          fun ω=>(fun x i=>F ω x i^2)+(fun x i=>G ω x i^2) := by
        funext ω x i
        change F ω x i*F ω x i+G ω x i*G ω x i=F ω x i^2+G ω x i^2
        ring
      have hAB : (fun ω=>a ω*b ω) = fun ω=>(fun x i=>F ω x i^2)-(fun x i=>G ω x i^2) := by
        funext ω x i
        change (F ω x i-G ω x i)*(F ω x i+G ω x i)=F ω x i^2-G ω x i^2
        ring
      dsimp only [ε,d,M]
      rw [hD,hAB,shiftedVertexDensity_add,shiftedVertexDensity_sub]
      simp only [Pi.sub_apply]
      ring
    have hg0 : 0≤g w := shiftedVertexDensity_nonneg _ (fun ω x i _=>U.localDefectDensity_nonneg hU (κ ω) _ x i) w
    have hd0 : 0≤d w := shiftedVertexDensity_nonneg _ (fun ω x i _=>by
      change 0≤F ω x i*F ω x i+G ω x i*G ω x i
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) w
    rw [he,abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    refine (div_le_div_of_nonneg_right (shiftedVertexDensity_abs_mul_le a b w) (by norm_num)).trans ?_
    calc
      _ ≤ Real.sqrt (8*S*g w)*Real.sqrt (2*d w)/2 := by
        gcongr
      _ = 2*Real.sqrt (S*g w*d w) := by
        rw [← Real.sqrt_mul (by positivity),show (8*S*g w)*(2*d w)=16*(S*g w*d w) by ring,
          Real.sqrt_mul (by norm_num),show Real.sqrt 16=4 by rw [show (16:ℝ)=(4:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]]
        ring

end OrientedLines
