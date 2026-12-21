module

public import OrientedLines.Model.ShiftedLocalIdentity
public import OrientedLines.Discrete.MeanSplit
public import OrientedLines.Discrete.CorrectorLocalBounds
public import OrientedLines.Model.ExceptionalMoments

/-! # Expectations and second moments of the stationary extensions -/

@[expose] public section
open MeasureTheory Finset Filter
open scoped ENNReal
namespace OrientedLines
open Discrete

variable {dfix R : ℕ} [NeZero R]
variable (a : Environment dfix→Site 3→Axis→ℝ)

omit [NeZero R] in
theorem measurable_shiftedEdgeField
    (ha : ∀ x i,Measurable fun ω=>a ω x i) (i : Axis) :
    Measurable fun w : ShiftedEnvironment dfix R=>shiftedEdgeField a w i := by
  simp only [shiftedEdgeField,shiftEdgeSet,Finset.sum_filter]
  refine Finset.measurable_sum _ fun x _=>?_
  have hS : MeasurableSet {w : ShiftedEnvironment dfix R | cellResidue R x=w.2} := by
    simpa only [Set.preimage,Set.mem_singleton_iff,eq_comm] using
      (measurableSet_singleton (cellResidue R x)).preimage measurable_snd
  exact Measurable.ite hS (measurable_const.mul ((ha x i).comp ((measurable_translate (-x)).comp measurable_fst))) measurable_const

theorem integrable_shiftedEdgeField
    (ha : ∀ i x, x∈(Box.originCube R).edgeSet i→Integrable (fun ω=>a ω x i) (environmentLaw dfix))
    (i : Axis) :
    Integrable (fun w : ShiftedEnvironment dfix R=>shiftedEdgeField a w i) (shiftedEnvironmentLaw R dfix) := by
  simp only [shiftedEdgeField,shiftEdgeSet,Finset.sum_filter]
  refine integrable_finsetSum _ fun x hx=>?_
  have hS : MeasurableSet {w : ShiftedEnvironment dfix R | cellResidue R x=w.2} := by
    simpa only [Set.preimage,Set.mem_singleton_iff,eq_comm] using
      (measurableSet_singleton (cellResidue R x)).preimage measurable_snd
  have hh := ((measurePreserving_translate (-x)).integrable_comp_of_integrable (ha i x hx)).const_mul
    ((Box.originCube R).edgeWeight x i)
  convert (hh.comp_fst (cellShiftLaw R)).indicator hS using 1
  ext w
  simp [Set.indicator]
  rfl

/-- Counting each edge position once in the uniform phase average. -/
theorem integral_shiftedEdgeField
    (ha : ∀ i x, x∈(Box.originCube R).edgeSet i→Integrable (fun ω=>a ω x i) (environmentLaw dfix))
    (i : Axis) :
    (∫ w : ShiftedEnvironment dfix R,shiftedEdgeField a w i ∂shiftedEnvironmentLaw R dfix) =
      (∑ x ∈ (Box.originCube R).edgeSet i, (Box.originCube R).edgeWeight x i*
        ∫ ω,a ω x i ∂environmentLaw dfix)/(R:ℝ)^3 := by
  have hI := integrable_shiftedEdgeField a ha i (R:=R)
  rw [shiftedEnvironmentLaw,integral_prod_symm _ hI,integral_cellShift]
  have hθ (θ : CellShift R) :
      (∫ ω,shiftedEdgeField a (ω,θ) i ∂environmentLaw dfix)=
        ∑ x ∈ shiftEdgeSet R θ i, (Box.originCube R).edgeWeight x i*
          ∫ ω,a ω x i ∂environmentLaw dfix := by
    unfold shiftedEdgeField
    simp only
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun x _=>?_
      rw [integral_const_mul]
      exact congrArg ((Box.originCube R).edgeWeight x i * ·)
        ((measurePreserving_translate (-x)).integral_comp' (f:=translateMeasurableEquiv (-x)) (fun ω=>a ω x i))
    · intro x hx
      exact ((measurePreserving_translate (-x)).integrable_comp_of_integrable
        (ha i x ((Finset.mem_filter.mp hx).1))).const_mul _
  simp_rw [hθ,shiftEdgeSet,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [inv_pow,div_eq_mul_inv,mul_comm]

/-- The total stationary current moment is no larger than its cell average. -/
theorem shiftedEdgeField_sq_le (w : ShiftedEnvironment dfix R) (i : Axis) :
    (shiftedEdgeField a w i)^2 ≤ shiftedEdgeField (fun ω x i=>a ω x i^2) w i := by
  let U := Box.originCube R
  let T := shiftEdgeSet R w.2 i
  let A := fun x=>a (translate (-x) w.1) x i
  let v := fun x=>U.edgeWeight x i
  have hv (x) (_ : x∈T) : 0≤v x := (U.edgeWeight_pos x i).le
  have h := abs_sum_weighted_le T v A (fun _=>1) hv
  simp only [mul_one,one_pow] at h
  change |shiftedEdgeField a w i| ≤ Real.sqrt (shiftedEdgeField (fun ω x i=>a ω x i^2) w i) *
    Real.sqrt (∑ x∈T,v x) at h
  have hv1 : ∑ x∈T,v x=1 := sum_shiftEdgeWeight R w.2 i
  rw [hv1,Real.sqrt_one,mul_one] at h
  have h0 : 0≤shiftedEdgeField (fun ω x i=>a ω x i^2) w i :=
    Finset.sum_nonneg fun x _=>mul_nonneg (U.edgeWeight_pos x i).le (sq_nonneg _)
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs,Real.sq_sqrt h0] at hh

theorem memLp_shiftedEdgeField
    (ham : ∀ x i,Measurable fun ω=>a ω x i)
    (ha : ∀ i x, x∈(Box.originCube R).edgeSet i→MemLp (fun ω=>a ω x i) 2 (environmentLaw dfix))
    (i : Axis) :
    MemLp (fun w : ShiftedEnvironment dfix R=>shiftedEdgeField a w i) 2 (shiftedEnvironmentLaw R dfix) ∧
    (∫ w : ShiftedEnvironment dfix R,shiftedEdgeField a w i^2 ∂shiftedEnvironmentLaw R dfix) ≤
      (∑ x ∈ (Box.originCube R).edgeSet i, (Box.originCube R).edgeWeight x i*
        ∫ ω,a ω x i^2 ∂environmentLaw dfix)/(R:ℝ)^3 := by
  have hm := measurable_shiftedEdgeField a ham i (R:=R)
  have hI := integrable_shiftedEdgeField (fun ω x i=>a ω x i^2)
    (fun i x hx=>(ha i x hx).integrable_sq) i (R:=R)
  have hsq : Integrable (fun w : ShiftedEnvironment dfix R=>shiftedEdgeField a w i^2)
      (shiftedEnvironmentLaw R dfix) :=
    hI.mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun w=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact shiftedEdgeField_sq_le a w i)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hsq,?_⟩
  exact (integral_mono hsq hI (fun w=>shiftedEdgeField_sq_le a w i)).trans_eq
    (integral_shiftedEdgeField _ (fun i x hx=>(ha i x hx).integrable_sq) i)

theorem measurable_shiftedVertexDensity
    (ha : ∀ x i,Measurable fun ω=>a ω x i) :
    Measurable (shiftedVertexDensity (R:=R) a) := by
  unfold shiftedVertexDensity
  refine (Finset.measurable_sum _ fun i _=>?_).div_const _
  have hm := measurable_shiftedEdgeField a ha i (R:=R)
  exact hm.add (hm.comp (measurePreserving_shiftedTranslate (-unit i)).measurable)

private theorem integral_shiftedTranslate (x : Site 3)
    {f : ShiftedEnvironment dfix R→ℝ} (hf : AEStronglyMeasurable f (shiftedEnvironmentLaw R dfix)) :
    (∫ w,f (shiftedTranslate x w) ∂shiftedEnvironmentLaw R dfix)=
      ∫ w,f w ∂shiftedEnvironmentLaw R dfix := by
  have h := measurePreserving_shiftedTranslate (dfix:=dfix) (R:=R) x
  have hf' : AEStronglyMeasurable f (Measure.map (shiftedTranslate x) (shiftedEnvironmentLaw R dfix)) := by
    rw [h.map_eq]; exact hf
  rw [← integral_map h.measurable.aemeasurable hf',h.map_eq]

/-- The mean of an extended density equals the mean of its cell average. -/
theorem integral_shiftedVertexDensity
    (ha : ∀ i x, x∈(Box.originCube R).edgeSet i→Integrable (fun ω=>a ω x i) (environmentLaw dfix)) :
    Integrable (shiftedVertexDensity (R:=R) a) (shiftedEnvironmentLaw R dfix) ∧
    (∫ w,shiftedVertexDensity (R:=R) a w ∂shiftedEnvironmentLaw R dfix)=
      ∫ ω,(Box.originCube R).edgeInner (fun _ _=>1) (a ω) ∂environmentLaw dfix := by
  let U := Box.originCube R
  let μ := shiftedEnvironmentLaw R dfix
  let A := shiftedEdgeField (R:=R) a
  let B := fun w i=>A (shiftedTranslate (-unit i) w) i
  have hA (i : Axis) := integrable_shiftedEdgeField a ha i (R:=R)
  have hB (i : Axis) : Integrable (fun w=>B w i) μ :=
    (measurePreserving_shiftedTranslate (-unit i)).integrable_comp_of_integrable (hA i)
  have hvol : (U.volume:ℝ)=(R:ℝ)^3 := by simp [U,Box.originCube,Box.volume]
  unfold shiftedVertexDensity
  refine ⟨(integrable_finsetSum _ fun i _=>(hA i).add (hB i)).div_const 2,?_⟩
  change (∫ w,(∑ i : Axis,(A w i+B w i))/2 ∂μ)=_
  rw [integral_div,integral_finsetSum _ (fun i _=>show Integrable (fun w=>A w i+B w i) μ from (hA i).add (hB i))]
  have hh (i : Axis) :
      (∫ w,(A w i+B w i) ∂μ)=2*
        ((∑ x∈U.edgeSet i,U.edgeWeight x i*∫ ω,a ω x i ∂environmentLaw dfix)/(R:ℝ)^3) := by
    rw [integral_add (hA i) (hB i)]
    change (∫ w,A w i ∂μ)+(∫ w,A (shiftedTranslate (-unit i) w) i ∂μ)=_
    rw [integral_shiftedTranslate (-unit i) (hA i).aestronglyMeasurable,
      integral_shiftedEdgeField a ha i]
    ring
  change (∑ i : Axis, (∫ w,(A w i+B w i) ∂μ))/2=_
  simp_rw [hh,← Finset.mul_sum,← Finset.sum_div]
  have he (ω : Environment dfix) :
      U.edgeInner (fun _ _=>1) (a ω)=
      (∑ i : Axis,∑ x∈U.edgeSet i,U.edgeWeight x i*a ω x i)/(R:ℝ)^3 := by
    unfold Box.edgeInner
    rw [hvol]
    simp only [mul_one]
    rw [U.sum_edges (fun x i=>U.edgeWeight x i*a ω x i)]
  change _ = ∫ ω,U.edgeInner (fun _ _=>1) (a ω) ∂environmentLaw dfix
  simp_rw [he]
  rw [integral_div,integral_finsetSum]
  · have hi (i : Axis) :
        (∫ ω,∑ x∈U.edgeSet i,U.edgeWeight x i*a ω x i ∂environmentLaw dfix)=
          ∑ x∈U.edgeSet i,U.edgeWeight x i*∫ ω,a ω x i ∂environmentLaw dfix := by
      rw [integral_finsetSum _ (fun x hx=>show Integrable (fun ω=>U.edgeWeight x i*a ω x i) (environmentLaw dfix) from (ha i x hx).const_mul _)]
      simp_rw [integral_const_mul]
      rfl
    simp_rw [hi]
    ring
  · intro i _
    exact integrable_finsetSum _ fun x hx=>(ha i x hx).const_mul _

/-- A cell edge norm controls every individual edge value. -/
theorem _root_.OrientedLines.Discrete.Box.abs_edge_le_norm {d : ℕ} (U : Box d) (hU : 0<U.volume)
    (F : Site d→Fin d→ℝ) (e : ↥U.edges) :
    |F e.val.1 e.val.2| ≤ (U.edgeScale e)⁻¹*‖U.weightedEdgeRestrict F‖ := by
  have h := PiLp.norm_apply_le (U.weightedEdgeRestrict F) e
  change ‖(U.weightedEdgeRestrict F).ofLp e‖≤_ at h
  rw [U.weightedEdgeRestrict_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (U.edgeScale_pos hU e)] at h
  rw [← div_eq_inv_mul,le_div_iff₀ (U.edgeScale_pos hU e)]
  simpa only [mul_comm] using h

theorem memLp_edge_of_memLp_cellNorm
    (ham : ∀ x i,Measurable fun ω=>a ω x i)
    (ha : MemLp (fun ω=>‖(Box.originCube R).weightedEdgeRestrict (a ω)‖) 2 (environmentLaw dfix))
    (i : Axis) (x : Site 3) (hx : x∈(Box.originCube R).edgeSet i) :
    MemLp (fun ω=>a ω x i) 2 (environmentLaw dfix) := by
  let U := Box.originCube R
  have hU : 0<U.volume := U.volume_pos_iff.mpr (fun _=>NeZero.pos R)
  let e : ↥U.edges := ⟨(x,i),U.mem_edges.mpr (U.mem_edgeSet_iff.mp hx)⟩
  exact (ha.const_mul ((U.edgeScale e)⁻¹)).mono' (ham x i).aestronglyMeasurable
    (Eventually.of_forall fun ω=>by
      rw [Real.norm_eq_abs]
      exact U.abs_edge_le_norm hU (a ω) e)

/-- Summing the second moments of the stationary current gives the cell norm bound. -/
theorem shifted_current_second_moment
    (ham : ∀ x i,Measurable fun ω=>a ω x i)
    (ha : MemLp (fun ω=>‖(Box.originCube R).weightedEdgeRestrict (a ω)‖) 2 (environmentLaw dfix)) :
    (∀ i : Axis, MemLp (fun w : ShiftedEnvironment dfix R=>shiftedEdgeField a w i) 2 (shiftedEnvironmentLaw R dfix)) ∧
    (∫ w : ShiftedEnvironment dfix R,∑ i : Axis,shiftedEdgeField a w i^2 ∂shiftedEnvironmentLaw R dfix) ≤
      ∫ ω,‖(Box.originCube R).weightedEdgeRestrict (a ω)‖^2 ∂environmentLaw dfix := by
  let U := Box.originCube R
  let μ := shiftedEnvironmentLaw R dfix
  have he := memLp_edge_of_memLp_cellNorm a ham ha
  have hh (i : Axis) := memLp_shiftedEdgeField a ham he i
  refine ⟨fun i=>(hh i).1,?_⟩
  rw [integral_finsetSum _ (fun i _=>(hh i).1.integrable_sq)]
  refine (Finset.sum_le_sum fun i _=>(hh i).2).trans_eq ?_
  have hvol : (U.volume:ℝ)=(R:ℝ)^3 := by simp [U,Box.originCube,Box.volume]
  have heq (ω : Environment dfix) :
      ‖U.weightedEdgeRestrict (a ω)‖^2 =
        (∑ i : Axis,∑ x∈U.edgeSet i,U.edgeWeight x i*a ω x i^2)/(R:ℝ)^3 := by
    rw [U.norm_sq_weightedEdgeRestrict,Box.edgeInner,hvol,
      U.sum_edges (fun x i=>U.edgeWeight x i*a ω x i*a ω x i)]
    congr 1
    refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun x _=>?_
    ring
  change _ = ∫ ω,‖U.weightedEdgeRestrict (a ω)‖^2 ∂environmentLaw dfix
  simp_rw [heq]
  rw [←Finset.sum_div,integral_div,integral_finsetSum]
  · have hi (i : Axis) :
        (∫ ω,∑ x∈U.edgeSet i,U.edgeWeight x i*a ω x i^2 ∂environmentLaw dfix)=
          ∑ x∈U.edgeSet i,U.edgeWeight x i*∫ ω,a ω x i^2 ∂environmentLaw dfix := by
      rw [integral_finsetSum _ (fun x hx=>show Integrable (fun ω=>U.edgeWeight x i*a ω x i^2) (environmentLaw dfix) from (he i x hx).integrable_sq.const_mul _)]
      simp_rw [integral_const_mul]
      rfl
    simp_rw [hi]
    rfl
  · intro i _
    exact integrable_finsetSum _ fun x hx=>(he i x hx).integrable_sq.const_mul _

/-- The stationary vertex density has second moment at most three times
the cell mean square of the edge density. -/
theorem shifted_vertex_second_moment
    (ham : ∀ x i,Measurable fun ω=>a ω x i)
    (ha : MemLp (fun ω=>‖(Box.originCube R).weightedEdgeRestrict (a ω)‖) 2 (environmentLaw dfix)) :
    MemLp (shiftedVertexDensity (R:=R) a) 2 (shiftedEnvironmentLaw R dfix) ∧
    (∫ w,shiftedVertexDensity (R:=R) a w^2 ∂shiftedEnvironmentLaw R dfix)≤
      3*∫ ω,‖(Box.originCube R).weightedEdgeRestrict (a ω)‖^2 ∂environmentLaw dfix := by
  let μ := shiftedEnvironmentLaw R dfix
  let A := shiftedEdgeField (R:=R) a
  let B := fun w i=>A (shiftedTranslate (-unit i) w) i
  let M := shiftedVertexDensity (R:=R) a
  have hh := shifted_current_second_moment a ham ha
  have hA (i : Axis) := (hh.1 i).integrable_sq
  have hB (i : Axis) : Integrable (fun w=>B w i^2) μ :=
    (measurePreserving_shiftedTranslate (-unit i)).integrable_comp_of_integrable (hA i)
  let Z := fun w=>3/2*(∑ i : Axis,(A w i^2+B w i^2))
  have hZ : Integrable Z μ := (integrable_finsetSum _ fun i _=>(hA i).add (hB i)).const_mul _
  have hle (w) : M w^2≤Z w := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Axis=>(1:ℝ))
      (fun i=>A w i+B w i)
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hc
    norm_num [Axis] at hc
    have hsum : (∑ i : Axis,(A w i+B w i)^2)≤2*(∑ i : Axis,(A w i^2+B w i^2)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _=>by nlinarith only [sq_nonneg (A w i-B w i)]
    change ((∑ i : Axis,(A w i+B w i))/2)^2≤_
    dsimp [Z]
    nlinarith only [hc,hsum]
  have hM := measurable_shiftedVertexDensity a ham (R:=R)
  have hI : Integrable (fun w=>M w^2) μ :=
    hZ.mono' (hM.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun w=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hle w)
  refine ⟨(memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mpr hI,
    (integral_mono hI hZ hle).trans ?_⟩
  have hZint : (∫ w,Z w ∂μ)=3*(∫ w,∑ i : Axis,A w i^2 ∂μ) := by
    unfold Z
    rw [integral_const_mul,integral_finsetSum _ (fun i _=>show Integrable (fun w=>A w i^2+B w i^2) μ from (hA i).add (hB i)),
      integral_finsetSum _ (fun i _=>hA i)]
    have he (i : Axis) :
        (∫ w,(A w i^2+B w i^2) ∂μ)=2*(∫ w,A w i^2 ∂μ) := by
      rw [integral_add (hA i) (hB i)]
      change (∫ w,A w i^2 ∂μ)+(∫ w,A (shiftedTranslate (-unit i) w) i^2 ∂μ)=_
      rw [integral_shiftedTranslate (-unit i) (hA i).aestronglyMeasurable]
      ring
    simp_rw [he,←Finset.mul_sum]
    ring
  rw [hZint]
  exact mul_le_mul_of_nonneg_left hh.2 (by norm_num)

end OrientedLines
