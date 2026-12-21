module

public import OrientedLines.Model.MeanFine
public import OrientedLines.Model.NormalizedStream
public import OrientedLines.Model.ConstantTrialOscillation
/-! # The two corrections to the finite-cell response -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

namespace Discrete.Box
variable (U : Box 3)

/-- Embed an edge field as the second component of the response. -/
noncomputable def secondResponse : U.EdgeSpace →L[ℝ] U.ResponseSpace :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp (LinearMap.inr ℝ U.EdgeSpace U.EdgeSpace))

theorem secondResponse_apply (z : U.EdgeSpace) :
    U.secondResponse z=WithLp.toLp 2 (0,z) := rfl

theorem norm_sq_secondResponse (z : U.EdgeSpace) :
    ‖U.secondResponse z‖^2=‖z‖^2 := by
  rw [secondResponse_apply,WithLp.prod_norm_sq_eq_of_L2]
  simp

theorem inner_secondResponse (y : U.ResponseSpace) (z : U.EdgeSpace) :
    ⟪y,U.secondResponse z⟫=⟪U.responseSnd y,z⟫ := by
  rw [secondResponse_apply,WithLp.prod_inner_apply]
  change ⟪y.ofLp.1,0⟫+⟪y.ofLp.2,z⟫=⟪y.ofLp.2,z⟫
  simp

noncomputable def projectedResponse (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ₀ κ₁ : Site 3→Axis→Axis→ℝ) : Datum 3→ₗ[ℝ] U.ResponseSpace :=
  U.secondResponse.toLinearMap.comp ((Real.sqrt ν)⁻¹ •
    (U.gradientProjection.toLinearMap.comp (U.weightedEdgeRestrict.comp
      ((U.streamHom κ₁).comp (gradHom.comp (U.zeroBoundary.subtype.comp
        (U.minimisingPotential hU (fun _ _=>hν) κ₀)))))))

theorem projectedResponse_eq (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ₀ κ₁ : Site 3→Axis→Axis→ℝ) (P : Datum 3) :
    U.projectedResponse hU hν κ₀ κ₁ P=U.secondResponse ((Real.sqrt ν)⁻¹ •
      U.gradientProjection (U.weightedEdgeRestrict (U.streamOp κ₁
        (grad (U.minimisingPotential hU (fun _ _=>hν) κ₀ P))))) := rfl

theorem norm_sq_projectedResponse (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ₀ κ₁ : Site 3→Axis→Axis→ℝ) (P : Datum 3) :
    ‖U.projectedResponse hU hν κ₀ κ₁ P‖^2=ν⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict
      (U.streamOp κ₁ (grad (U.minimisingPotential hU (fun _ _=>hν) κ₀ P))))‖^2 := by
  rw [projectedResponse_eq,norm_sq_secondResponse,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    mul_pow,inv_pow,Real.sq_sqrt hν.le]

theorem aestronglyMeasurable_weightedEdgeRestrict {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (F : Ω→Site 3→Axis→ℝ) (hF : ∀ x i,AEMeasurable (fun ω=>F ω x i) μ) :
    AEStronglyMeasurable (fun ω=>U.weightedEdgeRestrict (F ω)) μ := by
  change AEStronglyMeasurable (fun ω=>WithLp.toLp 2 (fun e : ↥U.edges=>U.edgeScale e*F ω e.val.1 e.val.2)) μ
  apply (PiLp.continuous_toLp 2 (fun _ : ↥U.edges=>ℝ)).comp_aestronglyMeasurable
  exact (aemeasurable_pi_lambda _ fun (e : ↥U.edges)=>aemeasurable_const.mul (hF e.val.1 e.val.2)).aestronglyMeasurable

theorem memLp_weightedEdgeRestrict {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (F : Ω→Site 3→Axis→ℝ) (hF : ∀ x i,MemLp (fun ω=>F ω x i) 2 μ) :
    MemLp (fun ω=>U.weightedEdgeRestrict (F ω)) 2 μ := by
  apply MemLp.of_eval_piLp
  intro e
  exact (hF e.val.1 e.val.2).const_mul _

end Discrete.Box

theorem memLp_secondResponse_oscillation (U : Box 3) (m : StreamMultipliers dfix (2*Real.pi))
    (ν : ℝ) (p : Axis→ℝ) :
    let F := fun ω=>U.streamOp (multiplierPlaquette m ω) (constField p)
    MemLp (fun ω=>U.secondResponse (-(Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict
      (F ω-constField (U.edgeMean (F ω))))) 2 (environmentLaw dfix) := by
  dsimp only
  let F := fun ω=>U.streamOp (multiplierPlaquette m ω) (constField p)
  have hF (x : Site 3) (i : Axis) : MemLp (fun ω=>F ω x i) 2 (environmentLaw dfix) :=
    U.memLp_streamOp (memLp_multiplierPlaquette m) _ x i
  have hG (x : Site 3) (i : Axis) : MemLp (fun ω=>(F ω-constField (U.edgeMean (F ω))) x i) 2 (environmentLaw dfix) :=
    (hF x i).sub (U.memLp_edgeMean_of_memLp F hF i)
  exact U.secondResponse.comp_memLp' ((U.memLp_weightedEdgeRestrict _ hG).const_smul (-(Real.sqrt ν)⁻¹))

theorem aestronglyMeasurable_projectedResponse (U : Box 3) (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (m₀ m : StreamMultipliers dfix (2*Real.pi)) (s : Axis→ℝ) (X : Environment dfix→Axis⊕Axis→ℝ)
    (hX : ∀ i,AEMeasurable (fun ω=>X ω i) (environmentLaw dfix)) :
    AEStronglyMeasurable (fun ω=>U.projectedResponse hU hν (multiplierPlaquette m₀ ω)
      (multiplierPlaquette m ω) (datumEquiv 3 (Box.normalizationWeight s*X ω))) (environmentLaw dfix) := by
  let μ := environmentLaw dfix
  let u := fun (ω : Environment dfix)=>(U.minimisingPotential hU (fun _ _=>hν) (multiplierPlaquette m₀ ω)
    (datumEquiv 3 (Box.normalizationWeight s*X ω)) : Site 3→ℝ)
  have hu (x : Site 3) : AEMeasurable (fun ω=>u ω x) μ := by
    have he (ω : Environment dfix) : u ω x=∑ i,(3*X ω i)*(U.minimisingPotential hU (fun _ _=>hν)
        (multiplierPlaquette m₀ ω) (normalizedBasisP s i) : Site 3→ℝ) x := by
      dsimp [u]
      rw [←sum_normalizedBasisP s (X ω),map_sum]
      simp
    simp_rw [he]
    have hh (i : Axis⊕Axis) : AEMeasurable (fun ω=>3*X ω i*(U.minimisingPotential hU (fun _ _=>hν)
        (multiplierPlaquette m₀ ω) (normalizedBasisP s i) : Site 3→ℝ) x) μ :=
      (aemeasurable_const.mul (hX i)).mul
        (U.measurable_minimisingPotential_apply hU (fun _ _=>hν) (measurable_multiplierPlaquette m₀) _ x).aemeasurable
    convert (Finset.aemeasurable_sum Finset.univ fun i _=>hh i) using 1
    funext ω
    rw [Finset.sum_apply]
  have hg (x : Site 3) (i : Axis) : AEMeasurable (fun ω=>grad (u ω) x i) μ :=
    (hu (x+unit i)).sub (hu x)
  have hF (x : Site 3) (i : Axis) : AEMeasurable (fun ω=>U.streamOp (multiplierPlaquette m ω) (grad (u ω)) x i) μ := by
    let G := fun (f : Site 3×Axis×Axis) (ω : Environment dfix)=>U.plaquetteWeight f.1 f.2.1 f.2.2*
      multiplierPlaquette m ω f.1 f.2.1 f.2.2*
      ((if (x,i)=(f.1,f.2.1) then faceB (grad (u ω)) f.1 f.2.1 f.2.2/2 else 0)
      +(if (x,i)=(f.1+unit f.2.2,f.2.1) then faceB (grad (u ω)) f.1 f.2.1 f.2.2/2 else 0)
      -(if (x,i)=(f.1,f.2.2) then faceA (grad (u ω)) f.1 f.2.1 f.2.2/2 else 0)
      -(if (x,i)=(f.1+unit f.2.1,f.2.2) then faceA (grad (u ω)) f.1 f.2.1 f.2.2/2 else 0))
    have hG (f : Site 3×Axis×Axis) : AEMeasurable (G f) μ := by
      have ha : AEMeasurable (fun ω=>faceA (grad (u ω)) f.1 f.2.1 f.2.2/2) μ := by
        unfold faceA
        exact (((hg _ _).add (hg _ _)).div_const _).div_const _
      have hb : AEMeasurable (fun ω=>faceB (grad (u ω)) f.1 f.2.1 f.2.2/2) μ := by
        unfold faceB
        exact (((hg _ _).add (hg _ _)).div_const _).div_const _
      dsimp only [G]
      apply (aemeasurable_const.mul (measurable_multiplierPlaquette m _ _ _).aemeasurable).mul
      apply AEMeasurable.sub
      · apply AEMeasurable.sub
        · apply AEMeasurable.add <;> split_ifs <;> first | exact hb | exact aemeasurable_const
        · split_ifs <;> first | exact ha | exact aemeasurable_const
      · split_ifs <;> first | exact ha | exact aemeasurable_const
    unfold Box.streamOp
    apply AEMeasurable.div_const
    change AEMeasurable (fun ω=>∑ f∈U.plaquettes,G f ω) μ
    convert Finset.aemeasurable_sum U.plaquettes (fun f _=>hG f) using 1
    funext ω
    rw [Finset.sum_apply]
  simp_rw [U.projectedResponse_eq]
  exact U.secondResponse.continuous.comp_aestronglyMeasurable
    ((U.gradientProjection.continuous.comp_aestronglyMeasurable
      (U.aestronglyMeasurable_weightedEdgeRestrict _ hF)).const_smul ((Real.sqrt ν)⁻¹))

theorem memLp_projectedResponse_of_integrable (U : Box 3) (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (m₀ m : StreamMultipliers dfix (2*Real.pi)) (s : Axis→ℝ) (X : Environment dfix→Axis⊕Axis→ℝ)
    (hX : ∀ i,AEMeasurable (fun ω=>X ω i) (environmentLaw dfix))
    (hI : Integrable (fun ω=>ν⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict
      (U.streamOp (multiplierPlaquette m ω) (grad (U.minimisingPotential hU (fun _ _=>hν)
        (multiplierPlaquette m₀ ω) (datumEquiv 3 (Box.normalizationWeight s*X ω))))))‖^2) (environmentLaw dfix)) :
    MemLp (fun ω=>U.projectedResponse hU hν (multiplierPlaquette m₀ ω)
      (multiplierPlaquette m ω) (datumEquiv 3 (Box.normalizationWeight s*X ω))) 2 (environmentLaw dfix) := by
  apply (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_projectedResponse U hU hν m₀ m s X hX)).mpr
  simp_rw [U.norm_sq_projectedResponse]
  exact hI

end OrientedLines
