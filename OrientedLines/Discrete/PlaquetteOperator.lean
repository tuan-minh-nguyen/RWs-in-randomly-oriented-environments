module

public import OrientedLines.Discrete.FiniteCellResponse
public import OrientedLines.Analysis.Oscillation

/-! # Uniform bounds for the weighted plaquette stream operator

The two weighted plaquette averages factor the stream matrix through the
finite-dimensional plaquette space. The incidence counts give uniform bounds
on the stream operator and its adjoint, proving the deterministic part of (Lb)
from pointwise squared coefficient sums.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

abbrev PlaquetteSpace := EuclideanSpace ℝ ↥U.plaquettes

noncomputable def plaquetteScale (p : ↥U.plaquettes) : ℝ :=
  Real.sqrt (U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2 / U.volume)

noncomputable def lowerA (p : ↥U.plaquettes) : ↥U.edges :=
  ⟨(p.val.1,p.val.2.1), U.mem_edges_of_mem_plaquettes_lowerA p.property⟩
noncomputable def upperA (p : ↥U.plaquettes) : ↥U.edges :=
  ⟨(p.val.1 + unit p.val.2.2,p.val.2.1), U.mem_edges_of_mem_plaquettes_upperA p.property⟩
noncomputable def lowerB (p : ↥U.plaquettes) : ↥U.edges :=
  ⟨(p.val.1,p.val.2.2), U.mem_edges_of_mem_plaquettes_lowerB p.property⟩
noncomputable def upperB (p : ↥U.plaquettes) : ↥U.edges :=
  ⟨(p.val.1 + unit p.val.2.1,p.val.2.2), U.mem_edges_of_mem_plaquettes_upperB p.property⟩

theorem plaquetteWeight_comm (x : Site d) (i j : Fin d) :
    U.plaquetteWeight x i j = U.plaquetteWeight x j i := by
  unfold plaquetteWeight
  rw [show ({i,j} : Finset (Fin d)) = {j,i} by ext l; simp [or_comm]]

theorem plaquetteWeight_add_unit (x : Site d) (i j : Fin d) :
    U.plaquetteWeight (x+unit j) i j = U.plaquetteWeight x i j := by
  unfold plaquetteWeight
  refine Finset.prod_congr rfl fun l hl => ?_
  have hlj : l ≠ j := by exact fun h => (Finset.mem_compl.mp hl) (by simp [h])
  unfold faceWeight
  simp [Pi.add_apply,unit_of_ne hlj]

theorem plaquetteWeight_add_unit_fst (x : Site d) (i j : Fin d) :
    U.plaquetteWeight (x+unit i) i j = U.plaquetteWeight x i j := by
  rw [U.plaquetteWeight_comm (x+unit i), U.plaquetteWeight_add_unit, U.plaquetteWeight_comm x]

theorem plaquetteWeight_lowerA_le (p : ↥U.plaquettes) :
    U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2 ≤
      2*U.edgeWeight (U.lowerA p).val.1 (U.lowerA p).val.2 :=
  U.plaquetteWeight_le (ne_of_lt (U.mem_plaquettes.mp p.property).2.1)

theorem plaquetteWeight_upperA_le (p : ↥U.plaquettes) :
    U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2 ≤
      2*U.edgeWeight (U.upperA p).val.1 (U.upperA p).val.2 := by
  change U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2 ≤ 2*U.edgeWeight (p.val.1+unit p.val.2.2) p.val.2.1
  rw [← U.plaquetteWeight_add_unit]
  exact U.plaquetteWeight_le (ne_of_lt (U.mem_plaquettes.mp p.property).2.1)

theorem plaquetteWeight_lowerB_le (p : ↥U.plaquettes) :
    U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2 ≤
      2*U.edgeWeight (U.lowerB p).val.1 (U.lowerB p).val.2 := by
  rw [U.plaquetteWeight_comm]
  exact U.plaquetteWeight_le (ne_of_gt (U.mem_plaquettes.mp p.property).2.1)

theorem plaquetteWeight_upperB_le (p : ↥U.plaquettes) :
    U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2 ≤
      2*U.edgeWeight (U.upperB p).val.1 (U.upperB p).val.2 := by
  change U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2 ≤ 2*U.edgeWeight (p.val.1+unit p.val.2.1) p.val.2.2
  rw [← U.plaquetteWeight_add_unit_fst, U.plaquetteWeight_comm]
  exact U.plaquetteWeight_le (ne_of_gt (U.mem_plaquettes.mp p.property).2.1)

theorem lowerA_injective : Function.Injective (fun p : ↥U.plaquettes => (U.lowerA p,p.val.2.2)) := by
  intro p q h
  have h₁ : (p.val.1,p.val.2.1) = (q.val.1,q.val.2.1) := congrArg (fun z : ↥U.edges × Fin d => z.1.val) h
  have h₂ : p.val.2.2 = q.val.2.2 := congrArg (fun z : ↥U.edges × Fin d => z.2) h
  have hx : p.val.1 = q.val.1 := congrArg (fun z : Site d × Fin d => z.1) h₁
  have hi : p.val.2.1 = q.val.2.1 := congrArg (fun z : Site d × Fin d => z.2) h₁
  exact Subtype.ext (Prod.ext hx (Prod.ext hi h₂))

theorem upperA_injective : Function.Injective (fun p : ↥U.plaquettes => (U.upperA p,p.val.2.2)) := by
  intro p q h
  have h₁ : (p.val.1+unit p.val.2.2,p.val.2.1) = (q.val.1+unit q.val.2.2,q.val.2.1) :=
    congrArg (fun z : ↥U.edges × Fin d => z.1.val) h
  have h₂ : p.val.2.2 = q.val.2.2 := congrArg (fun z : ↥U.edges × Fin d => z.2) h
  have hx : p.val.1 + unit p.val.2.2 = q.val.1 + unit q.val.2.2 := congrArg (fun z : Site d × Fin d => z.1) h₁
  rw [h₂] at hx
  have hi : p.val.2.1 = q.val.2.1 := congrArg (fun z : Site d × Fin d => z.2) h₁
  exact Subtype.ext (Prod.ext (add_right_cancel hx) (Prod.ext hi h₂))

theorem lowerB_injective : Function.Injective (fun p : ↥U.plaquettes => (U.lowerB p,p.val.2.1)) := by
  intro p q h
  have h₁ : (p.val.1,p.val.2.2) = (q.val.1,q.val.2.2) := congrArg (fun z : ↥U.edges × Fin d => z.1.val) h
  have h₂ : p.val.2.1 = q.val.2.1 := congrArg (fun z : ↥U.edges × Fin d => z.2) h
  have hx : p.val.1 = q.val.1 := congrArg (fun z : Site d × Fin d => z.1) h₁
  have hj : p.val.2.2 = q.val.2.2 := congrArg (fun z : Site d × Fin d => z.2) h₁
  exact Subtype.ext (Prod.ext hx (Prod.ext h₂ hj))

theorem upperB_injective : Function.Injective (fun p : ↥U.plaquettes => (U.upperB p,p.val.2.1)) := by
  intro p q h
  have h₁ : (p.val.1+unit p.val.2.1,p.val.2.2) = (q.val.1+unit q.val.2.1,q.val.2.2) :=
    congrArg (fun z : ↥U.edges × Fin d => z.1.val) h
  have h₂ : p.val.2.1 = q.val.2.1 := congrArg (fun z : ↥U.edges × Fin d => z.2) h
  have hx : p.val.1 + unit p.val.2.1 = q.val.1 + unit q.val.2.1 := congrArg (fun z : Site d × Fin d => z.1) h₁
  rw [h₂] at hx
  have hj : p.val.2.2 = q.val.2.2 := congrArg (fun z : Site d × Fin d => z.2) h₁
  exact Subtype.ext (Prod.ext (add_right_cancel hx) (Prod.ext h₂ hj))

/-- Each oriented vertex of a plaquette comes from an edge and its other axis. -/
theorem sum_sq_incident_le (f : ↥U.plaquettes → ↥U.edges × Fin d)
    (hf : Function.Injective f) (z : U.EdgeSpace) :
    ∑ p, (z.ofLp (f p).1)^2 ≤ (d:ℝ)*‖z‖^2 := by
  classical
  calc
    _ = ∑ e ∈ Finset.univ.image f, (z.ofLp e.1)^2 := by
      rw [Finset.sum_image (fun i _ j _ h => hf h)]
    _ ≤ ∑ e : ↥U.edges × Fin d, (z.ofLp e.1)^2 :=
      sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := by rw [Fintype.sum_prod_type, EuclideanSpace.real_norm_sq_eq]; simp [Finset.mul_sum]

theorem sq_scaled_incident_le (hU : 0 < U.volume) (p : ↥U.plaquettes) (e : ↥U.edges)
    (h : U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2 ≤ 2 * U.edgeWeight e.val.1 e.val.2)
    (z : U.EdgeSpace) :
    (U.plaquetteScale p * (z.ofLp e / U.edgeScale e))^2 ≤ 2*(z.ofLp e)^2 := by
  have hp : 0 ≤ U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2 / U.volume := by
    unfold plaquetteWeight
    exact div_nonneg (Finset.prod_nonneg fun _ _ => (U.faceWeight_pos _ _).le) (Nat.cast_nonneg _)
  have he : 0 < U.edgeScale e := U.edgeScale_pos hU e
  have hscale : (U.plaquetteScale p)^2 ≤ 2*(U.edgeScale e)^2 := by
    rw [plaquetteScale, edgeScale, Real.sq_sqrt hp, Real.sq_sqrt (div_nonneg (U.edgeWeight_pos _ _).le (Nat.cast_nonneg _)), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
  rw [mul_pow, div_pow]
  apply (mul_le_mul_of_nonneg_right hscale (div_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq
  field_simp [ne_of_gt he]

noncomputable def faceAOp : U.EdgeSpace →L[ℝ] U.PlaquetteSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun p => U.plaquetteScale p *
        (U.weightedEdgeExtend z (U.lowerA p).val.1 (U.lowerA p).val.2 +
         U.weightedEdgeExtend z (U.upperA p).val.1 (U.upperA p).val.2)/2)
      map_add' := by intro x y; ext p; simp only [map_add, Pi.add_apply, PiLp.add_apply]; ring
      map_smul' := by intro c x; ext p; simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,PiLp.smul_apply]; ring }

noncomputable def faceBOp : U.EdgeSpace →L[ℝ] U.PlaquetteSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun p => U.plaquetteScale p *
        (U.weightedEdgeExtend z (U.lowerB p).val.1 (U.lowerB p).val.2 +
         U.weightedEdgeExtend z (U.upperB p).val.1 (U.upperB p).val.2)/2)
      map_add' := by intro x y; ext p; simp only [map_add, Pi.add_apply, PiLp.add_apply]; ring
      map_smul' := by intro c x; ext p; simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,PiLp.smul_apply]; ring }

theorem faceAOp_apply (z : U.EdgeSpace) (p : ↥U.plaquettes) :
    (U.faceAOp z).ofLp p =
      U.plaquetteScale p * ((z.ofLp (U.lowerA p) / U.edgeScale (U.lowerA p)) +
        (z.ofLp (U.upperA p) / U.edgeScale (U.upperA p)))/2 := by
  change U.plaquetteScale p * (_+_)/2 = _
  rw [U.weightedEdgeExtend_apply_mem, U.weightedEdgeExtend_apply_mem]

theorem faceBOp_apply (z : U.EdgeSpace) (p : ↥U.plaquettes) :
    (U.faceBOp z).ofLp p =
      U.plaquetteScale p * ((z.ofLp (U.lowerB p) / U.edgeScale (U.lowerB p)) +
        (z.ofLp (U.upperB p) / U.edgeScale (U.upperB p)))/2 := by
  change U.plaquetteScale p * (_+_)/2 = _
  rw [U.weightedEdgeExtend_apply_mem, U.weightedEdgeExtend_apply_mem]

theorem norm_sq_faceAOp_le (hU : 0 < U.volume) (z : U.EdgeSpace) :
    ‖U.faceAOp z‖^2 ≤ 2*d*‖z‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ p, ((z.ofLp (U.lowerA p))^2 + (z.ofLp (U.upperA p))^2) := by
      refine sum_le_sum fun p _ => ?_
      rw [U.faceAOp_apply]
      have h₁ := U.sq_scaled_incident_le hU p (U.lowerA p) (U.plaquetteWeight_lowerA_le p) z
      have h₂ := U.sq_scaled_incident_le hU p (U.upperA p) (U.plaquetteWeight_upperA_le p) z
      nlinarith only [h₁,h₂,sq_nonneg (U.plaquetteScale p * (z.ofLp (U.lowerA p) / U.edgeScale (U.lowerA p)) -
        U.plaquetteScale p * (z.ofLp (U.upperA p) / U.edgeScale (U.upperA p)))]
    _ ≤ _ := by
      rw [sum_add_distrib]
      have h₁ := U.sum_sq_incident_le _ U.lowerA_injective z
      have h₂ := U.sum_sq_incident_le _ U.upperA_injective z
      change (∑ p : ↥U.plaquettes, (z.ofLp (U.lowerA p))^2) ≤ _ at h₁
      change (∑ p : ↥U.plaquettes, (z.ofLp (U.upperA p))^2) ≤ _ at h₂
      linarith

theorem norm_sq_faceBOp_le (hU : 0 < U.volume) (z : U.EdgeSpace) :
    ‖U.faceBOp z‖^2 ≤ 2*d*‖z‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ p, ((z.ofLp (U.lowerB p))^2 + (z.ofLp (U.upperB p))^2) := by
      refine sum_le_sum fun p _ => ?_
      rw [U.faceBOp_apply]
      have h₁ := U.sq_scaled_incident_le hU p (U.lowerB p) (U.plaquetteWeight_lowerB_le p) z
      have h₂ := U.sq_scaled_incident_le hU p (U.upperB p) (U.plaquetteWeight_upperB_le p) z
      nlinarith only [h₁,h₂,sq_nonneg (U.plaquetteScale p * (z.ofLp (U.lowerB p) / U.edgeScale (U.lowerB p)) -
        U.plaquetteScale p * (z.ofLp (U.upperB p) / U.edgeScale (U.upperB p)))]
    _ ≤ _ := by
      rw [sum_add_distrib]
      have h₁ := U.sum_sq_incident_le _ U.lowerB_injective z
      have h₂ := U.sum_sq_incident_le _ U.upperB_injective z
      change (∑ p : ↥U.plaquettes, (z.ofLp (U.lowerB p))^2) ≤ _ at h₁
      change (∑ p : ↥U.plaquettes, (z.ofLp (U.upperB p))^2) ≤ _ at h₂
      linarith


theorem faceAOp_eq (z : U.EdgeSpace) (p : ↥U.plaquettes) :
    (U.faceAOp z).ofLp p = U.plaquetteScale p *
      faceA (U.weightedEdgeExtend z) p.val.1 p.val.2.1 p.val.2.2 := by
  change U.plaquetteScale p * (_+_)/2 = _
  unfold faceA
  rw [mul_div_assoc]
  rfl

theorem faceBOp_eq (z : U.EdgeSpace) (p : ↥U.plaquettes) :
    (U.faceBOp z).ofLp p = U.plaquetteScale p *
      faceB (U.weightedEdgeExtend z) p.val.1 p.val.2.1 p.val.2.2 := by
  change U.plaquetteScale p * (_+_)/2 = _
  unfold faceB
  rw [mul_div_assoc]
  rfl

/-- Multiplication by the stream on the finite plaquette space. -/
noncomputable def plaquetteMul (κ : Site d → Fin d → Fin d → ℝ) :
    U.PlaquetteSpace →L[ℝ] U.PlaquetteSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun p => κ p.val.1 p.val.2.1 p.val.2.2 * z.ofLp p
      map_add' := by intro x y; ext p; simp only [PiLp.add_apply]; ring
      map_smul' := by intro c x; ext p; simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }

@[simp] theorem plaquetteMul_apply (κ : Site d → Fin d → Fin d → ℝ)
    (z : U.PlaquetteSpace) (p : ↥U.plaquettes) :
    (U.plaquetteMul κ z).ofLp p = κ p.val.1 p.val.2.1 p.val.2.2 * z.ofLp p := rfl

theorem plaquetteMul_adjoint (κ : Site d → Fin d → Fin d → ℝ) :
    ContinuousLinearMap.adjoint (U.plaquetteMul κ) = U.plaquetteMul κ := by
  ext z : 1
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, U.plaquetteMul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  change z.ofLp p * (κ p.val.1 p.val.2.1 p.val.2.2 * w.ofLp p) =
    (κ p.val.1 p.val.2.1 p.val.2.2 * z.ofLp p) * w.ofLp p
  ring

noncomputable def finiteStreamCLM (κ : Site d → Fin d → Fin d → ℝ) :
    U.EdgeSpace →L[ℝ] U.EdgeSpace := LinearMap.toContinuousLinearMap (U.finiteStream κ)

theorem finiteStreamCLM_apply (κ : Site d → Fin d → Fin d → ℝ) (z : U.EdgeSpace) :
    U.finiteStreamCLM κ z = U.finiteStream κ z := rfl

/-- The stream operator is the difference of the two weighted plaquette
average/multiplication/transpose compositions. -/
theorem finiteStreamCLM_eq (hU : 0 < U.volume) (κ : Site d → Fin d → Fin d → ℝ) :
    U.finiteStreamCLM κ =
      (ContinuousLinearMap.adjoint U.faceAOp).comp ((U.plaquetteMul κ).comp U.faceBOp) -
      (ContinuousLinearMap.adjoint U.faceBOp).comp ((U.plaquetteMul κ).comp U.faceAOp) := by
  ext z : 1
  apply ext_inner_left ℝ
  intro w
  have he : ⟪w,U.finiteStreamCLM κ z⟫ =
      U.streamForm κ (U.weightedEdgeExtend w) (U.weightedEdgeExtend z) := by
    change ⟪w,U.weightedEdgeRestrict (U.streamOp κ (U.weightedEdgeExtend z))⟫ = _
    nth_rw 1 [← U.weightedEdgeRestrict_weightedEdgeExtend hU w]
    rw [U.inner_weightedEdgeRestrict, U.edgeInner_streamOp]
  rw [he, sub_apply, inner_sub_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, U.plaquetteMul_apply, U.faceAOp_eq, U.faceBOp_eq, streamForm]
  rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_subtype U.plaquettes (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  have hs : (U.plaquetteScale p)^2 =
      U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2 / U.volume := by
    unfold plaquetteScale
    apply Real.sq_sqrt
    unfold plaquetteWeight
    exact div_nonneg (Finset.prod_nonneg fun _ _ => (U.faceWeight_pos _ _).le) (Nat.cast_nonneg _)
  calc
    _ = (U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2 / U.volume) *
        κ p.val.1 p.val.2.1 p.val.2.2 *
        (faceA (U.weightedEdgeExtend w) p.val.1 p.val.2.1 p.val.2.2 *
          faceB (U.weightedEdgeExtend z) p.val.1 p.val.2.1 p.val.2.2 -
          faceB (U.weightedEdgeExtend w) p.val.1 p.val.2.1 p.val.2.2 *
          faceA (U.weightedEdgeExtend z) p.val.1 p.val.2.1 p.val.2.2) := by ring
    _ = _ := by rw [← hs]; ring

theorem finiteStreamCLM_adjoint (hU : 0 < U.volume) (κ : Site d → Fin d → Fin d → ℝ) :
    ContinuousLinearMap.adjoint (U.finiteStreamCLM κ) = - U.finiteStreamCLM κ := by
  rw [U.finiteStreamCLM_eq hU]
  simp [ContinuousLinearMap.adjoint_comp, U.plaquetteMul_adjoint, ContinuousLinearMap.comp_assoc]



theorem sum_norm_sq_plaquetteMul_le {B : Type*} (s : Finset B)
    (κ : B → Site d → Fin d → Fin d → ℝ) (M : ℝ)
    (h : ∀ p : ↥U.plaquettes, ∑ b∈s, (κ b p.val.1 p.val.2.1 p.val.2.2)^2 ≤ M)
    (z : U.PlaquetteSpace) :
    ∑ b∈s, ‖U.plaquetteMul (κ b) z‖^2 ≤ M*‖z‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, plaquetteMul_apply, mul_pow]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h p) (sq_nonneg _)

private theorem adjoint_norm_sq_apply_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) {D : ℝ} (hD : 0 ≤ D) (hA : ∀ x, ‖A x‖^2 ≤ D*‖x‖^2)
    (y : F) : ‖ContinuousLinearMap.adjoint A y‖^2 ≤ D*‖y‖^2 := by
  have hn : ‖A‖ ≤ Real.sqrt D := by
    apply A.opNorm_le_bound (Real.sqrt_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hD]
    exact hA x
  have hh := (ContinuousLinearMap.adjoint A).le_opNorm y
  rw [ContinuousLinearMap.adjoint.norm_map] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hp := pow_le_pow_left₀ (norm_nonneg _) hh' 2
  rwa [mul_pow, Real.sq_sqrt hD] at hp

theorem sum_norm_sq_finiteStream_le {B : Type*} (hU : 0 < U.volume) (s : Finset B)
    (κ : B → Site d → Fin d → Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : ↥U.plaquettes, ∑ b∈s, (κ b p.val.1 p.val.2.1 p.val.2.2)^2 ≤ M)
    (z : U.EdgeSpace) :
    ∑ b∈s, ‖U.finiteStreamCLM (κ b) z‖^2 ≤ 16*(d:ℝ)^2*M*‖z‖^2 := by
  have hD : 0 ≤ (2:ℝ)*d := by positivity
  have ha (y : U.PlaquetteSpace) := adjoint_norm_sq_apply_le U.faceAOp hD (U.norm_sq_faceAOp_le hU) y
  have hb (y : U.PlaquetteSpace) := adjoint_norm_sq_apply_le U.faceBOp hD (U.norm_sq_faceBOp_le hU) y
  have hpt (b : B) : ‖U.finiteStreamCLM (κ b) z‖^2 ≤
      4*d*(‖U.plaquetteMul (κ b) (U.faceBOp z)‖^2 + ‖U.plaquetteMul (κ b) (U.faceAOp z)‖^2) := by
    rw [U.finiteStreamCLM_eq hU, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hh := Analysis.norm_sub_sq_le
      (ContinuousLinearMap.adjoint U.faceAOp (U.plaquetteMul (κ b) (U.faceBOp z)))
      (ContinuousLinearMap.adjoint U.faceBOp (U.plaquetteMul (κ b) (U.faceAOp z)))
    linarith only [hh, ha (U.plaquetteMul (κ b) (U.faceBOp z)),
      hb (U.plaquetteMul (κ b) (U.faceAOp z))]
  calc
    _ ≤ ∑ b∈s, 4*d*(‖U.plaquetteMul (κ b) (U.faceBOp z)‖^2 + ‖U.plaquetteMul (κ b) (U.faceAOp z)‖^2) :=
      Finset.sum_le_sum fun b _ => hpt b
    _ = 4*d*((∑ b∈s, ‖U.plaquetteMul (κ b) (U.faceBOp z)‖^2) +
      (∑ b∈s, ‖U.plaquetteMul (κ b) (U.faceAOp z)‖^2)) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 4*d*(M*‖U.faceBOp z‖^2 + M*‖U.faceAOp z‖^2) := by
      gcongr
      · exact U.sum_norm_sq_plaquetteMul_le s κ M h _
      · exact U.sum_norm_sq_plaquetteMul_le s κ M h _
    _ ≤ 4*d*(M*(2*d*‖z‖^2) + M*(2*d*‖z‖^2)) := by
      gcongr
      · exact U.norm_sq_faceBOp_le hU z
      · exact U.norm_sq_faceAOp_le hU z
    _ = _ := by ring

theorem responseCoefficient_adjoint_apply (hU : 0 < U.volume) (ν : ℝ)
    (κ : Site d → Fin d → Fin d → ℝ) (z : U.ResponseSpace) :
    ContinuousLinearMap.adjoint (U.responseCoefficient ν κ) z =
      WithLp.toLp 2 (ν⁻¹ • U.finiteStream κ z.ofLp.2, 0) := by
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, U.responseCoefficient_apply,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪(0 : U.EdgeSpace),z.ofLp.1⟫ + ⟪-ν⁻¹ • U.finiteStream κ w.ofLp.1,z.ofLp.2⟫ =
    ⟪w.ofLp.1,ν⁻¹ • U.finiteStream κ z.ofLp.2⟫ + ⟪w.ofLp.2,(0:U.EdgeSpace)⟫
  rw [inner_zero_left, inner_zero_right, zero_add, add_zero, real_inner_smul_left, real_inner_smul_right,
    ← U.finiteStreamCLM_apply, ← U.finiteStreamCLM_apply, ← ContinuousLinearMap.adjoint_inner_right,
    U.finiteStreamCLM_adjoint hU, neg_apply, inner_neg_right]
  ring

theorem sum_norm_sq_responseCoefficient_le {B : Type*} (hU : 0 < U.volume) {ν : ℝ}
    (hν : 1≤ν) (s : Finset B) (κ : B → Site d → Fin d → Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : ↥U.plaquettes, ∑ b∈s, (κ b p.val.1 p.val.2.1 p.val.2.2)^2 ≤ M)
    (z : U.ResponseSpace) :
    ∑ b∈s, (‖U.responseCoefficient ν (κ b) z‖^2 +
      ‖ContinuousLinearMap.adjoint (U.responseCoefficient ν (κ b)) z‖^2) ≤
      16*(d:ℝ)^2*M*‖z‖^2 := by
  have hν' : 0<ν := by linarith
  have hinv : ν⁻¹ ≤ 1 := (inv_le_one₀ hν').2 hν
  have hini : (ν⁻¹)^2 ≤ 1 := by nlinarith [inv_nonneg.mpr hν'.le]
  have hpt (b : B) : ‖U.responseCoefficient ν (κ b) z‖^2 +
      ‖ContinuousLinearMap.adjoint (U.responseCoefficient ν (κ b)) z‖^2 ≤
      ‖U.finiteStreamCLM (κ b) z.ofLp.1‖^2 + ‖U.finiteStreamCLM (κ b) z.ofLp.2‖^2 := by
    rw [U.responseCoefficient_apply, U.responseCoefficient_adjoint_apply hU,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0:U.EdgeSpace)‖^2 + ‖-ν⁻¹ • U.finiteStream (κ b) z.ofLp.1‖^2 +
      (‖ν⁻¹ • U.finiteStream (κ b) z.ofLp.2‖^2 + ‖(0:U.EdgeSpace)‖^2) ≤ _
    simp only [norm_zero,norm_smul,Real.norm_eq_abs,
      abs_neg,abs_of_nonneg (inv_nonneg.mpr hν'.le),mul_pow, U.finiteStreamCLM_apply]
    nlinarith only [mul_le_mul_of_nonneg_right hini (sq_nonneg ‖U.finiteStream (κ b) z.ofLp.1‖),
      mul_le_mul_of_nonneg_right hini (sq_nonneg ‖U.finiteStream (κ b) z.ofLp.2‖)]
  calc
    _ ≤ ∑ b∈s, (‖U.finiteStreamCLM (κ b) z.ofLp.1‖^2 + ‖U.finiteStreamCLM (κ b) z.ofLp.2‖^2) :=
      Finset.sum_le_sum fun b _ => hpt b
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, WithLp.prod_norm_sq_eq_of_L2, mul_add]
      exact add_le_add (U.sum_norm_sq_finiteStream_le hU s κ hM h _) (U.sum_norm_sq_finiteStream_le hU s κ hM h _)

theorem responseCoefficient_opNorm_le (hU : 0 < U.volume) {ν : ℝ} (hν : 1 ≤ ν)
    (κ : Site d → Fin d → Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : ↥U.plaquettes, (κ p.val.1 p.val.2.1 p.val.2.2)^2 ≤ M) :
    ‖U.responseCoefficient ν κ‖ ≤ Real.sqrt (16*(d:ℝ)^2*M) := by
  apply (U.responseCoefficient ν κ).opNorm_le_bound (Real.sqrt_nonneg _)
  intro z
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hh := U.sum_norm_sq_responseCoefficient_le hU hν ({()} : Finset Unit)
    (fun _ => κ) hM (by simpa using h) z
  simp only [Finset.sum_singleton] at hh
  linarith only [hh, sq_nonneg ‖ContinuousLinearMap.adjoint (U.responseCoefficient ν κ) z‖]

end OrientedLines.Discrete.Box

open Filter Set
open scoped Topology

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

noncomputable def plaquetteRestrict : (Site d → Fin d → Fin d → ℝ) →ₗ[ℝ] U.PlaquetteSpace where
  toFun κ := WithLp.toLp 2 fun p => κ p.val.1 p.val.2.1 p.val.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def plaquetteExtend : U.PlaquetteSpace →ₗ[ℝ] (Site d → Fin d → Fin d → ℝ) where
  toFun a := fun x k l => if h : (x,k,l) ∈ U.plaquettes then a.ofLp ⟨(x,k,l),h⟩ else 0
  map_add' a b := by
    funext x k l
    by_cases h : (x,k,l) ∈ U.plaquettes <;> simp [h]
  map_smul' c a := by
    funext x k l
    by_cases h : (x,k,l) ∈ U.plaquettes <;> simp [h]

theorem plaquetteExtend_restrict (κ : Site d → Fin d → Fin d → ℝ) (p : ↥U.plaquettes) :
    U.plaquetteExtend (U.plaquetteRestrict κ) p.val.1 p.val.2.1 p.val.2.2 =
      κ p.val.1 p.val.2.1 p.val.2.2 := by
  change (if h : (p.val.1,p.val.2.1,p.val.2.2) ∈ U.plaquettes then _ else _) = _
  rw [dif_pos (by simp)]
  rfl

theorem responseCoefficient_congr_plaquettes (hU : 0 < U.volume) (ν : ℝ)
    (κ κ' : Site d → Fin d → Fin d → ℝ)
    (h : ∀ p : ↥U.plaquettes, κ p.val.1 p.val.2.1 p.val.2.2 = κ' p.val.1 p.val.2.1 p.val.2.2) :
    U.responseCoefficient ν κ = U.responseCoefficient ν κ' := by
  have hm : U.plaquetteMul κ = U.plaquetteMul κ' := by
    ext z p
    change (U.plaquetteMul κ z).ofLp p = (U.plaquetteMul κ' z).ofLp p
    rw [U.plaquetteMul_apply,U.plaquetteMul_apply,h]
  have hs : U.finiteStreamCLM κ = U.finiteStreamCLM κ' := by
    rw [U.finiteStreamCLM_eq hU,U.finiteStreamCLM_eq hU,hm]
  ext z : 1
  rw [U.responseCoefficient_apply,U.responseCoefficient_apply,← U.finiteStreamCLM_apply,← U.finiteStreamCLM_apply,hs]

/-- The stream coefficient operator as a continuous linear function of
the finitely many plaquette entries. -/
noncomputable def responseCoefficientCLM (ν : ℝ) :
    U.PlaquetteSpace →L[ℝ] (U.ResponseSpace →L[ℝ] U.ResponseSpace) :=
  LinearMap.toContinuousLinearMap ((U.responseCoefficientLinear ν).comp U.plaquetteExtend)

theorem responseCoefficientCLM_apply (hU : 0 < U.volume) (ν : ℝ)
    (κ : Site d → Fin d → Fin d → ℝ) :
    U.responseCoefficientCLM ν (U.plaquetteRestrict κ) = U.responseCoefficient ν κ := by
  change U.responseCoefficient ν (U.plaquetteExtend (U.plaquetteRestrict κ)) = _
  exact U.responseCoefficient_congr_plaquettes hU ν _ _ (U.plaquetteExtend_restrict κ)

theorem hasSum_responseCoefficient_of_covariance {B : Type*} (hU : 0 < U.volume) (ν : ℝ)
    (a : B → ℝ) (κ : B → Site d → Fin d → Fin d → ℝ)
    (h : ∀ p : ↥U.plaquettes, HasSum (fun b => a b * κ b p.val.1 p.val.2.1 p.val.2.2) 0) :
    HasSum (fun b => a b • U.responseCoefficient ν (κ b)) 0 := by
  let v : B → U.PlaquetteSpace := fun b => a b • U.plaquetteRestrict (κ b)
  have hv : HasSum v 0 := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ↥U.plaquettes => ℝ)
    have hs : HasSum (fun b => e (v b)) 0 := by
      apply tendsto_pi_nhds.mpr
      intro p
      simp only [Finset.sum_apply]
      exact h p
    have hh := e.symm.toContinuousLinearMap.hasSum hs
    simpa [e] using hh
  have hh := (U.responseCoefficientCLM ν).hasSum hv
  rw [map_zero] at hh
  exact hh.congr_fun fun b => by dsimp [v]; rw [map_smul,U.responseCoefficientCLM_apply hU]

end OrientedLines.Discrete.Box
