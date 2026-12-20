module

public import OrientedLines.Discrete.TrialBound
public import OrientedLines.Analysis.AffineStreamEnergy
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Weighted Hilbert representation of the cell response

The weighted edge coordinates and the rescaling by the constant symmetric
coefficient identify the actual finite-cell variational problem with the
affine Hilbert-space minimum used in the joint moment comparison.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

/-- Weighted Euclidean coordinates for the edges of a finite cell. -/
abbrev EdgeSpace := EuclideanSpace ℝ ↥U.edges

/-- The two rescaled fields, in the Hilbert direct sum of the edge spaces. -/
abbrev ResponseSpace := WithLp 2 (U.EdgeSpace × U.EdgeSpace)

noncomputable def edgeScale (e : ↥U.edges) : ℝ :=
  Real.sqrt (U.edgeWeight e.val.1 e.val.2 / U.volume)

theorem edgeScale_pos (hU : 0 < U.volume) (e : ↥U.edges) : 0 < U.edgeScale e :=
  Real.sqrt_pos.2 (div_pos (U.edgeWeight_pos _ _) (by exact_mod_cast hU))

noncomputable def weightedEdgeRestrict : (Site d → Fin d → ℝ) →ₗ[ℝ] U.EdgeSpace where
  toFun F := WithLp.toLp 2 fun e => U.edgeScale e * F e.val.1 e.val.2
  map_add' F G := by
    ext e
    change U.edgeScale e * (F e.val.1 e.val.2 + G e.val.1 e.val.2) =
      U.edgeScale e * F e.val.1 e.val.2 + U.edgeScale e * G e.val.1 e.val.2
    ring
  map_smul' c F := by
    ext e
    change U.edgeScale e * (c * F e.val.1 e.val.2) =
      c * (U.edgeScale e * F e.val.1 e.val.2)
    ring

@[simp] theorem weightedEdgeRestrict_apply (F : Site d → Fin d → ℝ) (e : ↥U.edges) :
    (U.weightedEdgeRestrict F).ofLp e = U.edgeScale e * F e.val.1 e.val.2 := rfl

noncomputable def weightedEdgeExtend : U.EdgeSpace →ₗ[ℝ] (Site d → Fin d → ℝ) where
  toFun f x i := if h : (x,i) ∈ U.edges then f.ofLp ⟨(x,i),h⟩ / U.edgeScale ⟨(x,i),h⟩ else 0
  map_add' f g := by
    funext x i
    by_cases h : (x,i) ∈ U.edges
    · simp [h, add_div]
    · simp [h]
  map_smul' c f := by
    funext x i
    by_cases h : (x,i) ∈ U.edges
    · simp [h, mul_div_assoc]
    · simp [h]

@[simp] theorem weightedEdgeExtend_apply_mem (f : U.EdgeSpace) (e : ↥U.edges) :
    U.weightedEdgeExtend f e.val.1 e.val.2 = f.ofLp e / U.edgeScale e := by
  rcases e with ⟨⟨x,i⟩,he⟩
  simp [weightedEdgeExtend,he]

theorem weightedEdgeExtend_weightedEdgeRestrict (hU : 0 < U.volume) (F : Site d → Fin d → ℝ)
    (e : Site d × Fin d) (he : e ∈ U.edges) :
    U.weightedEdgeExtend (U.weightedEdgeRestrict F) e.1 e.2 = F e.1 e.2 := by
  rw [U.weightedEdgeExtend_apply_mem _ ⟨e,he⟩, U.weightedEdgeRestrict_apply]
  field_simp [ne_of_gt (U.edgeScale_pos hU ⟨e,he⟩)]

theorem weightedEdgeRestrict_weightedEdgeExtend (hU : 0 < U.volume) (f : U.EdgeSpace) :
    U.weightedEdgeRestrict (U.weightedEdgeExtend f) = f := by
  ext e
  rw [U.weightedEdgeRestrict_apply, U.weightedEdgeExtend_apply_mem]
  field_simp [ne_of_gt (U.edgeScale_pos hU e)]

theorem inner_weightedEdgeRestrict (F G : Site d → Fin d → ℝ) :
    ⟪U.weightedEdgeRestrict F, U.weightedEdgeRestrict G⟫ = U.edgeInner F G := by
  rw [PiLp.inner_apply, edgeInner, Finset.sum_div, Finset.sum_subtype U.edges (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [weightedEdgeRestrict_apply]
  change (U.edgeScale e * G e.val.1 e.val.2) * (U.edgeScale e * F e.val.1 e.val.2) = _
  have h : 0 ≤ U.edgeWeight e.val.1 e.val.2 / U.volume :=
    div_nonneg (U.edgeWeight_pos _ _).le (Nat.cast_nonneg _)
  have hs : (U.edgeScale e)^2 = U.edgeWeight e.val.1 e.val.2 / U.volume :=
    Real.sq_sqrt h
  calc
    _ = (U.edgeScale e)^2 * F e.val.1 e.val.2 * G e.val.1 e.val.2 := by ring
    _ = _ := by rw [hs]; ring

theorem norm_sq_weightedEdgeRestrict (F : Site d → Fin d → ℝ) :
    ‖U.weightedEdgeRestrict F‖^2 = U.edgeInner F F := by
  rw [← real_inner_self_eq_norm_sq, U.inner_weightedEdgeRestrict]

noncomputable def responseRestrict (ν : ℝ) : EdgePair d →ₗ[ℝ] U.ResponseSpace :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    (LinearMap.prodMap (Real.sqrt ν • U.weightedEdgeRestrict) ((Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict))

theorem responseRestrict_apply (ν : ℝ) (z : EdgePair d) :
    U.responseRestrict ν z =
      WithLp.toLp 2 (Real.sqrt ν • U.weightedEdgeRestrict z.1, (Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict z.2) := rfl

/-- The stream in weighted Euclidean coordinates. -/
noncomputable def finiteStream (κ : Site d → Fin d → Fin d → ℝ) :
    U.EdgeSpace →ₗ[ℝ] U.EdgeSpace :=
  U.weightedEdgeRestrict.comp ((U.streamHom κ).comp U.weightedEdgeExtend)

theorem finiteStream_weightedEdgeRestrict (hU : 0 < U.volume) (κ : Site d → Fin d → Fin d → ℝ)
    (F : Site d → Fin d → ℝ) :
    U.finiteStream κ (U.weightedEdgeRestrict F) = U.weightedEdgeRestrict (U.streamOp κ F) := by
  change U.weightedEdgeRestrict (U.streamOp κ (U.weightedEdgeExtend (U.weightedEdgeRestrict F))) = _
  rw [U.streamOp_congr κ (fun e he => U.weightedEdgeExtend_weightedEdgeRestrict hU F e he)]

/-- The lower triangular coefficient operator of the rescaled energy. -/
noncomputable def responseCoefficient (ν : ℝ) (κ : Site d → Fin d → Fin d → ℝ) :
    U.ResponseSpace →L[ℝ] U.ResponseSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (0, -ν⁻¹ • U.finiteStream κ z.ofLp.1)
      map_add' := by intro x y; apply WithLp.ofLp_injective 2; simp [smul_add]
      map_smul' := by intro c x; apply WithLp.ofLp_injective 2; simp [smul_comm ν⁻¹ c] }

theorem responseCoefficient_apply (ν : ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (z : U.ResponseSpace) :
    U.responseCoefficient ν κ z = WithLp.toLp 2
      (0, -ν⁻¹ • U.finiteStream κ z.ofLp.1) := rfl

theorem responseCoefficient_mul_zero (ν : ℝ) (κ κ' : Site d → Fin d → Fin d → ℝ)
    (z : U.ResponseSpace) :
    U.responseCoefficient ν κ (U.responseCoefficient ν κ' z) = 0 := by
  simp [U.responseCoefficient_apply]

/-- The deterministic affine space is precisely the image of the cell's variations. -/
noncomputable def responseVariations (ν : ℝ) : Submodule ℝ U.ResponseSpace :=
  LinearMap.range ((U.responseRestrict ν).comp U.varIncl)

noncomputable def responseBase (ν : ℝ) (P : Datum d) : U.ResponseSpace :=
  U.responseRestrict ν (constField P.1, constField P.2)

theorem response_admissible (ν : ℝ) (P : Datum d) {z : EdgePair d}
    (hz : U.IsAdmissible P.1 P.2 z) :
    ∃ v : U.responseVariations ν, U.responseRestrict ν z = U.responseBase ν P + v := by
  obtain ⟨w,rfl⟩ := U.isAdmissible_iff.1 hz
  refine ⟨⟨_,⟨w,rfl⟩⟩,?_⟩
  rw [map_add]
  rfl


/-- The transformed field has components exactly as in the manuscript's energy. -/
theorem responseTransform_apply (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (κ : Site d → Fin d → Fin d → ℝ) (z : EdgePair d) :
    (1 + U.responseCoefficient ν κ) (U.responseRestrict ν z) =
      WithLp.toLp 2 (Real.sqrt ν • U.weightedEdgeRestrict z.1,
        (Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict (z.2 - U.streamOp κ z.1)) := by
  have hs : Real.sqrt ν ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hν)
  have hsc : -ν⁻¹ * Real.sqrt ν = -(Real.sqrt ν)⁻¹ := by
    field_simp [hs, ne_of_gt hν]
    nlinarith [Real.sq_sqrt hν.le]
  rw [add_apply, one_apply_eq_self,
    U.responseCoefficient_apply, U.responseRestrict_apply]
  apply WithLp.ofLp_injective 2
  change (_, _) + (_, _) = (_, _)
  refine Prod.ext (by simp) ?_
  change (Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict z.2 +
      -ν⁻¹ • U.finiteStream κ (Real.sqrt ν • U.weightedEdgeRestrict z.1) =
      (Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict (z.2 - U.streamOp κ z.1)
  rw [map_smul, U.finiteStream_weightedEdgeRestrict hU, smul_smul, hsc, map_sub, smul_sub, neg_smul, sub_eq_add_neg]

theorem inner_responseTransform (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (κ : Site d → Fin d → Fin d → ℝ) (z z' : EdgePair d) :
    ⟪(1 + U.responseCoefficient ν κ) (U.responseRestrict ν z),
      (1 + U.responseCoefficient ν κ) (U.responseRestrict ν z')⟫ =
      U.energyBil (fun _ _ => ν) κ z z' := by
  rw [U.responseTransform_apply hU hν, U.responseTransform_apply hU hν,
    WithLp.prod_inner_apply]
  change ⟪Real.sqrt ν • U.weightedEdgeRestrict z.1, Real.sqrt ν • U.weightedEdgeRestrict z'.1⟫ +
    ⟪(Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict (z.2 - U.streamOp κ z.1),
      (Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict (z'.2 - U.streamOp κ z'.1)⟫ = _
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    U.inner_weightedEdgeRestrict, U.inner_weightedEdgeRestrict,
    U.energyBil_apply, U.edgeInner_mulHom_const, U.edgeInner_mulHom_const]
  have hs : Real.sqrt ν * Real.sqrt ν = ν := Real.mul_self_sqrt hν.le
  have hs' : (Real.sqrt ν)⁻¹ * (Real.sqrt ν)⁻¹ = ν⁻¹ := by rw [← mul_inv, hs]
  rw [← mul_assoc, hs, ← mul_assoc, hs']

theorem norm_sq_responseTransform (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (κ : Site d → Fin d → Fin d → ℝ) (z : EdgePair d) :
    ‖(1 + U.responseCoefficient ν κ) (U.responseRestrict ν z)‖^2 =
      U.energy (fun _ _ => ν) κ z := by
  rw [← real_inner_self_eq_norm_sq, U.inner_responseTransform hU hν, energy]

/-- The Hilbert-space minimizer is the transformed minimizer of the cell problem,
not just a field having the same energy. -/
theorem transformedMinimizer_eq_response (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d) :
    Analysis.transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
      (1 + U.responseCoefficient ν κ) =
      (1 + U.responseCoefficient ν κ)
        (U.responseRestrict ν (U.minimiser hU (fun _ _ => hν) κ P)) := by
  let T : U.ResponseSpace →L[ℝ] U.ResponseSpace := 1 + U.responseCoefficient ν κ
  let V := U.responseVariations ν
  let x := U.responseBase ν P
  let z := U.minimiser hU (fun _ _ => hν) κ P
  let y := T (U.responseRestrict ν z)
  let Y := Analysis.transformedMinimizer V x T
  obtain ⟨v, hv⟩ := U.response_admissible ν P (U.isAdmissible_minimiser hU (fun _ _ => hν) κ P)
  obtain ⟨w, hw⟩ := Analysis.transformedMinimizer_mem_affine V x T
  have hyd : y - Y ∈ Analysis.transformedVariation V T := by
    change y - Y ∈ V.map T.toLinearMap
    have he : y - Y = T ((v : U.ResponseSpace) - w) := by
      rw [show y = T (x+v) from congrArg T hv, show Y = T (x+w) from hw, map_sub]
      simp only [map_add]; abel
    rw [he]
    exact ⟨_, V.sub_mem v.property w.property, rfl⟩
  have hyorth : ∀ u : Analysis.transformedVariation V T, ⟪y,(u:U.ResponseSpace)⟫ = 0 := by
    intro u
    obtain ⟨u₀, hu₀, heu⟩ := u.property
    obtain ⟨a, ha⟩ := hu₀
    rw [← heu, ← ha]
    exact (U.inner_responseTransform hU hν κ z (U.varIncl a)).trans
      (U.energyBil_minimiser hU (fun _ _ => hν) κ P a)
  have hzero : ⟪y - Y, y - Y⟫ = 0 := by
    rw [inner_sub_left, hyorth ⟨y-Y,hyd⟩, Analysis.transformedMinimizer_orthogonal V x T ⟨y-Y,hyd⟩, sub_zero]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hzero)).symm

theorem transformedMinimizer_energy_eq (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d) :
    ‖Analysis.transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
      (1 + U.responseCoefficient ν κ)‖^2 =
      U.energy (fun _ _ => ν) κ (U.minimiser hU (fun _ _ => hν) κ P) := by
  rw [U.transformedMinimizer_eq_response hU hν, U.norm_sq_responseTransform hU hν]


/-- The coarse bilinear form is the inner product of the transformed responses. -/
theorem coarseBil_eq_response_inner (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (κ : Site d → Fin d → Fin d → ℝ) (P Q : Datum d) :
    U.coarseBil hU (fun _ _ => hν) κ P Q =
      ⟪Analysis.transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
          (1 + U.responseCoefficient ν κ),
        Analysis.transformedMinimizer (U.responseVariations ν) (U.responseBase ν Q)
          (1 + U.responseCoefficient ν κ)⟫ := by
  rw [U.transformedMinimizer_eq_response hU hν, U.transformedMinimizer_eq_response hU hν,
    U.inner_responseTransform hU hν, U.coarseBil_apply]

theorem coarseForm_eq_response_norm_sq (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d) :
    U.coarseForm (fun _ _ => ν) κ P.1 P.2 =
      ‖Analysis.transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
        (1 + U.responseCoefficient ν κ)‖^2 := by
  rw [U.coarseForm_eq_coarseBil hU (fun _ _ => hν) κ P,
    U.coarseBil_eq_response_inner hU hν, real_inner_self_eq_norm_sq]

/-- The coefficient operator depends linearly on the plaquette stream. -/
noncomputable def responseCoefficientLinear (ν : ℝ) :
    (Site d → Fin d → Fin d → ℝ) →ₗ[ℝ] (U.ResponseSpace →L[ℝ] U.ResponseSpace) where
  toFun := U.responseCoefficient ν
  map_add' κ κ' := by
    ext z : 1
    apply WithLp.ofLp_injective 2
    rw [U.responseCoefficient_apply, add_apply, U.responseCoefficient_apply,
      U.responseCoefficient_apply, WithLp.ofLp_add]
    refine Prod.ext (by simp) ?_
    change -ν⁻¹ • U.finiteStream (κ+κ') z.ofLp.1 =
      -ν⁻¹ • U.finiteStream κ z.ofLp.1 + -ν⁻¹ • U.finiteStream κ' z.ofLp.1
    have he (Q : Site d → Fin d → ℝ) : U.streamOp (κ+κ') Q = U.streamOp κ Q + U.streamOp κ' Q := by
      funext x i
      simp only [streamOp,Pi.add_apply,← add_div]
      congr 1
      unfold streamNum
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by simp only [Pi.add_apply]; ring
    change -ν⁻¹ • U.weightedEdgeRestrict (U.streamOp (κ+κ') (U.weightedEdgeExtend z.ofLp.1)) = _
    rw [he, map_add, smul_add]
    rfl
  map_smul' c κ := by
    ext z : 1
    apply WithLp.ofLp_injective 2
    rw [U.responseCoefficient_apply, RingHom.id_apply, smul_apply, U.responseCoefficient_apply,
      WithLp.ofLp_smul]
    refine Prod.ext (by simp) ?_
    change -ν⁻¹ • U.finiteStream (c • κ) z.ofLp.1 =
      c • (-ν⁻¹ • U.finiteStream κ z.ofLp.1)
    have he (Q : Site d → Fin d → ℝ) : U.streamOp (c • κ) Q = c • U.streamOp κ Q := by
      funext x i
      simp only [streamOp, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc]
      congr 1
      unfold streamNum
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring
    change -ν⁻¹ • U.weightedEdgeRestrict (U.streamOp (c • κ) (U.weightedEdgeExtend z.ofLp.1)) = _
    rw [he,map_smul,smul_comm c]
    rfl

@[simp] theorem responseCoefficientLinear_apply (ν : ℝ) (κ : Site d → Fin d → Fin d → ℝ) :
    U.responseCoefficientLinear ν κ = U.responseCoefficient ν κ := rfl

theorem responseCoefficient_sum {B : Type*} (s : Finset B) (ν : ℝ)
    (κ : B → Site d → Fin d → Fin d → ℝ) (a : B → ℝ) :
    U.responseCoefficient ν (∑ b∈s, a b • κ b) =
      ∑ b∈s, a b • U.responseCoefficient ν (κ b) := by
  rw [← U.responseCoefficientLinear_apply, map_sum]
  simp only [map_smul, responseCoefficientLinear_apply]

theorem finite_streamEnergy_eq_coarseForm {B : Type*} [Fintype B] [DecidableEq B]
    (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (κ : B → Site d → Fin d → Fin d → ℝ) (a : B → ℝ) (P : Datum d) :
    Analysis.streamEnergy (U.responseVariations ν) (U.responseBase ν P)
      (fun b => U.responseCoefficient ν (κ b)) a =
      U.coarseForm (fun _ _ => ν) (∑ b, a b • κ b) P.1 P.2 := by
  rw [U.coarseForm_eq_response_norm_sq hU hν, U.responseCoefficient_sum]
  rfl

end OrientedLines.Discrete.Box

open scoped RealInnerProductSpace
open ContinuousLinearMap
namespace OrientedLines.Discrete
open Analysis
variable {d : ℕ}
theorem Box.norm_responseMinimizer_sub_le (U : Box d) (ν : ℝ) (P : Datum d)
    (κ κ' : Site d → Fin d → Fin d → ℝ) :
    let A := U.responseCoefficient ν κ
    let A' := U.responseCoefficient ν κ'
    let D := U.responseCoefficient ν (κ'-κ)
    ‖transformedMinimizer (U.responseVariations ν) (U.responseBase ν P) (1+A') -
      transformedMinimizer (U.responseVariations ν) (U.responseBase ν P) (1+A)‖ ≤
      ‖D‖*(3+‖D‖)*‖transformedMinimizer (U.responseVariations ν) (U.responseBase ν P) (1+A)‖ := by
  intro A A' D
  apply norm_transformedMinimizer_shear_sub_le _ _ _ _ D
  · exact U.responseCoefficient_mul_zero ν _ _
  · intro z
    have hd : D=A'-A := by
      change U.responseCoefficientLinear ν (κ'-κ)=U.responseCoefficientLinear ν κ'-U.responseCoefficientLinear ν κ
      exact map_sub _ _ _
    have hDz : D (A z)=0 := U.responseCoefficient_mul_zero ν _ _ z
    simp only [add_apply,one_apply_eq_self,map_add,hDz,add_zero]
    rw [hd,sub_apply]
    abel

end OrientedLines.Discrete
