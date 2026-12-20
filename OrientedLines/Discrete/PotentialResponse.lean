module

public import OrientedLines.Discrete.MeanZeroPoincare
public import OrientedLines.Discrete.Potential
public import OrientedLines.Discrete.FiniteCellResponse
public import OrientedLines.Discrete.Corrector

/-! # Normalized potential response

Recover the zero-boundary and zero-mean potentials by inverting the
weighted gradient on its range after orthogonal projection. The two
Poincaré inequalities give uniform operator bounds for the normalized
potential maps, and the maps recover the actual minimizing potentials.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

abbrev VertexSpace := EuclideanSpace ℝ ↥U.vertices

noncomputable def vertexScale (x : ↥U.vertices) : ℝ :=
  Real.sqrt (U.vertexWeight x.val / U.volume)

theorem vertexScale_pos (hU : 0 < U.volume) (x : ↥U.vertices) : 0 < U.vertexScale x :=
  Real.sqrt_pos.2 (div_pos (U.vertexWeight_pos _) (by exact_mod_cast hU))

noncomputable def weightedVertexRestrict : (Site d → ℝ) →ₗ[ℝ] U.VertexSpace where
  toFun f := WithLp.toLp 2 fun x => U.vertexScale x * f x.val
  map_add' f g := by
    ext x
    change U.vertexScale x * (f x.val+g x.val) = U.vertexScale x*f x.val+U.vertexScale x*g x.val
    ring
  map_smul' c f := by
    ext x
    change U.vertexScale x * (c*f x.val) = c*(U.vertexScale x*f x.val)
    ring

@[simp] theorem weightedVertexRestrict_apply (f : Site d → ℝ) (x : ↥U.vertices) :
    (U.weightedVertexRestrict f).ofLp x = U.vertexScale x * f x.val := rfl

noncomputable def weightedVertexExtend : U.VertexSpace →ₗ[ℝ] (Site d → ℝ) where
  toFun f x := if h : x ∈ U.vertices then f.ofLp ⟨x,h⟩ / U.vertexScale ⟨x,h⟩ else 0
  map_add' f g := by
    funext x
    by_cases h : x ∈ U.vertices <;> simp [h,add_div]
  map_smul' c f := by
    funext x
    by_cases h : x ∈ U.vertices <;> simp [h,mul_div_assoc]

@[simp] theorem weightedVertexExtend_apply_mem (v : U.VertexSpace) (x : ↥U.vertices) :
    U.weightedVertexExtend v x.val = v.ofLp x / U.vertexScale x := by
  simp [weightedVertexExtend,x.property]

theorem weightedVertexExtend_weightedVertexRestrict (hU : 0 < U.volume) (f : Site d → ℝ)
    (x : Site d) (hx : x ∈ U.vertices) :
    U.weightedVertexExtend (U.weightedVertexRestrict f) x = f x := by
  rw [U.weightedVertexExtend_apply_mem _ ⟨x,hx⟩,U.weightedVertexRestrict_apply]
  field_simp [ne_of_gt (U.vertexScale_pos hU ⟨x,hx⟩)]

theorem weightedVertexRestrict_weightedVertexExtend (hU : 0 < U.volume) (v : U.VertexSpace) :
    U.weightedVertexRestrict (U.weightedVertexExtend v) = v := by
  ext x
  rw [U.weightedVertexRestrict_apply,U.weightedVertexExtend_apply_mem]
  field_simp [ne_of_gt (U.vertexScale_pos hU x)]

theorem inner_weightedVertexRestrict (f g : Site d → ℝ) :
    ⟪U.weightedVertexRestrict f,U.weightedVertexRestrict g⟫ = U.inner f g := by
  rw [PiLp.inner_apply, inner, Finset.sum_div,Finset.sum_subtype U.vertices (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [weightedVertexRestrict_apply]
  change (U.vertexScale x * g x.val)*(U.vertexScale x * f x.val) = _
  have hs : (U.vertexScale x)^2 = U.vertexWeight x.val / U.volume :=
    Real.sq_sqrt (div_nonneg (U.vertexWeight_pos _).le (Nat.cast_nonneg _))
  calc
    _ = (U.vertexScale x)^2*f x.val*g x.val := by ring
    _ = _ := by rw [hs]; ring

theorem norm_sq_weightedVertexRestrict (f : Site d → ℝ) :
    ‖U.weightedVertexRestrict f‖^2 = U.inner f f := by
  rw [← real_inner_self_eq_norm_sq,U.inner_weightedVertexRestrict]

noncomputable def weightedGradient : U.VertexSpace →L[ℝ] U.EdgeSpace :=
  LinearMap.toContinuousLinearMap (U.weightedEdgeRestrict.comp (gradHom.comp U.weightedVertexExtend))

theorem weightedGradient_apply (v : U.VertexSpace) :
    U.weightedGradient v = U.weightedEdgeRestrict (grad (U.weightedVertexExtend v)) := rfl

theorem weightedGradient_restrict (hU : 0 < U.volume) (u : Site d → ℝ) :
    U.weightedGradient (U.weightedVertexRestrict u) = U.weightedEdgeRestrict (grad u) := by
  rw [U.weightedGradient_apply]
  ext e
  rw [U.weightedEdgeRestrict_apply,U.weightedEdgeRestrict_apply]
  obtain ⟨hx,hy⟩ := U.mem_edges.mp e.property
  unfold grad
  rw [U.weightedVertexExtend_weightedVertexRestrict hU _ _ hy,
    U.weightedVertexExtend_weightedVertexRestrict hU _ _ hx]

noncomputable def zeroBoundaryVertex : Submodule ℝ U.VertexSpace :=
  U.zeroBoundary.comap U.weightedVertexExtend

noncomputable def meanZeroVertex : Submodule ℝ U.VertexSpace :=
  (innerSL ℝ (U.weightedVertexRestrict (fun _ => 1))).ker

theorem mem_zeroBoundaryVertex_restrict (hU : 0 < U.volume) {u : Site d → ℝ}
    (hu : u ∈ U.zeroBoundary) : U.weightedVertexRestrict u ∈ U.zeroBoundaryVertex := by
  change U.weightedVertexExtend (U.weightedVertexRestrict u) ∈ U.zeroBoundary
  intro x hx
  by_cases h : x ∈ U.vertices
  · rw [U.weightedVertexExtend_weightedVertexRestrict hU u x h]
    exact hu x hx
  · simp [weightedVertexExtend,h]

theorem mem_meanZeroVertex_iff (hU : 0 < U.volume) (v : U.VertexSpace) :
    v ∈ U.meanZeroVertex ↔ U.inner (U.weightedVertexExtend v) (fun _ => 1) = 0 := by
  change ⟪U.weightedVertexRestrict (fun _ => 1),v⟫ = 0 ↔ _
  rw [real_inner_comm,← U.weightedVertexRestrict_weightedVertexExtend hU v,
    U.inner_weightedVertexRestrict]
  rw [U.weightedVertexRestrict_weightedVertexExtend hU v]

theorem mem_meanZeroVertex_restrict {u : Site d → ℝ}
    (hu : U.inner u (fun _ => 1) = 0) : U.weightedVertexRestrict u ∈ U.meanZeroVertex := by
  change ⟪U.weightedVertexRestrict (fun _ => 1),U.weightedVertexRestrict u⟫ = 0
  rw [real_inner_comm,U.inner_weightedVertexRestrict,hu]

theorem norm_zeroBoundaryVertex_le (i : Fin d) (hU : 0 < U.volume) {R : ℝ}
    (hR : 1 ≤ R) (hi : (U.size i:ℝ) ≤ R) (v : U.zeroBoundaryVertex) :
    ‖(v:U.VertexSpace)‖ ≤ 2*R*‖U.weightedGradient v‖ := by
  have hu : U.weightedVertexExtend (v:U.VertexSpace) ∈ U.zeroBoundary := v.property
  have hh := U.inner_self_le_poincare i hu
  rw [← U.norm_sq_weightedVertexRestrict,U.weightedVertexRestrict_weightedVertexExtend hU,
    ← U.norm_sq_weightedEdgeRestrict,← U.weightedGradient_apply] at hh
  have hR' : 0 ≤ R := by linarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hcoef : (U.size i:ℝ)*(U.size i+1) ≤ (2*R)^2 := by
    have ht := mul_le_mul hi (show (U.size i:ℝ)+1 ≤ 2*R by linarith) (by positivity) hR'
    nlinarith only [ht, sq_nonneg R]
  rw [mul_pow]
  exact hh.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))

theorem norm_meanZeroVertex_le (hsize : ∀ i, 0 < U.size i) {R : ℝ} (hR : 1 ≤ R)
    (hside : ∀ i, (U.size i:ℝ) ≤ R) (v : U.meanZeroVertex) :
    ‖(v:U.VertexSpace)‖ ≤ 2*d*R*‖U.weightedGradient v‖ := by
  have hU := U.volume_pos_iff.mpr hsize
  have hh := U.inner_self_le_meanZero_poincare hsize (U.weightedVertexExtend v)
    ((U.mem_meanZeroVertex_iff hU v).mp v.property) hR hside
  rw [← U.norm_sq_weightedVertexRestrict,U.weightedVertexRestrict_weightedVertexExtend hU,
    ← U.norm_sq_weightedEdgeRestrict,← U.weightedGradient_apply] at hh
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    _ ≤ _ := hh
    _ = _ := by ring

section Inverse
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (G : E →L[ℝ] H) (S : Submodule ℝ E)

noncomputable def inverseGradient : H →L[ℝ] E :=
  S.subtypeL.comp ((LinearMap.toContinuousLinearMap (G.toLinearMap.comp S.subtype).leftInverse).comp
    (LinearMap.range (G.toLinearMap.comp S.subtype)).starProjection)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] in
private theorem injective_of_norm_bound {C : ℝ}
    (h : ∀ v : S, ‖(v:E)‖ ≤ C*‖G v‖) :
    Function.Injective (G.toLinearMap.comp S.subtype) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  have he : G v = 0 := hv
  have hh := h v
  rw [he,norm_zero,mul_zero] at hh
  exact Subtype.ext (norm_le_zero_iff.mp hh)

private theorem inverseGradient_apply {C : ℝ}
    (h : ∀ v : S, ‖(v:E)‖ ≤ C*‖G v‖) (v : S) :
    inverseGradient G S (G v) = (v:E) := by
  let A := G.toLinearMap.comp S.subtype
  have hv : G v ∈ LinearMap.range A := ⟨v,rfl⟩
  have he := (Submodule.starProjection_eq_self_iff (K := LinearMap.range A)).mpr hv
  change ((A.leftInverse ((LinearMap.range A).starProjection (G v)) : S) : E) = _
  rw [he]
  congr 1
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (injective_of_norm_bound G S h)) v

private theorem norm_inverseGradient_le {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : S, ‖(v:E)‖ ≤ C*‖G v‖) (z : H) :
    ‖inverseGradient G S z‖ ≤ C*‖z‖ := by
  let A := G.toLinearMap.comp S.subtype
  obtain ⟨v,hv⟩ := (LinearMap.range A).starProjection_apply_mem z
  change G v = (LinearMap.range A).starProjection z at hv
  change ‖((A.leftInverse ((LinearMap.range A).starProjection z) : S) : E)‖ ≤ _
  rw [← hv]
  have he : A.leftInverse (G v) = v :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (injective_of_norm_bound G S h)) v
  rw [he]
  exact (h v).trans (mul_le_mul_of_nonneg_left (by rw [hv]; exact (LinearMap.range A).norm_starProjection_apply_le z) hC)

private theorem inverseGradient_orthogonal (z : H)
    (hz : ∀ v : S, ⟪G v,z⟫ = 0) : inverseGradient G S z = 0 := by
  let A := G.toLinearMap.comp S.subtype
  have ho : z ∈ (LinearMap.range A)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v,rfl⟩
    exact hz v
  have he := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr ho
  change ((A.leftInverse ((LinearMap.range A).starProjection z) : S) : E) = _
  rw [Submodule.starProjection,ContinuousLinearMap.comp_apply,he,map_zero,map_zero]
  rfl

end Inverse

noncomputable def recoverZeroBoundary : U.EdgeSpace →L[ℝ] U.VertexSpace :=
  inverseGradient U.weightedGradient U.zeroBoundaryVertex

noncomputable def recoverMeanZero : U.EdgeSpace →L[ℝ] U.VertexSpace :=
  inverseGradient U.weightedGradient U.meanZeroVertex

theorem recoverZeroBoundary_grad (i : Fin d) (hU : 0 < U.volume) {u : Site d → ℝ}
    (hu : u ∈ U.zeroBoundary) :
    U.recoverZeroBoundary (U.weightedEdgeRestrict (grad u)) = U.weightedVertexRestrict u := by
  let v : U.zeroBoundaryVertex := ⟨U.weightedVertexRestrict u,U.mem_zeroBoundaryVertex_restrict hU hu⟩
  rw [← U.weightedGradient_restrict hU]
  exact inverseGradient_apply U.weightedGradient U.zeroBoundaryVertex
    (U.norm_zeroBoundaryVertex_le i hU (R := (U.size i:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) (U.size i)]) (by linarith)) v

theorem recoverMeanZero_grad (hsize : ∀ i, 0 < U.size i) {u : Site d → ℝ}
    (hu : U.inner u (fun _ => 1) = 0) {R : ℝ} (hR : 1 ≤ R) (hside : ∀ i, (U.size i:ℝ) ≤ R) :
    U.recoverMeanZero (U.weightedEdgeRestrict (grad u)) = U.weightedVertexRestrict u := by
  let v : U.meanZeroVertex := ⟨U.weightedVertexRestrict u,U.mem_meanZeroVertex_restrict hu⟩
  rw [← U.weightedGradient_restrict (U.volume_pos_iff.mpr hsize)]
  exact inverseGradient_apply U.weightedGradient U.meanZeroVertex (U.norm_meanZeroVertex_le hsize hR hside) v

theorem recoverZeroBoundary_const (p : Fin d → ℝ) :
    U.recoverZeroBoundary (U.weightedEdgeRestrict (constField p)) = 0 := by
  apply inverseGradient_orthogonal
  intro v
  rw [U.weightedGradient_apply,U.inner_weightedEdgeRestrict,U.edgeInner_constField]
  exact Finset.sum_eq_zero fun i _ => by
    rw [U.edgeMean_eq_zero_of_mem_potZero (U.grad_mem_potZero v.property),mul_zero]

theorem norm_recoverZeroBoundary_le (i : Fin d) (hU : 0 < U.volume) {R : ℝ}
    (hR : 1 ≤ R) (hi : (U.size i:ℝ) ≤ R) (z : U.EdgeSpace) :
    ‖U.recoverZeroBoundary z‖ ≤ 2*R*‖z‖ :=
  norm_inverseGradient_le U.weightedGradient U.zeroBoundaryVertex (by positivity)
    (U.norm_zeroBoundaryVertex_le i hU hR hi) z

theorem norm_recoverMeanZero_le (hsize : ∀ i, 0 < U.size i) {R : ℝ}
    (hR : 1 ≤ R) (hside : ∀ i, (U.size i:ℝ) ≤ R) (z : U.EdgeSpace) :
    ‖U.recoverMeanZero z‖ ≤ 2*d*R*‖z‖ :=
  norm_inverseGradient_le U.weightedGradient U.meanZeroVertex (by positivity)
    (U.norm_meanZeroVertex_le hsize hR hside) z

/-- The first and second components of the transformed minimizing field. -/
noncomputable def responseFst : U.ResponseSpace →L[ℝ] U.EdgeSpace :=
  LinearMap.toContinuousLinearMap ((LinearMap.fst ℝ _ _).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap)

noncomputable def responseSnd : U.ResponseSpace →L[ℝ] U.EdgeSpace :=
  LinearMap.toContinuousLinearMap ((LinearMap.snd ℝ _ _).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap)

noncomputable def responsePotentialU (ν R : ℝ) : U.ResponseSpace →L[ℝ] U.VertexSpace :=
  (R*Real.sqrt ν)⁻¹ • (U.recoverZeroBoundary.comp U.responseFst)

noncomputable def responsePotentialPsi (ν R : ℝ) : U.ResponseSpace →L[ℝ] U.VertexSpace :=
  (R*Real.sqrt ν)⁻¹ • (U.recoverMeanZero.comp U.responseSnd)

theorem responsePotentialU_apply (ν R : ℝ) (z : U.ResponseSpace) :
    U.responsePotentialU ν R z = (R*Real.sqrt ν)⁻¹ • U.recoverZeroBoundary z.ofLp.1 := rfl

theorem responsePotentialPsi_apply (ν R : ℝ) (z : U.ResponseSpace) :
    U.responsePotentialPsi ν R z = (R*Real.sqrt ν)⁻¹ • U.recoverMeanZero z.ofLp.2 := rfl

private theorem scaled_norm_bound {a R ν C D : ℝ} (hR : 1 ≤ R) (hν : 1 ≤ ν)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (h : a ≤ C*R*D) :
    (R*Real.sqrt ν)⁻¹*a ≤ C*D := by
  have hν' : 0 ≤ ν := by linarith
  have hs : 1 ≤ Real.sqrt ν := by
    simpa using (Real.sqrt_le_sqrt hν)
  have hR' : 0 < R := by linarith
  have hp : 0 < R*Real.sqrt ν := mul_pos hR' (by linarith)
  rw [← div_eq_inv_mul,div_le_iff₀ hp]
  refine h.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ C*R*D by positivity)
  linarith only [h1]

theorem norm_responsePotentialU_le (i : Fin d) (hU : 0 < U.volume) {ν R : ℝ}
    (hν : 1 ≤ ν) (hR : 1 ≤ R) (hi : (U.size i:ℝ) ≤ R) :
    ‖U.responsePotentialU ν R‖ ≤ 2 := by
  apply (U.responsePotentialU ν R).opNorm_le_bound (by norm_num)
  intro z
  rw [U.responsePotentialU_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (scaled_norm_bound hR hν (by norm_num : 0 ≤ (2:ℝ)) (norm_nonneg _)
    (U.norm_recoverZeroBoundary_le i hU hR hi z.ofLp.1)).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le U.EdgeSpace z) (by norm_num))

theorem norm_responsePotentialPsi_le (hsize : ∀ i, 0 < U.size i) {ν R : ℝ}
    (hν : 1 ≤ ν) (hR : 1 ≤ R) (hside : ∀ i, (U.size i:ℝ) ≤ R) :
    ‖U.responsePotentialPsi ν R‖ ≤ 2*d := by
  apply (U.responsePotentialPsi ν R).opNorm_le_bound (by positivity)
  intro z
  rw [U.responsePotentialPsi_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (scaled_norm_bound hR hν (by positivity : 0 ≤ 2*(d:ℝ)) (norm_nonneg _)
    (U.norm_recoverMeanZero_le hsize hR hside z.ofLp.2)).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le U.EdgeSpace z) (by positivity))

theorem responsePotentialU_eq (i : Fin d) (hU : 0 < U.volume) {ν R : ℝ}
    (hν : 0 < ν) (hR : 0 < R) (κ : Site d → Fin d → Fin d → ℝ)
    (z : EdgePair d) (p : Fin d → ℝ) {u : Site d → ℝ}
    (hu : u ∈ U.zeroBoundary) (hz : z.1 = constField p + grad u) :
    U.responsePotentialU ν R ((1+U.responseCoefficient ν κ) (U.responseRestrict ν z)) =
      R⁻¹ • U.weightedVertexRestrict u := by
  rw [U.responseTransform_apply hU hν, U.responsePotentialU_apply]
  change (R*Real.sqrt ν)⁻¹ • U.recoverZeroBoundary (Real.sqrt ν • U.weightedEdgeRestrict z.1) = _
  rw [map_smul,hz,map_add,map_add,U.recoverZeroBoundary_const,U.recoverZeroBoundary_grad i hU hu,zero_add,smul_smul]
  congr 1
  field_simp [ne_of_gt hR,ne_of_gt (Real.sqrt_pos.2 hν)]

theorem responsePotentialPsi_eq (hsize : ∀ i, 0 < U.size i) {ν R : ℝ}
    (hν : 0 < ν) (hR : 1 ≤ R) (hside : ∀ i, (U.size i:ℝ) ≤ R)
    (κ : Site d → Fin d → Fin d → ℝ) (z : EdgePair d) {ψ : Site d → ℝ}
    (hψ : U.inner ψ (fun _ => 1) = 0)
    (hgrad : ∀ e ∈ U.edges, grad ψ e.1 e.2 = U.residual (fun _ _ => ν) κ z e.1 e.2) :
    U.responsePotentialPsi ν R ((1+U.responseCoefficient ν κ) (U.responseRestrict ν z)) =
      R⁻¹ • U.weightedVertexRestrict ψ := by
  have hU := U.volume_pos_iff.mpr hsize
  have hR' : 0 < R := by linarith
  have hs : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.2 hν).ne'
  rw [U.responseTransform_apply hU hν,U.responsePotentialPsi_apply]
  change (R*Real.sqrt ν)⁻¹ • U.recoverMeanZero
    ((Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict (z.2-U.streamOp κ z.1)) = _
  have he : (Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict (z.2-U.streamOp κ z.1) =
      Real.sqrt ν • U.weightedEdgeRestrict (grad ψ) := by
    ext e
    simp only [PiLp.smul_apply,weightedEdgeRestrict_apply,smul_eq_mul]
    rw [hgrad e.val e.property,residual,mulHom_apply]
    field_simp [hs,hν.ne']
    rw [Real.sq_sqrt hν.le]
    ring
  rw [he,map_smul,U.recoverMeanZero_grad hsize hψ hR hside,smul_smul]
  congr 1
  field_simp [hR'.ne',hs]

theorem responsePotentialU_minimiser (i : Fin d) (hU : 0 < U.volume) {ν R : ℝ}
    (hν : 0 < ν) (hR : 0 < R) (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d) :
    U.responsePotentialU ν R (Analysis.transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
      (1+U.responseCoefficient ν κ)) =
        R⁻¹ • U.weightedVertexRestrict (U.minimisingPotential hU (fun _ _ => hν) κ P : Site d → ℝ) := by
  rw [U.transformedMinimizer_eq_response hU hν]
  exact U.responsePotentialU_eq i hU hν hR κ _ P.1 (U.minimisingPotential hU (fun _ _ => hν) κ P).property
    (U.minimiser_fst_eq_potential i hU (fun _ _ => hν) κ P)

theorem responsePotentialPsi_minimiser (hsize : ∀ i, 0 < U.size i) {ν R : ℝ}
    (hν : 0 < ν) (hR : 1 ≤ R) (hside : ∀ i, (U.size i:ℝ) ≤ R)
    (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d) :
    let hU := U.volume_pos_iff.mpr hsize
    let z := U.minimiser hU (fun _ _ => hν) κ P
    ∃ ψ : Site d → ℝ, (∀ e ∈ U.edges, grad ψ e.1 e.2 = U.residual (fun _ _ => ν) κ z e.1 e.2) ∧
      U.inner ψ (fun _ => 1) = 0 ∧
      U.responsePotentialPsi ν R (Analysis.transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
        (1+U.responseCoefficient ν κ)) = R⁻¹ • U.weightedVertexRestrict ψ := by
  dsimp only
  have hU := U.volume_pos_iff.mpr hsize
  obtain ⟨ψ,hgrad,hmean⟩ := U.exists_grad_eq_residual_mean_zero hsize
    (U.energyBil_minimiser hU (fun _ _ => hν) κ P)
  refine ⟨ψ,hgrad,hmean,?_⟩
  rw [U.transformedMinimizer_eq_response hU hν]
  exact U.responsePotentialPsi_eq hsize hν hR hside κ _ hmean hgrad

end OrientedLines.Discrete.Box
