module

public import OrientedLines.Discrete.StreamGauge
public import OrientedLines.Discrete.FreeDirection

/-!
# Symmetry of the pure-flux variational problem

A change of stream preserving the divergence on gradients in the interior
preserves the pure-flux minimum. The skew symmetry makes the difference
orthogonal to all gradients. Axis permutations and reflections preserve the weighted
inner products and the potential and solenoidal variations.
-/

@[expose] public section

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

/-- Two antisymmetric streams with the same interior divergence on gradients have
identical pure-flux forms. The skew symmetry supplies the boundary orthogonality. -/
theorem streamDiff_mem_solZero_of_adjDiv
    {κ κ' : Site d → Fin d → Fin d → ℝ}
    (h : ∀ f x, x ∈ U.interior →
      U.adjDiv (U.streamOp κ (grad f)) x = U.adjDiv (U.streamOp κ' (grad f)) x)
    {F : Site d → Fin d → ℝ} (hF : F ∈ U.potZero) :
    U.streamDiff κ κ' F ∈ U.solZero := by
  obtain ⟨u,hu,rfl⟩ := U.mem_potZero.1 hF
  rw [U.mem_solZero, U.streamDiff_apply]
  refine ⟨U.edgeSupported.sub_mem (U.streamOp_mem_edgeSupported κ' _) (U.streamOp_mem_edgeSupported κ _), ?_⟩
  intro f
  have h0 : ∀ x ∈ U.interior, U.adjDiv (U.streamOp κ' (grad f)-U.streamOp κ (grad f)) x = 0 := by
    intro x hx
    rw [U.adjDiv_sub,h f x hx,sub_self]
  have h1 := U.edgeInner_grad_eq_zero_of_adjDiv_interior h0 hu
  rw [U.edgeInner_sub_left,U.edgeInner_comm (U.streamOp κ' _),U.edgeInner_comm (U.streamOp κ _),
    U.edgeInner_streamOp,U.edgeInner_streamOp] at h1
  rw [U.edgeInner_sub_left,U.edgeInner_comm (U.streamOp κ' _),U.edgeInner_comm (U.streamOp κ _),
    U.edgeInner_streamOp,U.edgeInner_streamOp,
    U.streamForm_skew κ' (grad f) (grad u),U.streamForm_skew κ (grad f) (grad u)]
  linarith

theorem coarseForm_pure_flux_eq_of_same_curl
    {σ : Site d → Fin d → ℝ} {κ κ' : Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, κ x i j = -κ x j i)
    (hκ' : ∀ x i j, κ' x i j = -κ' x j i)
    {v : Site d → Fin d → ℝ} (hv : ∀ x i, v (x+unit i) i = v x i)
    (hc : ∀ x i, (∑ j, (κ x i j - κ (x-unit j) i j)) = -4*v x i)
    (hc' : ∀ x i, (∑ j, (κ' x i j - κ' (x-unit j) i j)) = -4*v x i)
    (q : Fin d → ℝ) : U.coarseForm σ κ 0 q = U.coarseForm σ κ' 0 q := by
  apply U.coarseForm_eq_of_stream_diff_mem_solZero
  intro F hF
  refine U.streamDiff_mem_solZero_of_adjDiv ?_ hF
  intro f x hx
  have h := U.adjDiv_alpha_interior hx κ hκ v hv hc 0 f
  have h' := U.adjDiv_alpha_interior hx κ' hκ' v hv hc' 0 f
  simp only [zero_smul,zero_add,zero_div,zero_mul] at h h'
  linarith

end OrientedLines.Discrete.Box

open OrientedLines.Discrete
namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)
abbrev EdgeField (d : ℕ) := Site d → Fin d → ℝ

/-- A finite-cell edge isometry, combined with a solenoidal change of the
stream on zero-boundary gradients, preserves the pure-flux minimum. -/
theorem coarseForm_pure_flux_eq_of_edge_change
    (ν : ℝ) (κ κ' : Site d → Fin d → Fin d → ℝ)
    (E : EdgeField d ≃ₗ[ℝ] EdgeField d) (q q' : Fin d → ℝ)
    (hE : ∀ F G, U.edgeInner (E F) (E G) = U.edgeInner F G)
    (hp : ∀ F, F ∈ U.potZero ↔ E F ∈ U.potZero)
    (hs : ∀ G, G ∈ U.solZero ↔ E G ∈ U.solZero)
    (hq : E (constField q) = constField q')
    (hdiff : ∀ F ∈ U.potZero,
      U.streamOp κ' (E F) - E (U.streamOp κ F) ∈ U.solZero) :
    U.coarseForm (fun _ _ => ν) κ 0 q = U.coarseForm (fun _ _ => ν) κ' 0 q' := by
  let L : EdgeField d →ₗ[ℝ] EdgeField d :=
    U.streamHom κ' - E.toLinearMap.comp ((U.streamHom κ).comp E.symm.toLinearMap)
  let e := (LinearEquiv.prodCongr E E).trans (shear L)
  have hL (F : EdgeField d) : L (E F) = U.streamOp κ' (E F) - E (U.streamOp κ F) := by
    simp [L]
  have he (z : EdgePair d) :
      e z = (E z.1,E z.2 + (U.streamOp κ' (E z.1) - E (U.streamOp κ z.1))) := by
    change (E z.1,E z.2+L (E z.1)) = _
    rw [hL]
  apply U.coarseForm_eq_of_equiv U (P := (0,q)) (P' := (0,q')) e
  · intro z
    rw [he]
    have hzero : constField (0 : Fin d → ℝ) = (0 : EdgeField d) := rfl
    simp only [IsAdmissible,hzero,sub_zero]
    have hz : E z.2 - constField q' = E (z.2-constField q) := by rw [map_sub,hq]
    let D := U.streamOp κ' (E z.1) - E (U.streamOp κ z.1)
    have hsum : E z.2+D-constField q' = E (z.2-constField q)+D := by rw [← hz]; abel
    change z.1 ∈ U.potZero ∧ z.2-constField q ∈ U.solZero ↔
      E z.1 ∈ U.potZero ∧ E z.2+D-constField q' ∈ U.solZero
    rw [hsum]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨(hp _).1 h1,U.solZero.add_mem ((hs _).1 h2) (hdiff _ h1)⟩
    · rintro ⟨h1,h2⟩
      have h1' := (hp _).2 h1
      refine ⟨h1',(hs _).2 ?_⟩
      have h3 := U.solZero.sub_mem h2 (hdiff _ h1')
      change E (z.2-constField q)+D-D ∈ U.solZero at h3
      simpa using h3
  · intro z
    rw [energy_eq,energy_eq,he]
    have hres : E z.2 + (U.streamOp κ' (E z.1) - E (U.streamOp κ z.1)) -
        U.streamOp κ' (E z.1) = E (z.2-U.streamOp κ z.1) := by
      rw [map_sub]; abel
    simp only [hres]
    have hm (a : ℝ) (F : EdgeField d) : mulHom (fun _ _ => a) F = a • F := rfl
    rw [hm,hm,hm,hm,← map_smul,← map_smul,hE,hE]

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete
variable {d : ℕ}

/-- Reindexing lattice sites by a permutation of the axes. -/
def sitePerm (τ : Equiv.Perm (Fin d)) : Site d ≃ Site d where
  toFun x j := x (τ.symm j)
  invFun x j := x (τ j)
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp

theorem sitePerm_add_unit (τ : Equiv.Perm (Fin d)) (x : Site d) (i : Fin d) :
    sitePerm τ (x+unit i) = sitePerm τ x + unit (τ i) := by
  funext j
  change x (τ.symm j)+unit i (τ.symm j) = x (τ.symm j)+unit (τ i) j
  congr 1
  by_cases h : j = τ i
  · subst j; simp
  · rw [unit_of_ne h,unit_of_ne (fun h' => h (by rw [← h',τ.apply_symm_apply]))]

theorem sitePerm_sub_unit (τ : Equiv.Perm (Fin d)) (x : Site d) (i : Fin d) :
    sitePerm τ (x-unit i) = sitePerm τ x - unit (τ i) := by
  have h := sitePerm_add_unit τ (x-unit i) i
  rw [sub_add_cancel] at h
  rw [h,add_sub_cancel_right]

noncomputable def edgePerm (τ : Equiv.Perm (Fin d)) : (Site d → Fin d → ℝ) ≃ₗ[ℝ] (Site d → Fin d → ℝ) where
  toFun F x i := F (sitePerm τ x) (τ i)
  invFun F x i := F ((sitePerm τ).symm x) (τ.symm i)
  left_inv F := by funext x i; simp
  right_inv F := by funext x i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem edgePerm_grad (τ : Equiv.Perm (Fin d)) (f : Site d → ℝ) :
    edgePerm τ (grad f) = grad (f ∘ sitePerm τ) := by
  funext x i
  change f (sitePerm τ x+unit (τ i)) - f (sitePerm τ x) =
    f (sitePerm τ (x+unit i)) - f (sitePerm τ x)
  rw [sitePerm_add_unit]

namespace Box
variable (U : Box d) (τ : Equiv.Perm (Fin d))
variable (hc : ∀ i, U.corner (τ i) = U.corner i) (hs : ∀ i, U.size (τ i) = U.size i)
include hc hs

theorem mem_vertices_sitePerm_iff (x : Site d) : sitePerm τ x ∈ U.vertices ↔ x ∈ U.vertices := by
  rw [mem_vertices,mem_vertices]
  constructor
  · intro h i
    simpa only [sitePerm,Equiv.coe_fn_mk,τ.symm_apply_apply,hc i,hs i] using h (τ i)
  · intro h i
    have hh := h (τ.symm i)
    rw [← hc (τ.symm i),← hs (τ.symm i),τ.apply_symm_apply] at hh
    exact hh

theorem mem_interior_sitePerm_iff (x : Site d) : sitePerm τ x ∈ U.interior ↔ x ∈ U.interior := by
  rw [mem_interior,mem_interior]
  constructor
  · intro h i
    simpa only [sitePerm,Equiv.coe_fn_mk,τ.symm_apply_apply,hc i,hs i] using h (τ i)
  · intro h i
    have hh := h (τ.symm i)
    rw [← hc (τ.symm i),← hs (τ.symm i),τ.apply_symm_apply] at hh
    exact hh

theorem mem_edges_sitePerm_iff (x : Site d) (i : Fin d) :
    (sitePerm τ x, τ i) ∈ U.edges ↔ (x,i) ∈ U.edges := by
  rw [mem_edges,mem_edges,← sitePerm_add_unit,
    U.mem_vertices_sitePerm_iff τ hc hs,U.mem_vertices_sitePerm_iff τ hc hs]

theorem faceWeight_sitePerm (x : Site d) (i : Fin d) :
    U.faceWeight (sitePerm τ x) (τ i) = U.faceWeight x i := by
  simp [faceWeight,sitePerm,hc,hs]

theorem edgeWeight_sitePerm (x : Site d) (i : Fin d) :
    U.edgeWeight (sitePerm τ x) (τ i) = U.edgeWeight x i := by
  unfold edgeWeight
  symm
  apply Finset.prod_equiv τ
  · intro j
    simp [τ.injective.eq_iff]
  · intro j _
    exact (U.faceWeight_sitePerm τ hc hs x j).symm

theorem vertexWeight_sitePerm (x : Site d) :
    U.vertexWeight (sitePerm τ x) = U.vertexWeight x := by
  unfold vertexWeight
  rw [← Equiv.prod_comp τ (fun i => U.faceWeight (sitePerm τ x) i)]
  exact Finset.prod_congr rfl fun i _ => U.faceWeight_sitePerm τ hc hs x i

theorem edgeInner_edgePerm (F G : Site d → Fin d → ℝ) :
    U.edgeInner (edgePerm τ F) (edgePerm τ G) = U.edgeInner F G := by
  unfold edgeInner
  congr 1
  apply Finset.sum_equiv (Equiv.prodCongr (sitePerm τ) τ)
  · rintro ⟨x,i⟩
    exact (U.mem_edges_sitePerm_iff τ hc hs x i).symm
  · rintro ⟨x,i⟩ _
    change U.edgeWeight x i * F (sitePerm τ x) (τ i) * G (sitePerm τ x) (τ i) =
      U.edgeWeight (sitePerm τ x) (τ i) * F (sitePerm τ x) (τ i) * G (sitePerm τ x) (τ i)
    rw [U.edgeWeight_sitePerm τ hc hs]

theorem inner_sitePerm (f g : Site d → ℝ) :
    U.inner (f ∘ sitePerm τ) (g ∘ sitePerm τ) = U.inner f g := by
  unfold inner
  congr 1
  apply Finset.sum_equiv (sitePerm τ)
  · intro x
    exact (U.mem_vertices_sitePerm_iff τ hc hs x).symm
  · intro x _
    simp only [Function.comp_apply]
    rw [U.vertexWeight_sitePerm τ hc hs]

theorem zeroBoundary_comp_sitePerm {u : Site d → ℝ} (hu : u ∈ U.zeroBoundary) :
    u ∘ sitePerm τ ∈ U.zeroBoundary := by
  intro x hx
  exact hu _ (fun h => hx ((U.mem_interior_sitePerm_iff τ hc hs x).1 h))

theorem potZero_edgePerm_iff (F : Site d → Fin d → ℝ) :
    F ∈ U.potZero ↔ edgePerm τ F ∈ U.potZero := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := U.mem_potZero.1 h
    rw [edgePerm_grad]
    exact U.grad_mem_potZero (U.zeroBoundary_comp_sitePerm τ hc hs hu)
  · intro h
    obtain ⟨u,hu,he⟩ := U.mem_potZero.1 h
    have hc' : ∀ i, U.corner (τ.symm i) = U.corner i := by intro i; rw [← hc (τ.symm i),τ.apply_symm_apply]
    have hs' : ∀ i, U.size (τ.symm i) = U.size i := by intro i; rw [← hs (τ.symm i),τ.apply_symm_apply]
    refine U.mem_potZero.2 ⟨u ∘ sitePerm τ.symm,U.zeroBoundary_comp_sitePerm τ.symm hc' hs' hu,?_⟩
    rw [← edgePerm_grad,he]
    funext x i
    change F (sitePerm τ (sitePerm τ.symm x)) (τ (τ.symm i)) = F x i
    have hh : sitePerm τ (sitePerm τ.symm x) = x := by funext j; simp [sitePerm]
    rw [hh,τ.apply_symm_apply]

theorem solZero_edgePerm_iff (F : Site d → Fin d → ℝ) :
    F ∈ U.solZero ↔ edgePerm τ F ∈ U.solZero := by
  have h (ρ : Equiv.Perm (Fin d)) (hcρ : ∀ i, U.corner (ρ i) = U.corner i)
      (hsρ : ∀ i, U.size (ρ i) = U.size i) (G : Site d → Fin d → ℝ)
      (hG : G ∈ U.solZero) : edgePerm ρ G ∈ U.solZero := by
    refine ⟨?_,?_⟩
    · intro x i hx
      exact hG.1 _ _ (fun h => hx ((U.mem_edges_sitePerm_iff ρ hcρ hsρ x i).1 h))
    · intro f
      have he : edgePerm ρ (grad (f ∘ sitePerm ρ.symm)) = grad f := by
        rw [edgePerm_grad]
        congr 1
        funext x
        simp [Function.comp_apply,sitePerm]
      rw [← he,U.edgeInner_edgePerm ρ hcρ hsρ]
      exact hG.2 _
  constructor
  · exact h τ hc hs F
  · intro hF
    have hc' : ∀ i, U.corner (τ.symm i) = U.corner i := by intro i; rw [← hc (τ.symm i),τ.apply_symm_apply]
    have hs' : ∀ i, U.size (τ.symm i) = U.size i := by intro i; rw [← hs (τ.symm i),τ.apply_symm_apply]
    have hh := h τ.symm hc' hs' _ hF
    have he : edgePerm τ.symm (edgePerm τ F) = F := by funext x i; simp [edgePerm,sitePerm]
    rwa [he] at hh

end Box
end OrientedLines.Discrete

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d) (τ : Equiv.Perm (Fin d))
variable (hc : ∀ i, U.corner (τ i) = U.corner i) (hs : ∀ i, U.size (τ i) = U.size i)
include hc hs

/-- The pure-flux variational problem is covariant under an axis permutation
when the corresponding interior drifts transform by that permutation. -/
theorem coarseForm_pure_flux_eq_of_perm_drift (ν : ℝ)
    (κ κ' : Site d → Fin d → Fin d → ℝ)
    (hk : ∀ x i j, κ x i j = -κ x j i)
    (hk' : ∀ x i j, κ' x i j = -κ' x j i)
    (v v' : Site d → Fin d → ℝ)
    (hv : ∀ x i, v (x+unit i) i = v x i)
    (hv' : ∀ x i, v' (x+unit i) i = v' x i)
    (hd : ∀ x i, (∑ j, (κ x i j-κ (x-unit j) i j)) = -4*v x i)
    (hd' : ∀ x i, (∑ j, (κ' x i j-κ' (x-unit j) i j)) = -4*v' x i)
    (hperm : ∀ x i, v' x i = v (sitePerm τ x) (τ i))
    (q : Fin d → ℝ) :
    U.coarseForm (fun _ _ => ν) κ 0 q =
      U.coarseForm (fun _ _ => ν) κ' 0 (fun i => q (τ i)) := by
  refine U.coarseForm_pure_flux_eq_of_edge_change ν κ κ' (edgePerm τ) q _
    (U.edgeInner_edgePerm τ hc hs) (U.potZero_edgePerm_iff τ hc hs)
    (U.solZero_edgePerm_iff τ hc hs) rfl ?_
  intro F hF
  obtain ⟨u,hu,rfl⟩ := U.mem_potZero.1 hF
  let E := edgePerm τ
  have hdiv (x : Site d) (hx : x ∈ U.interior) (f : Site d → ℝ) :
      U.adjDiv (U.streamOp κ' (grad (f ∘ sitePerm τ))) x =
      U.adjDiv (U.streamOp κ (grad f)) (sitePerm τ x) := by
    have h := U.adjDiv_alpha_interior ((U.mem_interior_sitePerm_iff τ hc hs x).2 hx)
      κ hk v hv hd 0 f
    have h' := U.adjDiv_alpha_interior hx κ' hk' v' hv' hd' 0 (f ∘ sitePerm τ)
    simp only [zero_smul,zero_add,zero_div,zero_mul,Function.comp_apply] at h h'
    have hh : (∑ i, v' x i * (f (sitePerm τ (x+unit i))-f (sitePerm τ (x-unit i)))) =
      ∑ i, v (sitePerm τ x) i * (f (sitePerm τ x+unit i)-f (sitePerm τ x-unit i)) := by
      simp_rw [hperm,sitePerm_add_unit,sitePerm_sub_unit]
      exact Equiv.sum_comp τ (fun j => v (sitePerm τ x) j * (f (sitePerm τ x+unit j)-f (sitePerm τ x-unit j)))
    rw [hh] at h'
    linarith
  have hpair (f : Site d → ℝ) :
      U.edgeInner (E (grad u)) (U.streamOp κ' (E (grad f))) =
      U.edgeInner (grad u) (U.streamOp κ (grad f)) := by
    change U.edgeInner (edgePerm τ (grad u)) (U.streamOp κ' (edgePerm τ (grad f))) = _
    rw [edgePerm_grad,edgePerm_grad,U.edgeInner_grad,U.edgeInner_grad,
      ← U.inner_sitePerm τ hc hs u (U.adjDiv (U.streamOp κ (grad f)))]
    unfold inner
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ U.interior
    · rw [hdiv x hx f]
      rfl
    · have hn : sitePerm τ x ∉ U.interior := fun h => hx ((U.mem_interior_sitePerm_iff τ hc hs x).1 h)
      simp [Function.comp_apply,hu _ hn]
  refine ⟨U.edgeSupported.sub_mem (U.streamOp_mem_edgeSupported κ' _) ?_,?_⟩
  · intro x i hx
    exact U.streamOp_mem_edgeSupported κ _ _ _
      (fun h => hx ((U.mem_edges_sitePerm_iff τ hc hs x i).1 h))
  · intro f
    have he : E (grad (f ∘ sitePerm τ.symm)) = grad f := by
      dsimp [E]; rw [edgePerm_grad]
      congr 1
      funext x
      simp [Function.comp_apply,sitePerm]
    let g := f ∘ sitePerm τ.symm
    have hsk (k : Site d → Fin d → Fin d → ℝ) (A B : Site d → Fin d → ℝ) :
        U.edgeInner (U.streamOp k A) B = -U.edgeInner A (U.streamOp k B) := by
      rw [U.edgeInner_comm (U.streamOp k A),U.edgeInner_streamOp,U.streamForm_skew k B A,← U.edgeInner_streamOp]
    change U.edgeInner (U.streamOp κ' (E (grad u)) - E (U.streamOp κ (grad u))) (grad f) = 0
    rw [← he,U.edgeInner_sub_left,hsk κ' (E (grad u)) (E (grad g))]
    change -U.edgeInner (E (grad u)) (U.streamOp κ' (E (grad g))) -
      U.edgeInner (E (U.streamOp κ (grad u))) (E (grad g)) = 0
    rw [U.edgeInner_edgePerm τ hc hs,hsk κ (grad u) (grad g),hpair g]
    ring

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d) (k : Fin d)

/-- Reflect the rectangular cell about the midpoint in direction k. -/
def siteReflect : Site d ≃ Site d where
  toFun x j := if j = k then 2*U.corner k + U.size k - x k else x j
  invFun x j := if j = k then 2*U.corner k + U.size k - x k else x j
  left_inv x := by
    funext j
    by_cases hj : j=k
    · subst j; simp
    · simp [hj]
  right_inv x := by
    funext j
    by_cases hj : j=k
    · subst j; simp
    · simp [hj]

@[simp] theorem siteReflect_apply_self (x : Site d) :
    U.siteReflect k x k = 2*U.corner k+U.size k-x k := by simp [siteReflect]

theorem siteReflect_apply_of_ne {j : Fin d} (h : j ≠ k) (x : Site d) :
    U.siteReflect k x j = x j := by simp [siteReflect,h]

@[simp] theorem siteReflect_siteReflect (x : Site d) :
    U.siteReflect k (U.siteReflect k x) = x := (U.siteReflect k).left_inv x

theorem siteReflect_add_unit (x : Site d) (i : Fin d) :
    U.siteReflect k (x+unit i) =
      if i = k then U.siteReflect k x-unit i else U.siteReflect k x+unit i := by
  funext j
  by_cases hi : i=k
  · subst i
    by_cases hj : j=k
    · subst j; simp; omega
    · simp [siteReflect_apply_of_ne, hj]
  · simp only [if_neg hi]
    by_cases hj : j=k
    · subst j; simp [unit_of_ne (Ne.symm hi)]
    · simp [siteReflect_apply_of_ne, hj]

theorem siteReflect_sub_unit (x : Site d) (i : Fin d) :
    U.siteReflect k (x-unit i) =
      if i = k then U.siteReflect k x+unit i else U.siteReflect k x-unit i := by
  have h := U.siteReflect_add_unit k (x-unit i) i
  rw [sub_add_cancel] at h
  by_cases hi : i=k
  · rw [if_pos hi] at h ⊢
    rw [h,sub_add_cancel]
  · rw [if_neg hi] at h ⊢
    rw [h,add_sub_cancel_right]

/-- The lower endpoint of the reflected edge. -/
def edgeReflectBase (x : Site d) (i : Fin d) : Site d :=
  if i = k then U.siteReflect k x-unit i else U.siteReflect k x

@[simp] theorem edgeReflectBase_involutive (x : Site d) (i : Fin d) :
    U.edgeReflectBase k (U.edgeReflectBase k x i) i = x := by
  by_cases hi : i=k
  · simp only [edgeReflectBase,if_pos hi,siteReflect_sub_unit,siteReflect_siteReflect,add_sub_cancel_right]
  · simp [edgeReflectBase,hi]

def edgeReflectIndex : Site d × Fin d ≃ Site d × Fin d where
  toFun e := (U.edgeReflectBase k e.1 e.2,e.2)
  invFun e := (U.edgeReflectBase k e.1 e.2,e.2)
  left_inv e := by ext <;> simp
  right_inv e := by ext <;> simp

/-- Pull back edge fields, changing the sign of the edges in the reflected direction. -/
noncomputable def edgeReflect : EdgeField d ≃ₗ[ℝ] EdgeField d where
  toFun F x i := if i=k then -F (U.edgeReflectBase k x i) i else F (U.edgeReflectBase k x i) i
  invFun F x i := if i=k then -F (U.edgeReflectBase k x i) i else F (U.edgeReflectBase k x i) i
  left_inv F := by
    funext x i
    by_cases h : i=k <;> simp [h]
  right_inv F := by
    funext x i
    by_cases h : i=k <;> simp [h]
  map_add' F G := by
    funext x i
    by_cases h : i=k <;> simp [h, add_comm]
  map_smul' r F := by
    funext x i
    by_cases h : i=k <;> simp [h]

@[simp] theorem edgeReflect_edgeReflect (F : EdgeField d) :
    U.edgeReflect k (U.edgeReflect k F) = F := (U.edgeReflect k).left_inv F

theorem edgeReflect_grad (f : Site d → ℝ) :
    U.edgeReflect k (grad f) = grad (f ∘ U.siteReflect k) := by
  funext x i
  change (if i=k then -grad f (U.edgeReflectBase k x i) i else grad f (U.edgeReflectBase k x i) i) =
    f (U.siteReflect k (x+unit i)) - f (U.siteReflect k x)
  by_cases hi : i=k
  · simp only [if_pos hi,edgeReflectBase,grad,sub_add_cancel,siteReflect_add_unit]
    ring
  · simp [if_neg hi,edgeReflectBase,grad,siteReflect_add_unit]

theorem mem_vertices_siteReflect_iff (x : Site d) :
    U.siteReflect k x ∈ U.vertices ↔ x ∈ U.vertices := by
  rw [mem_vertices,mem_vertices]
  constructor <;> intro h j
  · by_cases hj : j=k
    · subst j; have hh := h k; simp at hh; omega
    · simpa [U.siteReflect_apply_of_ne k hj] using h j
  · by_cases hj : j=k
    · subst j; simp; have hh := h k; omega
    · simpa [U.siteReflect_apply_of_ne k hj] using h j

theorem mem_interior_siteReflect_iff (x : Site d) :
    U.siteReflect k x ∈ U.interior ↔ x ∈ U.interior := by
  rw [mem_interior,mem_interior]
  constructor <;> intro h j
  · by_cases hj : j=k
    · subst j; have hh := h k; simp at hh; omega
    · simpa [U.siteReflect_apply_of_ne k hj] using h j
  · by_cases hj : j=k
    · subst j; simp; have hh := h k; omega
    · simpa [U.siteReflect_apply_of_ne k hj] using h j

theorem mem_edges_edgeReflectIndex_iff (x : Site d) (i : Fin d) :
    (U.edgeReflectBase k x i,i) ∈ U.edges ↔ (x,i) ∈ U.edges := by
  rw [mem_edges,mem_edges]
  by_cases hi : i=k
  · simp only [edgeReflectBase,if_pos hi,sub_add_cancel]
    rw [← show U.siteReflect k (x+unit i) = U.siteReflect k x-unit i by simp [siteReflect_add_unit,hi]]
    rw [U.mem_vertices_siteReflect_iff,U.mem_vertices_siteReflect_iff,and_comm]
  · simp only [edgeReflectBase,if_neg hi]
    rw [← show U.siteReflect k (x+unit i) = U.siteReflect k x+unit i by simp [siteReflect_add_unit,hi]]
    rw [U.mem_vertices_siteReflect_iff,U.mem_vertices_siteReflect_iff]

theorem faceWeight_siteReflect (x : Site d) (j : Fin d) :
    U.faceWeight (U.siteReflect k x) j = U.faceWeight x j := by
  by_cases hj : j=k
  · subst j; unfold faceWeight
    have h : U.siteReflect k x k = U.corner k ∨ U.siteReflect k x k = U.corner k+U.size k ↔
        x k = U.corner k ∨ x k = U.corner k+U.size k := by simp; omega
    rw [if_congr h rfl rfl]
  · simp [faceWeight,U.siteReflect_apply_of_ne k hj]

theorem vertexWeight_siteReflect (x : Site d) :
    U.vertexWeight (U.siteReflect k x) = U.vertexWeight x := by
  unfold vertexWeight
  exact Finset.prod_congr rfl fun i _ => U.faceWeight_siteReflect k x i

theorem edgeWeight_edgeReflectBase (x : Site d) (i : Fin d) :
    U.edgeWeight (U.edgeReflectBase k x i) i = U.edgeWeight x i := by
  unfold edgeWeight
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := by simpa using hj
  have he : U.edgeReflectBase k x i j = U.siteReflect k x j := by
    by_cases hi : i=k
    · subst i; simp [edgeReflectBase,unit_of_ne hji]
    · simp [edgeReflectBase,hi]
  unfold faceWeight
  rw [he]
  exact U.faceWeight_siteReflect k x j

theorem inner_siteReflect (f g : Site d → ℝ) :
    U.inner (f ∘ U.siteReflect k) (g ∘ U.siteReflect k) = U.inner f g := by
  unfold inner
  congr 1
  apply Finset.sum_equiv (U.siteReflect k)
  · intro x
    exact (U.mem_vertices_siteReflect_iff k x).symm
  · intro x _
    simp only [Function.comp_apply]
    rw [U.vertexWeight_siteReflect]

theorem edgeInner_edgeReflect (F G : EdgeField d) :
    U.edgeInner (U.edgeReflect k F) (U.edgeReflect k G) = U.edgeInner F G := by
  unfold edgeInner
  congr 1
  apply Finset.sum_equiv (U.edgeReflectIndex k)
  · rintro ⟨x,i⟩
    exact (U.mem_edges_edgeReflectIndex_iff k x i).symm
  · rintro ⟨x,i⟩ _
    change U.edgeWeight x i *
      (if i=k then -F (U.edgeReflectBase k x i) i else F (U.edgeReflectBase k x i) i) *
      (if i=k then -G (U.edgeReflectBase k x i) i else G (U.edgeReflectBase k x i) i) =
      U.edgeWeight (U.edgeReflectBase k x i) i * F (U.edgeReflectBase k x i) i * G (U.edgeReflectBase k x i) i
    rw [U.edgeWeight_edgeReflectBase]
    by_cases hi : i=k <;> simp [hi]

theorem zeroBoundary_comp_siteReflect {u : Site d → ℝ} (hu : u ∈ U.zeroBoundary) :
    u ∘ U.siteReflect k ∈ U.zeroBoundary := by
  intro x hx
  exact hu _ (fun h => hx ((U.mem_interior_siteReflect_iff k x).1 h))

theorem potZero_edgeReflect_iff (F : EdgeField d) :
    F ∈ U.potZero ↔ U.edgeReflect k F ∈ U.potZero := by
  have h (G : EdgeField d) (hG : G ∈ U.potZero) : U.edgeReflect k G ∈ U.potZero := by
    obtain ⟨u,hu,rfl⟩ := U.mem_potZero.1 hG
    rw [U.edgeReflect_grad]
    exact U.grad_mem_potZero (U.zeroBoundary_comp_siteReflect k hu)
  exact ⟨h F,fun hf => by simpa using h _ hf⟩

theorem solZero_edgeReflect_iff (F : EdgeField d) :
    F ∈ U.solZero ↔ U.edgeReflect k F ∈ U.solZero := by
  have h (G : EdgeField d) (hG : G ∈ U.solZero) : U.edgeReflect k G ∈ U.solZero := by
    refine ⟨?_,?_⟩
    · intro x i hx
      have h0 := hG.1 (U.edgeReflectBase k x i) i (fun h => hx ((U.mem_edges_edgeReflectIndex_iff k x i).1 h))
      change (if i=k then -G (U.edgeReflectBase k x i) i else G (U.edgeReflectBase k x i) i) = 0
      simp [h0]
    · intro f
      have he : U.edgeReflect k (grad (f ∘ U.siteReflect k)) = grad f := by
        rw [U.edgeReflect_grad]
        congr 1
        funext x
        simp [Function.comp_apply]
      rw [← he,U.edgeInner_edgeReflect]
      exact hG.2 _
  exact ⟨h F,fun hf => by simpa using h _ hf⟩

/-- Reflection covariance of the pure-flux variational problem: only the
transformation of the drift is needed, not a specific stream representative. -/
theorem coarseForm_pure_flux_eq_of_reflect_drift (ν : ℝ)
    (κ κ' : Site d → Fin d → Fin d → ℝ)
    (hk : ∀ x i j, κ x i j = -κ x j i)
    (hk' : ∀ x i j, κ' x i j = -κ' x j i)
    (v v' : Site d → Fin d → ℝ)
    (hv : ∀ x i, v (x+unit i) i = v x i)
    (hv' : ∀ x i, v' (x+unit i) i = v' x i)
    (hd : ∀ x i, (∑ j, (κ x i j-κ (x-unit j) i j)) = -4*v x i)
    (hd' : ∀ x i, (∑ j, (κ' x i j-κ' (x-unit j) i j)) = -4*v' x i)
    (hreflect : ∀ x i, v' x i = if i=k then -v (U.siteReflect k x) i else v (U.siteReflect k x) i)
    (q : Fin d → ℝ) :
    U.coarseForm (fun _ _ => ν) κ 0 q =
      U.coarseForm (fun _ _ => ν) κ' 0 (fun i => if i=k then -q i else q i) := by
  have hq : U.edgeReflect k (constField q) =
      constField (fun i => if i=k then -q i else q i) := rfl
  refine U.coarseForm_pure_flux_eq_of_edge_change ν κ κ' (U.edgeReflect k) q _
    (U.edgeInner_edgeReflect k) (U.potZero_edgeReflect_iff k)
    (U.solZero_edgeReflect_iff k) hq ?_
  intro F hF
  obtain ⟨u,hu,rfl⟩ := U.mem_potZero.1 hF
  let E := U.edgeReflect k
  have hdiv (x : Site d) (hx : x ∈ U.interior) (f : Site d → ℝ) :
      U.adjDiv (U.streamOp κ' (grad (f ∘ U.siteReflect k))) x =
      U.adjDiv (U.streamOp κ (grad f)) (U.siteReflect k x) := by
    have h := U.adjDiv_alpha_interior ((U.mem_interior_siteReflect_iff k x).2 hx)
      κ hk v hv hd 0 f
    have h' := U.adjDiv_alpha_interior hx κ' hk' v' hv' hd' 0 (f ∘ U.siteReflect k)
    simp only [zero_smul,zero_add,zero_div,zero_mul,Function.comp_apply] at h h'
    have hh : (∑ i, v' x i * (f (U.siteReflect k (x+unit i))-f (U.siteReflect k (x-unit i)))) =
      ∑ i, v (U.siteReflect k x) i * (f (U.siteReflect k x+unit i)-f (U.siteReflect k x-unit i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hreflect x i,U.siteReflect_add_unit,U.siteReflect_sub_unit]
      by_cases hi : i=k
      · simp [hi]; ring
      · simp [hi]
    rw [hh] at h'
    linarith
  have hpair (f : Site d → ℝ) :
      U.edgeInner (E (grad u)) (U.streamOp κ' (E (grad f))) =
      U.edgeInner (grad u) (U.streamOp κ (grad f)) := by
    change U.edgeInner (U.edgeReflect k (grad u)) (U.streamOp κ' (U.edgeReflect k (grad f))) = _
    rw [U.edgeReflect_grad,U.edgeReflect_grad,U.edgeInner_grad,U.edgeInner_grad,
      ← U.inner_siteReflect k u (U.adjDiv (U.streamOp κ (grad f)))]
    unfold inner
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ U.interior
    · rw [hdiv x hx f]
      rfl
    · have hn : U.siteReflect k x ∉ U.interior := fun h => hx ((U.mem_interior_siteReflect_iff k x).1 h)
      simp [Function.comp_apply,hu _ hn]
  refine ⟨U.edgeSupported.sub_mem (U.streamOp_mem_edgeSupported κ' _) ?_,?_⟩
  · intro x i hx
    have h0 := U.streamOp_mem_edgeSupported κ (grad u) (U.edgeReflectBase k x i) i
      (fun h => hx ((U.mem_edges_edgeReflectIndex_iff k x i).1 h))
    change (if i=k then -U.streamOp κ (grad u) (U.edgeReflectBase k x i) i else
      U.streamOp κ (grad u) (U.edgeReflectBase k x i) i) = 0
    simp [h0]
  · intro f
    have he : E (grad (f ∘ U.siteReflect k)) = grad f := by
      dsimp [E]; rw [U.edgeReflect_grad]
      congr 1
      funext x
      simp [Function.comp_apply]
    let g := f ∘ U.siteReflect k
    have hsk (m : Site d → Fin d → Fin d → ℝ) (A B : Site d → Fin d → ℝ) :
        U.edgeInner (U.streamOp m A) B = -U.edgeInner A (U.streamOp m B) := by
      rw [U.edgeInner_comm (U.streamOp m A),U.edgeInner_streamOp,U.streamForm_skew m B A,← U.edgeInner_streamOp]
    change U.edgeInner (U.streamOp κ' (E (grad u)) - E (U.streamOp κ (grad u))) (grad f) = 0
    rw [← he,U.edgeInner_sub_left,hsk κ' (E (grad u)) (E (grad g))]
    change -U.edgeInner (E (grad u)) (U.streamOp κ' (E (grad g))) -
      U.edgeInner (E (U.streamOp κ (grad u))) (E (grad g)) = 0
    rw [U.edgeInner_edgeReflect k,hsk κ (grad u) (grad g),hpair g]
    ring

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

theorem skew_operator_mem_solZero
    (L : (Site d → Fin d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ))
    (hsupp : ∀ F, L F ∈ U.edgeSupported)
    (hskew : ∀ F G, U.edgeInner (L F) G = -U.edgeInner F (L G))
    (hdiv : ∀ f x, x ∈ U.interior → U.adjDiv (L (grad f)) x = 0)
    {F : Site d → Fin d → ℝ} (hF : F ∈ U.potZero) :
    L F ∈ U.solZero := by
  obtain ⟨u,hu,rfl⟩ := U.mem_potZero.1 hF
  rw [U.mem_solZero]
  refine ⟨hsupp _,fun f => ?_⟩
  rw [hskew,U.edgeInner_comm (grad u), U.edgeInner_grad_eq_zero_of_adjDiv_interior (hdiv f) hu, neg_zero]

/-- The pure-flux variational form for an arbitrary linear stream operator on the cell. -/
noncomputable def coarseOperatorFluxForm
    (σ : Site d → Fin d → ℝ)
    (K : (Site d → Fin d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ)) (q : Fin d → ℝ) : ℝ :=
  sInf {e : ℝ | ∃ z : EdgePair d, U.IsAdmissible 0 q z ∧
    U.edgeInner z.1 (mulHom σ z.1) +
      U.edgeInner (z.2-K z.1) (mulHom (fun x i => (σ x i)⁻¹) (z.2-K z.1)) = e}

theorem coarseOperatorFluxForm_streamHom
    (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ) (q : Fin d → ℝ) :
    U.coarseOperatorFluxForm σ (U.streamHom κ) q = U.coarseForm σ κ 0 q := rfl

theorem coarseOperatorFluxForm_add_eq
    (σ : Site d → Fin d → ℝ)
    (K L : (Site d → Fin d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ))
    (hL : ∀ F ∈ U.potZero,L F ∈ U.solZero) (q : Fin d → ℝ) :
    U.coarseOperatorFluxForm σ K q = U.coarseOperatorFluxForm σ (K+L) q := by
  unfold coarseOperatorFluxForm
  congr 1
  ext e
  change (∃ z : EdgePair d, U.IsAdmissible 0 q z ∧ _) ↔
    (∃ z : EdgePair d, U.IsAdmissible 0 q z ∧ _)
  have hc : (constField (0 : Fin d → ℝ) : Site d → Fin d → ℝ) = 0 := by
    funext x i
    simp [constField]
  have hadm (z : EdgePair d) (hz : U.IsAdmissible 0 q z) : z.1∈U.potZero := by
    simpa only [hc,sub_zero] using hz.1
  constructor
  · rintro ⟨z,hz,he⟩
    refine ⟨(z.1,z.2+L z.1),⟨hz.1,?_⟩,?_⟩
    · change z.2+L z.1-constField q ∈ U.solZero
      rw [show z.2+L z.1-constField q=(z.2-constField q)+L z.1 by abel]
      exact U.solZero.add_mem hz.2 (hL _ (hadm z hz))
    · change U.edgeInner z.1 (mulHom σ z.1) + U.edgeInner (z.2+L z.1-(K+L) z.1)
        (mulHom (fun x i => (σ x i)⁻¹) (z.2+L z.1-(K+L) z.1)) = e
      rw [show z.2+L z.1-(K+L) z.1=z.2-K z.1 by rw [LinearMap.add_apply]; abel]
      exact he
  · rintro ⟨z,hz,he⟩
    refine ⟨(z.1,z.2-L z.1),⟨hz.1,?_⟩,?_⟩
    · change z.2-L z.1-constField q ∈ U.solZero
      rw [show z.2-L z.1-constField q=(z.2-constField q)-L z.1 by abel]
      exact U.solZero.sub_mem hz.2 (hL _ (hadm z hz))
    · change U.edgeInner z.1 (mulHom σ z.1) + U.edgeInner (z.2-L z.1-K z.1)
        (mulHom (fun x i => (σ x i)⁻¹) (z.2-L z.1-K z.1)) = e
      rw [show z.2-L z.1-K z.1=z.2-(K+L) z.1 by rw [LinearMap.add_apply]; abel]
      exact he

/-- Lemma 2.2: the pure-flux form, and therefore its polarized matrix, is unchanged. -/
theorem coarseOperatorFluxForm_invariance
    (σ : Site d → Fin d → ℝ)
    (K L : (Site d → Fin d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ))
    (hsupp : ∀ F, L F ∈ U.edgeSupported)
    (hskew : ∀ F G, U.edgeInner (L F) G = -U.edgeInner F (L G))
    (hdiv : ∀ f x, x ∈ U.interior → U.adjDiv (L (grad f)) x = 0) :
    (∀ F ∈ U.potZero, L F ∈ U.solZero) ∧
      (∀ q, U.coarseOperatorFluxForm σ K q = U.coarseOperatorFluxForm σ (K+L) q) := by
  let hm := fun F hF => U.skew_operator_mem_solZero L hsupp hskew hdiv (F:=F) hF
  exact ⟨hm, U.coarseOperatorFluxForm_add_eq σ K L hm⟩

end OrientedLines.Discrete.Box
