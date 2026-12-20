module

public import OrientedLines.Discrete.StreamGauge
public import OrientedLines.Discrete.FreeDirection

/-!
# Symmetry of the pure-flux variational problem

A change of stream preserving the divergence on gradients in the interior
preserves the pure-flux minimum. The skew symmetry makes the difference
orthogonal to all gradients. An axis permutation preserves the weighted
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
