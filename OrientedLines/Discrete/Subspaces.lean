module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import OrientedLines.Discrete.Box

/-!
# The potential and solenoidal subspaces of a cell

The two subspaces of Section 2.3 of the manuscript,

`L²_pot,0(U) = {∇u : u|_∂U = 0}`,  `L²_sol,0(U) = {γ : ⟨γ, ∇f⟩_U = 0 for every f}`,

over which the energy of `(energy)` is minimised.

A potential on the cell vanishing on `∂U` is extended by zero off the cell, exactly as in
the proof of the gluing proposition, so here it is a function on `Site d` supported in
`U.interior`; an edge field on the cell is one supported on `U.edges`. Both subspaces are
therefore finite-dimensional, which is what the variational problem needs.

## Main results

* `OrientedLines.Discrete.Box.mem_solZero_iff_adjDiv`: the display `(adjoint)` turns the
  solenoidal condition into `∇^*γ = 0` on the cell.
* `OrientedLines.Discrete.Box.edgeMean_eq_zero_of_mem_potZero` and
  `OrientedLines.Discrete.Box.edgeMean_eq_zero_of_mem_solZero`: both subspaces have mean
  zero — the first by summing along lines, the second by testing against `f(x) = x_i`.
* `OrientedLines.Discrete.Box.edgeInner_eq_zero_of_mem_potZero_of_mem_solZero`: the two
  subspaces are orthogonal for the weighted edge inner product.
* `OrientedLines.Discrete.Box.instFiniteDimensionalPotZero` and
  `OrientedLines.Discrete.Box.instFiniteDimensionalSolZero`: both are finite-dimensional.
-/

@[expose] public section

open Finset

namespace OrientedLines.Discrete

variable {d : ℕ}

/-- the discrete gradient as a linear map -/
def gradHom : (Site d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ) where
  toFun := grad
  map_add' f g := by funext x i; simp only [grad, Pi.add_apply]; ring
  map_smul' c f := by
    funext x i
    simp only [grad, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem gradHom_apply (f : Site d → ℝ) : gradHom f = grad f := rfl

namespace Box

variable (U : Box d)

/-! ### Bilinearity of the weighted edge inner product -/

theorem edgeInner_add_left (F G Q : Site d → Fin d → ℝ) :
    U.edgeInner (F + G) Q = U.edgeInner F Q + U.edgeInner G Q := by
  unfold edgeInner
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by simp only [Pi.add_apply]; ring

theorem edgeInner_smul_left (c : ℝ) (F Q : Site d → Fin d → ℝ) :
    U.edgeInner (c • F) Q = c * U.edgeInner F Q := by
  unfold edgeInner
  rw [← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem edgeInner_zero_left (Q : Site d → Fin d → ℝ) : U.edgeInner 0 Q = 0 := by
  unfold edgeInner; simp

theorem edgeInner_add_right (F Q Q' : Site d → Fin d → ℝ) :
    U.edgeInner F (Q + Q') = U.edgeInner F Q + U.edgeInner F Q' := by
  rw [U.edgeInner_comm, U.edgeInner_add_left, U.edgeInner_comm Q, U.edgeInner_comm Q']

theorem edgeInner_smul_right (c : ℝ) (F Q : Site d → Fin d → ℝ) :
    U.edgeInner F (c • Q) = c * U.edgeInner F Q := by
  rw [U.edgeInner_comm, U.edgeInner_smul_left, U.edgeInner_comm Q]

/-- the weighted edge inner product as a bilinear map -/
noncomputable def edgeInnerBil :
    (Site d → Fin d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun F :=
    { toFun := fun Q => U.edgeInner F Q
      map_add' := U.edgeInner_add_right F
      map_smul' := fun c Q => U.edgeInner_smul_right c F Q }
  map_add' F F' := by
    ext Q
    exact U.edgeInner_add_left F F' Q
  map_smul' c F := by
    ext Q
    exact U.edgeInner_smul_left c F Q

@[simp] theorem edgeInnerBil_apply (F Q : Site d → Fin d → ℝ) :
    U.edgeInnerBil F Q = U.edgeInner F Q := rfl

/-! ### Interior and boundary -/

theorem notMem_interior_of_mem_boundary {x : Site d} (hx : x ∈ U.boundary) :
    x ∉ U.interior := by
  classical
  rw [boundary, Finset.mem_filter] at hx
  obtain ⟨i, hi⟩ := hx.2
  intro hmem
  have h := U.mem_interior.1 hmem i
  rcases hi with hi | hi <;> omega

/-- an interior vertex and its upper neighbour are both vertices, so they span an edge -/
theorem interior_subset_vertices : U.interior ⊆ U.vertices := by
  intro x hx
  exact U.mem_vertices.2 fun j => ⟨(U.mem_interior.1 hx j).1.le, (U.mem_interior.1 hx j).2.le⟩

theorem mem_edges_of_mem_interior {x : Site d} (hx : x ∈ U.interior) (i : Fin d) :
    (x, i) ∈ U.edges :=
  U.mem_edges.2 ⟨U.interior_subset_vertices hx, U.add_unit_mem_vertices hx i⟩

/-- if the upper endpoint of a possible edge is an interior vertex, the edge is in the cell -/
theorem mem_edges_of_add_unit_mem_interior {x : Site d} {i : Fin d}
    (hx : x + unit i ∈ U.interior) : (x, i) ∈ U.edges := by
  have hv : x ∈ U.vertices := by
    refine U.mem_vertices.2 fun j => ?_
    have h := U.mem_interior.1 hx j
    simp only [Pi.add_apply] at h
    rcases eq_or_ne j i with rfl | hji
    · rw [unit_self] at h; omega
    · rw [unit_of_ne hji] at h; omega
  exact U.mem_edges.2 ⟨hv, U.interior_subset_vertices hx⟩

/-! ### The two subspaces -/

/-- `{u : u|_∂U = 0}`, the potentials of the cell vanishing on its boundary, extended by
zero off the cell: the functions supported in `U.interior`. -/
def zeroBoundary : Submodule ℝ (Site d → ℝ) where
  carrier := {u | ∀ x ∉ U.interior, u x = 0}
  add_mem' hu hv := fun x hx => by simp [hu x hx, hv x hx]
  zero_mem' := fun _ _ => rfl
  smul_mem' c _ hu := fun x hx => by simp [hu x hx]

theorem mem_zeroBoundary {u : Site d → ℝ} :
    u ∈ U.zeroBoundary ↔ ∀ x ∉ U.interior, u x = 0 := Iff.rfl

theorem eq_zero_of_mem_boundary {u : Site d → ℝ} (hu : u ∈ U.zeroBoundary) {x : Site d}
    (hx : x ∈ U.boundary) : u x = 0 :=
  hu x (U.notMem_interior_of_mem_boundary hx)

/-- the edge fields of the cell, extended by zero: those supported on `U.edges` -/
def edgeSupported : Submodule ℝ (Site d → Fin d → ℝ) where
  carrier := {G | ∀ x i, (x, i) ∉ U.edges → G x i = 0}
  add_mem' hF hG := fun x i hx => by simp [hF x i hx, hG x i hx]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' c _ hF := fun x i hx => by simp [hF x i hx]

theorem mem_edgeSupported {G : Site d → Fin d → ℝ} :
    G ∈ U.edgeSupported ↔ ∀ x i, (x, i) ∉ U.edges → G x i = 0 := Iff.rfl

theorem grad_mem_edgeSupported {u : Site d → ℝ} (hu : u ∈ U.zeroBoundary) :
    grad u ∈ U.edgeSupported := by
  intro x i hx
  have h1 : x ∉ U.interior := fun h => hx (U.mem_edges_of_mem_interior h i)
  have h2 : x + unit i ∉ U.interior := fun h => hx (U.mem_edges_of_add_unit_mem_interior h)
  simp [grad, hu x h1, hu _ h2]

/-- `L²_pot,0(U) = {∇u : u|_∂U = 0}` -/
def potZero : Submodule ℝ (Site d → Fin d → ℝ) := U.zeroBoundary.map gradHom

theorem mem_potZero {F : Site d → Fin d → ℝ} :
    F ∈ U.potZero ↔ ∃ u ∈ U.zeroBoundary, grad u = F := Iff.rfl

theorem grad_mem_potZero {u : Site d → ℝ} (hu : u ∈ U.zeroBoundary) : grad u ∈ U.potZero :=
  ⟨u, hu, rfl⟩

theorem potZero_le_edgeSupported : U.potZero ≤ U.edgeSupported := by
  rintro _ ⟨u, hu, rfl⟩
  exact U.grad_mem_edgeSupported hu

/-- `L²_sol,0(U) = {γ : ⟨γ, ∇f⟩_U = 0 for every f}`, for edge fields of the cell -/
def solZero : Submodule ℝ (Site d → Fin d → ℝ) where
  carrier := {G | G ∈ U.edgeSupported ∧ ∀ f : Site d → ℝ, U.edgeInner G (grad f) = 0}
  add_mem' hF hG :=
    ⟨U.edgeSupported.add_mem hF.1 hG.1, fun f => by
      rw [U.edgeInner_add_left, hF.2 f, hG.2 f, add_zero]⟩
  zero_mem' := ⟨U.edgeSupported.zero_mem, fun f => U.edgeInner_zero_left _⟩
  smul_mem' c _ hG :=
    ⟨U.edgeSupported.smul_mem c hG.1, fun f => by rw [U.edgeInner_smul_left, hG.2 f, mul_zero]⟩

theorem mem_solZero {G : Site d → Fin d → ℝ} :
    G ∈ U.solZero ↔ G ∈ U.edgeSupported ∧ ∀ f : Site d → ℝ, U.edgeInner G (grad f) = 0 :=
  Iff.rfl

theorem solZero_le_edgeSupported : U.solZero ≤ U.edgeSupported := fun _ hG => hG.1

/-- **the solenoidal fields are those the weighted adjoint annihilates**: the manuscript's
`L²_sol,0(U) = {γ : ∇^*γ = 0 on U}`, from the display `(adjoint)`. -/
theorem mem_solZero_iff_adjDiv (hU : 0 < U.volume) {G : Site d → Fin d → ℝ} :
    G ∈ U.solZero ↔ G ∈ U.edgeSupported ∧ ∀ x ∈ U.vertices, U.adjDiv G x = 0 := by
  rw [mem_solZero, and_congr_right_iff]
  exact fun _ => U.forall_edgeInner_grad_eq_zero_iff hU G

/-- testing against the potentials that vanish on the boundary gives the divergence on the
interior only -/
theorem adjDiv_eq_zero_of_forall_zeroBoundary (hU : 0 < U.volume) {G : Site d → Fin d → ℝ}
    (h : ∀ f ∈ U.zeroBoundary, U.edgeInner G (grad f) = 0) {x : Site d}
    (hx : x ∈ U.interior) : U.adjDiv G x = 0 := by
  classical
  have hvol : ((U.volume : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hU)
  have hmem : (fun z : Site d => if z = x then (1 : ℝ) else 0) ∈ U.zeroBoundary := by
    intro y hy
    refine if_neg fun hyx => hy ?_
    rw [hyx]
    exact hx
  have hf := h _ hmem
  rw [U.edgeInner_comm, U.edgeInner_grad] at hf
  unfold Box.inner at hf
  rw [div_eq_zero_iff] at hf
  have hsum := hf.resolve_right hvol
  rw [Finset.sum_eq_single x] at hsum
  · have h2 : U.vertexWeight x * U.adjDiv G x = 0 := by simpa using hsum
    exact (mul_eq_zero.1 h2).resolve_left (U.vertexWeight_ne_zero x)
  · intro y _ hyx
    simp [hyx]
  · intro hxv
    exact absurd (U.interior_subset_vertices hx) hxv

/-! ### Both subspaces have mean zero -/

theorem edgeMean_eq_zero_of_mem_potZero {F : Site d → Fin d → ℝ} (hF : F ∈ U.potZero)
    (i : Fin d) : U.edgeMean F i = 0 := by
  obtain ⟨u, hu, rfl⟩ := hF
  exact U.edgeMean_grad_eq_zero (fun x hx => U.eq_zero_of_mem_boundary hu hx) i

/-- testing against `f(x) = x_i` turns the solenoidal condition into `⟨γ⟩_U = 0` -/
theorem edgeMean_eq_zero_of_mem_solZero {G : Site d → Fin d → ℝ} (hG : G ∈ U.solZero)
    (i : Fin d) : U.edgeMean G i = 0 := by
  classical
  have hgrad : grad (fun x : Site d => (x i : ℝ)) = fun x j => if j = i then 1 else 0 := by
    funext x j
    rcases eq_or_ne j i with rfl | hji
    · simp [grad, unit_self]
    · simp [grad, unit_of_ne hji.symm, hji]
  have h := hG.2 (fun x : Site d => (x i : ℝ))
  rw [hgrad] at h
  unfold edgeInner at h
  rw [U.sum_edges (fun x j => U.edgeWeight x j * G x j * if j = i then 1 else 0)] at h
  rw [Finset.sum_eq_single i] at h
  · unfold edgeMean
    rw [← h]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by simp
  · exact fun j _ hj => by simp [hj]
  · exact fun h => absurd (Finset.mem_univ i) h

/-! ### Orthogonality -/

/-- the potential and solenoidal subspaces are orthogonal -/
theorem edgeInner_eq_zero_of_mem_potZero_of_mem_solZero {F G : Site d → Fin d → ℝ}
    (hF : F ∈ U.potZero) (hG : G ∈ U.solZero) : U.edgeInner F G = 0 := by
  obtain ⟨u, _, rfl⟩ := hF
  rw [U.edgeInner_comm]
  exact hG.2 u

/-! ### Finite dimensionality -/

/-- the restriction of an edge field to the edges of the cell, as a linear map -/
noncomputable def edgeRestrict :
    (Site d → Fin d → ℝ) →ₗ[ℝ] (U.edges → ℝ) where
  toFun G := fun p => G p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective_edgeRestrict_edgeSupported :
    Function.Injective (U.edgeRestrict.domRestrict U.edgeSupported) := by
  intro F G hFG
  have h : ∀ x i, (F : Site d → Fin d → ℝ) x i = (G : Site d → Fin d → ℝ) x i := by
    intro x i
    by_cases hx : (x, i) ∈ U.edges
    · exact congrFun hFG ⟨(x, i), hx⟩
    · rw [F.2 x i hx, G.2 x i hx]
  exact Subtype.ext (funext fun x => funext fun i => h x i)

instance instFiniteDimensionalEdgeSupported : FiniteDimensional ℝ U.edgeSupported :=
  FiniteDimensional.of_injective _ U.injective_edgeRestrict_edgeSupported

instance instFiniteDimensionalPotZero : FiniteDimensional ℝ U.potZero :=
  FiniteDimensional.of_injective
    (Submodule.inclusion U.potZero_le_edgeSupported) (Submodule.inclusion_injective _)

instance instFiniteDimensionalSolZero : FiniteDimensional ℝ U.solZero :=
  FiniteDimensional.of_injective
    (Submodule.inclusion U.solZero_le_edgeSupported) (Submodule.inclusion_injective _)

end Box

end OrientedLines.Discrete
