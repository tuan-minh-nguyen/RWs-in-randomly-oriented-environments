module

public import OrientedLines.Analysis.QuadraticMin
public import OrientedLines.Discrete.Euler

/-!
# The potential of the residual

The display `(psi)` of the manuscript: at the minimiser of `(energy)`, the residual
`σ⁻¹(γ - κ_U F)` is the gradient of a potential on the cell, normalised by `⟨ψ⟩_U = 0`.

The Euler equation for the solenoidal variations says that the residual is orthogonal to
`L²_sol,0(U)`. On the edge fields of the cell, which form a finite-dimensional space, the
weighted edge inner product is positive definite and `L²_sol,0(U)` is by definition the
orthogonal complement of the gradients, so the double orthogonal complement identifies the
residual as a gradient. The mean of the potential is then subtracted.

## Main results

* `OrientedLines.Discrete.Box.orthog_solSub`: `L²_sol,0(U)^⊥ = {∇f}` on the edge fields of
  the cell.
* `OrientedLines.Discrete.Box.exists_grad_eq_residual`: the display `(psi)`.
-/

@[expose] public section

namespace OrientedLines.Discrete

namespace Box

variable {d : ℕ} (U : Box d)

/-! ### The edge fields of the cell -/

/-- an edge field restricted to the cell, extended by zero -/
noncomputable def restrictEdge : (Site d → Fin d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ) where
  toFun F := fun x i => if (x, i) ∈ U.edges then F x i else 0
  map_add' F G := by
    funext x i
    by_cases h : (x, i) ∈ U.edges <;> simp [h]
  map_smul' c F := by
    funext x i
    by_cases h : (x, i) ∈ U.edges <;> simp [h]

theorem restrictEdge_apply (F : Site d → Fin d → ℝ) (x : Site d) (i : Fin d) :
    U.restrictEdge F x i = if (x, i) ∈ U.edges then F x i else 0 := rfl

theorem restrictEdge_mem (F : Site d → Fin d → ℝ) : U.restrictEdge F ∈ U.edgeSupported :=
  fun _ _ hx => if_neg hx

theorem edgeInner_restrictEdge (F G : Site d → Fin d → ℝ) :
    U.edgeInner F (U.restrictEdge G) = U.edgeInner F G := by
  unfold edgeInner
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  rw [restrictEdge_apply, if_pos (by rw [Prod.mk.eta]; exact he)]

theorem edgeInner_restrictEdge_left (F G : Site d → Fin d → ℝ) :
    U.edgeInner (U.restrictEdge F) G = U.edgeInner F G := by
  unfold edgeInner
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  rw [restrictEdge_apply, if_pos (by rw [Prod.mk.eta]; exact he)]

/-- the weighted edge inner product on the edge fields of the cell -/
noncomputable def suppBil : U.edgeSupported →ₗ[ℝ] U.edgeSupported →ₗ[ℝ] ℝ :=
  U.edgeInnerBil.compl₁₂ U.edgeSupported.subtype U.edgeSupported.subtype

theorem suppBil_apply (F G : U.edgeSupported) :
    U.suppBil F G = U.edgeInner (F : Site d → Fin d → ℝ) (G : Site d → Fin d → ℝ) := rfl

theorem suppBil_comm (F G : U.edgeSupported) : U.suppBil F G = U.suppBil G F :=
  U.edgeInner_comm _ _

theorem suppBil_pos (hU : 0 < U.volume) (F : U.edgeSupported) (hF : F ≠ 0) :
    0 < U.suppBil F F := by
  have hvol : ((U.volume : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hU)
  have hnonneg : 0 ≤ U.suppBil F F := by
    rw [suppBil_apply, edgeInner]
    refine div_nonneg (Finset.sum_nonneg fun e _ => ?_) (Nat.cast_nonneg _)
    have h : U.edgeWeight e.1 e.2 * (F : Site d → Fin d → ℝ) e.1 e.2 *
        (F : Site d → Fin d → ℝ) e.1 e.2
        = U.edgeWeight e.1 e.2 * ((F : Site d → Fin d → ℝ) e.1 e.2) ^ 2 := by ring
    rw [h]
    exact mul_nonneg (U.edgeWeight_pos e.1 e.2).le (sq_nonneg _)
  rcases lt_or_eq_of_le hnonneg with h | h
  · exact h
  exfalso
  refine hF (Subtype.ext (funext fun x => funext fun i => ?_))
  by_cases hx : (x, i) ∈ U.edges
  · have hsum : ∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * (F : Site d → Fin d → ℝ) e.1 e.2 *
        (F : Site d → Fin d → ℝ) e.1 e.2 = 0 := by
      have := h.symm
      rw [suppBil_apply, edgeInner, div_eq_zero_iff] at this
      exact this.resolve_right hvol
    have hterm : ∀ e ∈ U.edges, 0 ≤ U.edgeWeight e.1 e.2 *
        (F : Site d → Fin d → ℝ) e.1 e.2 * (F : Site d → Fin d → ℝ) e.1 e.2 := by
      intro e _
      have h' : U.edgeWeight e.1 e.2 * (F : Site d → Fin d → ℝ) e.1 e.2 *
          (F : Site d → Fin d → ℝ) e.1 e.2
          = U.edgeWeight e.1 e.2 * ((F : Site d → Fin d → ℝ) e.1 e.2) ^ 2 := by ring
      rw [h']
      exact mul_nonneg (U.edgeWeight_pos e.1 e.2).le (sq_nonneg _)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum (x, i) hx
    have hsq : U.edgeWeight x i * ((F : Site d → Fin d → ℝ) x i) ^ 2 = 0 := by
      rw [← hzero]; ring
    have := (mul_eq_zero.1 hsq).resolve_left (ne_of_gt (U.edgeWeight_pos x i))
    simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  · exact F.2 x i hx

/-! ### The gradients and the solenoidal fields -/

/-- the gradients, as edge fields of the cell -/
noncomputable def gradSupp : (Site d → ℝ) →ₗ[ℝ] U.edgeSupported :=
  LinearMap.codRestrict U.edgeSupported (U.restrictEdge.comp gradHom)
    (fun _ => U.restrictEdge_mem _)

/-- `{∇f}`, as a subspace of the edge fields of the cell -/
noncomputable def gradSub : Submodule ℝ U.edgeSupported := LinearMap.range U.gradSupp

/-- `L²_sol,0(U)`, as a subspace of the edge fields of the cell -/
noncomputable def solSub : Submodule ℝ U.edgeSupported :=
  U.solZero.comap U.edgeSupported.subtype

/-- the solenoidal fields are the orthogonal complement of the gradients -/
theorem solSub_eq_orthog : U.solSub = Analysis.orthog U.suppBil U.gradSub := by
  ext G
  constructor
  · rintro hG _ ⟨f, rfl⟩
    rw [suppBil_apply]
    have : ((U.gradSupp f : U.edgeSupported) : Site d → Fin d → ℝ)
        = U.restrictEdge (grad f) := rfl
    rw [this, U.edgeInner_restrictEdge]
    exact hG.2 f
  · intro hG
    refine ⟨G.2, fun f => ?_⟩
    have h := hG (U.gradSupp f) ⟨f, rfl⟩
    rw [suppBil_apply] at h
    have hg : ((U.gradSupp f : U.edgeSupported) : Site d → Fin d → ℝ)
        = U.restrictEdge (grad f) := rfl
    rw [hg, U.edgeInner_restrictEdge] at h
    exact h

/-- **`L²_sol,0(U)^⊥ = {∇f}`** on the edge fields of the cell -/
theorem orthog_solSub (hU : 0 < U.volume) :
    Analysis.orthog U.suppBil U.solSub = U.gradSub := by
  rw [U.solSub_eq_orthog]
  exact Analysis.orthog_orthog U.suppBil_comm (U.suppBil_pos hU) U.gradSub

/-- **`L²_pot,0(U)^⊥ = {F : ∇^*F = 0 in U°}`**, the second complement of Section 2.3 -/
theorem edgeInner_potZero_eq_zero_iff (hU : 0 < U.volume) (F : Site d → Fin d → ℝ) :
    (∀ G ∈ U.potZero, U.edgeInner F G = 0) ↔ ∀ x ∈ U.interior, U.adjDiv F x = 0 := by
  constructor
  · intro h x hx
    exact U.adjDiv_eq_zero_of_forall_zeroBoundary hU
      (fun f hf => h _ (U.grad_mem_potZero hf)) hx
  · rintro h _ ⟨u, hu, rfl⟩
    have hgrad : gradHom u = grad u := rfl
    rw [hgrad, U.edgeInner_comm, U.edgeInner_grad]
    unfold Box.inner
    rw [div_eq_zero_iff]
    refine Or.inl (Finset.sum_eq_zero fun x hx => ?_)
    by_cases hint : x ∈ U.interior
    · rw [h x hint, mul_zero]
    · rw [hu x hint, mul_zero, zero_mul]

/-! ### The display `(psi)` -/

/-- **the display `(psi)`**: at the minimiser, the residual `σ⁻¹(γ - κ_U F)` is the gradient
of a potential on the cell. -/
theorem exists_grad_eq_residual (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    {κ : Site d → Fin d → Fin d → ℝ} {z : EdgePair d}
    (heuler : ∀ v : U.variations, U.energyBil σ κ z (U.varIncl v) = 0) :
    ∃ ψ : Site d → ℝ, ∀ e ∈ U.edges, grad ψ e.1 e.2 = U.residual σ κ z e.1 e.2 := by
  set R : U.edgeSupported :=
    ⟨U.restrictEdge (U.residual σ κ z), U.restrictEdge_mem _⟩ with hR
  have hmem : R ∈ Analysis.orthog U.suppBil U.solSub := by
    intro j hj
    rw [suppBil_apply]
    have hj' : (j : Site d → Fin d → ℝ) ∈ U.solZero := hj
    have : (R : Site d → Fin d → ℝ) = U.restrictEdge (U.residual σ κ z) := rfl
    rw [this, U.edgeInner_restrictEdge_left]
    exact U.edgeInner_residual_eq_zero heuler hj'
  rw [U.orthog_solSub hU] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  refine ⟨ψ, fun e he => ?_⟩
  have hcoe : U.restrictEdge (grad ψ) = U.restrictEdge (U.residual σ κ z) :=
    congrArg (fun G : U.edgeSupported => (G : Site d → Fin d → ℝ)) hψ
  have := congrFun (congrFun hcoe e.1) e.2
  rw [restrictEdge_apply, restrictEdge_apply,
    if_pos (by rw [Prod.mk.eta]; exact he), if_pos (by rw [Prod.mk.eta]; exact he)] at this
  exact this

/-- the potential of `(psi)` can be normalised to have mean zero -/
theorem exists_grad_eq_residual_mean_zero (hsize : ∀ j, 0 < U.size j)
    {σ : Site d → Fin d → ℝ} {κ : Site d → Fin d → Fin d → ℝ} {z : EdgePair d}
    (heuler : ∀ v : U.variations, U.energyBil σ κ z (U.varIncl v) = 0) :
    ∃ ψ : Site d → ℝ, (∀ e ∈ U.edges, grad ψ e.1 e.2 = U.residual σ κ z e.1 e.2)
      ∧ U.inner ψ (fun _ => 1) = 0 := by
  have hU : 0 < U.volume := U.volume_pos_iff.2 hsize
  obtain ⟨ψ, hψ⟩ := U.exists_grad_eq_residual hU heuler
  refine ⟨fun x => ψ x - U.inner ψ (fun _ => 1), fun e he => ?_, ?_⟩
  · rw [← hψ e he]
    unfold grad
    ring
  · have hvol : ((U.volume : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hU)
    set c : ℝ := U.inner ψ (fun _ => 1) with hc
    have hsum : ∑ x ∈ U.vertices, U.vertexWeight x * (ψ x - c) * 1
        = (∑ x ∈ U.vertices, U.vertexWeight x * ψ x * 1) - c * (U.volume : ℝ) := by
      rw [← U.sum_vertexWeight_vertices hsize, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hinner : U.inner (fun x => ψ x - c) (fun _ => 1)
        = (∑ x ∈ U.vertices, U.vertexWeight x * (ψ x - c) * 1) / (U.volume : ℝ) := rfl
    rw [hinner, hsum, sub_div, mul_div_assoc, div_self hvol, mul_one]
    have : (∑ x ∈ U.vertices, U.vertexWeight x * ψ x * 1) / (U.volume : ℝ) = c := rfl
    rw [this, sub_self]

end Box

end OrientedLines.Discrete
