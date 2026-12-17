module

public import OrientedLines.Discrete.Subspaces

/-!
# The stream operator of a cell

The manuscript defines the operator `κ_U` on edge fields of a cell by the identity

`⟨F, κ_U Q⟩_U = |U|⁻¹ ∑_{f = (x,i,j) ⊆ U} w_U(f) κ_ij(x) [a_f(F) b_f(Q) - b_f(F) a_f(Q)]`,

the display `(stream)`. Here the operator is constructed, rather than assumed to exist: the
plaquette sum is regrouped by edges, so that the coefficient of `F(e)` in it, divided by the
weight `w_U(e)`, is the value of `κ_U Q` at `e`. The identity of the manuscript is then the
theorem `OrientedLines.Discrete.Box.edgeInner_streamOp`, proved for every edge field `F`,
and `OrientedLines.Discrete.Box.streamOp_unique` shows that no other edge field of the cell
satisfies it.

## Main results

* `OrientedLines.Discrete.Box.edgeInner_streamOp`: the defining identity `(stream)`.
* `OrientedLines.Discrete.Box.streamOp_unique`: it determines `κ_U Q` on the cell.
* `OrientedLines.Discrete.Box.edgeInner_streamOp_self`: `⟨F, κ_U F⟩_U = 0`, so the operator
  contributes nothing to the energy, the skew-symmetry `κ_U^t = -κ_U` of the manuscript.
-/

@[expose] public section

open Finset

namespace OrientedLines.Discrete

namespace Box

variable {d : ℕ} (U : Box d)

/-! ### The four edges of a plaquette -/

theorem mem_edges_of_mem_plaquettes_lowerA {p : Site d × Fin d × Fin d}
    (hp : p ∈ U.plaquettes) : (p.1, p.2.1) ∈ U.edges := by
  obtain ⟨hx, _, hi, _, _⟩ := U.mem_plaquettes.1 hp
  exact U.mem_edges.2 ⟨hx, hi⟩

theorem mem_edges_of_mem_plaquettes_upperA {p : Site d × Fin d × Fin d}
    (hp : p ∈ U.plaquettes) : (p.1 + unit p.2.2, p.2.1) ∈ U.edges := by
  obtain ⟨_, _, _, hj, hij⟩ := U.mem_plaquettes.1 hp
  refine U.mem_edges.2 ⟨hj, ?_⟩
  rwa [add_right_comm] at hij

theorem mem_edges_of_mem_plaquettes_lowerB {p : Site d × Fin d × Fin d}
    (hp : p ∈ U.plaquettes) : (p.1, p.2.2) ∈ U.edges := by
  obtain ⟨hx, _, _, hj, _⟩ := U.mem_plaquettes.1 hp
  exact U.mem_edges.2 ⟨hx, hj⟩

theorem mem_edges_of_mem_plaquettes_upperB {p : Site d × Fin d × Fin d}
    (hp : p ∈ U.plaquettes) : (p.1 + unit p.2.1, p.2.2) ∈ U.edges := by
  obtain ⟨_, _, hi, _, hij⟩ := U.mem_plaquettes.1 hp
  exact U.mem_edges.2 ⟨hi, hij⟩

/-! ### The operator -/

/-- the coefficient of `F(e)` in the plaquette sum of the display `(stream)` -/
noncomputable def streamNum (κ : Site d → Fin d → Fin d → ℝ) (Q : Site d → Fin d → ℝ)
    (e : Site d × Fin d) : ℝ :=
  ∑ p ∈ U.plaquettes, U.plaquetteWeight p.1 p.2.1 p.2.2 * κ p.1 p.2.1 p.2.2 *
    ((if e = (p.1, p.2.1) then faceB Q p.1 p.2.1 p.2.2 / 2 else 0)
      + (if e = (p.1 + unit p.2.2, p.2.1) then faceB Q p.1 p.2.1 p.2.2 / 2 else 0)
      - (if e = (p.1, p.2.2) then faceA Q p.1 p.2.1 p.2.2 / 2 else 0)
      - (if e = (p.1 + unit p.2.1, p.2.2) then faceA Q p.1 p.2.1 p.2.2 / 2 else 0))

/-- **the stream operator `κ_U` of the display `(stream)`**, constructed by regrouping the
plaquette sum by edges -/
noncomputable def streamOp (κ : Site d → Fin d → Fin d → ℝ) (Q : Site d → Fin d → ℝ)
    (x : Site d) (i : Fin d) : ℝ :=
  U.streamNum κ Q (x, i) / U.edgeWeight x i

theorem streamNum_eq_zero_of_notMem_edges (κ : Site d → Fin d → Fin d → ℝ)
    (Q : Site d → Fin d → ℝ) {e : Site d × Fin d} (he : e ∉ U.edges) :
    U.streamNum κ Q e = 0 := by
  refine Finset.sum_eq_zero fun p hp => ?_
  have h1 : e ≠ (p.1, p.2.1) := fun h => he (h ▸ U.mem_edges_of_mem_plaquettes_lowerA hp)
  have h2 : e ≠ (p.1 + unit p.2.2, p.2.1) :=
    fun h => he (h ▸ U.mem_edges_of_mem_plaquettes_upperA hp)
  have h3 : e ≠ (p.1, p.2.2) := fun h => he (h ▸ U.mem_edges_of_mem_plaquettes_lowerB hp)
  have h4 : e ≠ (p.1 + unit p.2.1, p.2.2) :=
    fun h => he (h ▸ U.mem_edges_of_mem_plaquettes_upperB hp)
  simp [h1, h2, h3, h4]

/-- the stream operator maps edge fields of the cell to edge fields of the cell -/
theorem streamOp_mem_edgeSupported (κ : Site d → Fin d → Fin d → ℝ)
    (Q : Site d → Fin d → ℝ) : U.streamOp κ Q ∈ U.edgeSupported := by
  intro x i hx
  rw [streamOp, U.streamNum_eq_zero_of_notMem_edges κ Q hx, zero_div]

/-- **the defining identity of the stream operator**, the display `(stream)`:
`⟨F, κ_U Q⟩_U` is the plaquette sum, for every edge field `F`. -/
theorem edgeInner_streamOp (κ : Site d → Fin d → Fin d → ℝ) (F Q : Site d → Fin d → ℝ) :
    U.edgeInner F (U.streamOp κ Q) = U.streamForm κ F Q := by
  classical
  unfold edgeInner streamForm
  congr 1
  have hcancel : ∀ e ∈ U.edges,
      U.edgeWeight e.1 e.2 * F e.1 e.2 * U.streamOp κ Q e.1 e.2
        = F e.1 e.2 * U.streamNum κ Q e := by
    intro e _
    rw [streamOp, Prod.mk.eta]
    field_simp [ne_of_gt (U.edgeWeight_pos e.1 e.2)]
  rw [Finset.sum_congr rfl hcancel]
  have hswap : ∑ e ∈ U.edges, F e.1 e.2 * U.streamNum κ Q e
      = ∑ p ∈ U.plaquettes, ∑ e ∈ U.edges, F e.1 e.2 *
          (U.plaquetteWeight p.1 p.2.1 p.2.2 * κ p.1 p.2.1 p.2.2 *
            ((if e = (p.1, p.2.1) then faceB Q p.1 p.2.1 p.2.2 / 2 else 0)
              + (if e = (p.1 + unit p.2.2, p.2.1) then faceB Q p.1 p.2.1 p.2.2 / 2 else 0)
              - (if e = (p.1, p.2.2) then faceA Q p.1 p.2.1 p.2.2 / 2 else 0)
              - (if e = (p.1 + unit p.2.1, p.2.2) then faceA Q p.1 p.2.1 p.2.2 / 2 else 0))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => by rw [streamNum, Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hA : ∑ e ∈ U.edges, F e.1 e.2 *
      (U.plaquetteWeight p.1 p.2.1 p.2.2 * κ p.1 p.2.1 p.2.2 *
        ((if e = (p.1, p.2.1) then faceB Q p.1 p.2.1 p.2.2 / 2 else 0)
          + (if e = (p.1 + unit p.2.2, p.2.1) then faceB Q p.1 p.2.1 p.2.2 / 2 else 0)
          - (if e = (p.1, p.2.2) then faceA Q p.1 p.2.1 p.2.2 / 2 else 0)
          - (if e = (p.1 + unit p.2.1, p.2.2) then faceA Q p.1 p.2.1 p.2.2 / 2 else 0)))
      = ∑ e ∈ U.edges,
          ((if e = (p.1, p.2.1) then F e.1 e.2 * (U.plaquetteWeight p.1 p.2.1 p.2.2 *
              κ p.1 p.2.1 p.2.2 * (faceB Q p.1 p.2.1 p.2.2 / 2)) else 0)
            + (if e = (p.1 + unit p.2.2, p.2.1) then F e.1 e.2 *
                (U.plaquetteWeight p.1 p.2.1 p.2.2 * κ p.1 p.2.1 p.2.2 *
                  (faceB Q p.1 p.2.1 p.2.2 / 2)) else 0)
            - (if e = (p.1, p.2.2) then F e.1 e.2 * (U.plaquetteWeight p.1 p.2.1 p.2.2 *
                κ p.1 p.2.1 p.2.2 * (faceA Q p.1 p.2.1 p.2.2 / 2)) else 0)
            - (if e = (p.1 + unit p.2.1, p.2.2) then F e.1 e.2 *
                (U.plaquetteWeight p.1 p.2.1 p.2.2 * κ p.1 p.2.1 p.2.2 *
                  (faceA Q p.1 p.2.1 p.2.2 / 2)) else 0)) :=
    Finset.sum_congr rfl fun e _ => by
      simp only [mul_add, mul_sub, mul_ite, mul_zero]
  rw [hA]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' U.edges (p.1, p.2.1), Finset.sum_ite_eq' U.edges (p.1 + unit p.2.2, p.2.1),
    Finset.sum_ite_eq' U.edges (p.1, p.2.2), Finset.sum_ite_eq' U.edges (p.1 + unit p.2.1, p.2.2)]
  rw [if_pos (U.mem_edges_of_mem_plaquettes_lowerA hp),
    if_pos (U.mem_edges_of_mem_plaquettes_upperA hp),
    if_pos (U.mem_edges_of_mem_plaquettes_lowerB hp),
    if_pos (U.mem_edges_of_mem_plaquettes_upperB hp)]
  unfold faceA faceB
  ring

/-! ### Locality -/

/-- the stream operator of a cell sees the field only on the edges of that cell -/
theorem streamNum_congr (κ : Site d → Fin d → Fin d → ℝ) {F G : Site d → Fin d → ℝ}
    (h : ∀ e ∈ U.edges, F e.1 e.2 = G e.1 e.2) (e : Site d × Fin d) :
    U.streamNum κ F e = U.streamNum κ G e := by
  refine Finset.sum_congr rfl fun p hp => ?_
  have h1 := h _ (U.mem_edges_of_mem_plaquettes_lowerA hp)
  have h2 := h _ (U.mem_edges_of_mem_plaquettes_upperA hp)
  have h3 := h _ (U.mem_edges_of_mem_plaquettes_lowerB hp)
  have h4 := h _ (U.mem_edges_of_mem_plaquettes_upperB hp)
  simp only [faceA, faceB] at *
  rw [h1, h2, h3, h4]

theorem streamOp_congr (κ : Site d → Fin d → Fin d → ℝ) {F G : Site d → Fin d → ℝ}
    (h : ∀ e ∈ U.edges, F e.1 e.2 = G e.1 e.2) : U.streamOp κ F = U.streamOp κ G := by
  funext x i
  rw [streamOp, streamOp, U.streamNum_congr κ h]

/-! ### Linearity -/

theorem streamNum_add (κ : Site d → Fin d → Fin d → ℝ) (Q Q' : Site d → Fin d → ℝ)
    (e : Site d × Fin d) :
    U.streamNum κ (Q + Q') e = U.streamNum κ Q e + U.streamNum κ Q' e := by
  unfold streamNum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [faceA, faceB, Pi.add_apply]
  split_ifs <;> ring

theorem streamNum_smul (κ : Site d → Fin d → Fin d → ℝ) (c : ℝ) (Q : Site d → Fin d → ℝ)
    (e : Site d × Fin d) : U.streamNum κ (c • Q) e = c * U.streamNum κ Q e := by
  unfold streamNum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [faceA, faceB, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem streamOp_add (κ : Site d → Fin d → Fin d → ℝ) (Q Q' : Site d → Fin d → ℝ) :
    U.streamOp κ (Q + Q') = U.streamOp κ Q + U.streamOp κ Q' := by
  funext x i
  simp only [streamOp, U.streamNum_add, Pi.add_apply]
  ring

theorem streamOp_smul (κ : Site d → Fin d → Fin d → ℝ) (c : ℝ) (Q : Site d → Fin d → ℝ) :
    U.streamOp κ (c • Q) = c • U.streamOp κ Q := by
  funext x i
  simp only [streamOp, U.streamNum_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- the stream operator as a linear map -/
noncomputable def streamHom (κ : Site d → Fin d → Fin d → ℝ) :
    (Site d → Fin d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ) where
  toFun := U.streamOp κ
  map_add' := U.streamOp_add κ
  map_smul' c Q := U.streamOp_smul κ c Q

@[simp] theorem streamHom_apply (κ : Site d → Fin d → Fin d → ℝ) (Q : Site d → Fin d → ℝ) :
    U.streamHom κ Q = U.streamOp κ Q := rfl

/-- `⟨F, κ_U F⟩_U = 0`: the stream operator is skew-symmetric, so it contributes nothing to
the energy. -/
@[simp] theorem edgeInner_streamOp_self (κ : Site d → Fin d → Fin d → ℝ)
    (F : Site d → Fin d → ℝ) : U.edgeInner F (U.streamOp κ F) = 0 := by
  rw [U.edgeInner_streamOp, U.streamForm_self]

/-- the identity `(stream)` determines the stream operator on the edge fields of the cell -/
theorem streamOp_unique (hU : 0 < U.volume) (κ : Site d → Fin d → Fin d → ℝ)
    {Q G : Site d → Fin d → ℝ} (hG : G ∈ U.edgeSupported)
    (h : ∀ F : Site d → Fin d → ℝ, U.edgeInner F G = U.streamForm κ F Q) :
    G = U.streamOp κ Q := by
  classical
  have hvol : ((U.volume : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hU)
  have hsupp := U.streamOp_mem_edgeSupported κ Q
  funext x i
  by_cases hx : (x, i) ∈ U.edges
  · have key : ∀ H : Site d → Fin d → ℝ, H ∈ U.edgeSupported →
        U.edgeInner (fun y j => if (y, j) = (x, i) then 1 else 0) H
          = U.edgeWeight x i * H x i / U.volume := by
      intro H _
      unfold edgeInner
      congr 1
      rw [Finset.sum_eq_single (x, i)]
      · simp
      · intro e _ he
        simp [fun h : e = (x, i) => he h]
      · exact fun h => absurd hx h
    have h1 := h (fun y j => if (y, j) = (x, i) then 1 else 0)
    rw [key G hG, ← U.edgeInner_streamOp κ (fun y j => if (y, j) = (x, i) then 1 else 0) Q,
      key _ hsupp] at h1
    field_simp [ne_of_gt (U.edgeWeight_pos x i)] at h1
    exact h1
  · rw [hG x i hx, hsupp x i hx]

end Box

end OrientedLines.Discrete
