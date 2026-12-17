module

public import OrientedLines.Discrete.Coarse
public import OrientedLines.Discrete.Gluing

/-!
# The gluing identity of a partition

**Proposition 2.1** of the manuscript, the display `(strict)`: for an aligned rectangular
partition of a cell, carrying on each cell the restrictions of the same positive diagonal
edge field and the same plaquette coefficients, with a fixed datum,

`P · (∑_Q (|Q|/|U|) A(Q) - A(U)) P = |U|⁻¹ ∑_Q ∑_{e ⊆ Q} w_Q(e) |Y_Q(e) - Y_U(e)|²`,

where `Y_V = (σ^{1/2} F_V, σ^{1/2} ∇ψ_V) = T_V(F_V, γ_V)` is the image of the minimising
pair of the cell `V` under the manuscript's `T`. In particular `A(U) ≤ ∑_Q (|Q|/|U|) A(Q)`.

The proof follows the manuscript. The local potentials are extended by zero and added, the
local solenoidal fields are averaged over the cells containing each edge, and the resulting
pair is admissible in the partitioned cell. The pairing of the glued pair with the global
minimiser is the weighted average of the local pairings, so the Euler equation of the global
problem turns into the manuscript's display

`|U|⁻¹ ∑_Q ∑_{e ⊆ Q} w_Q(e) (Y_Q(e) - Y_U(e)) · Y_U(e) = 0`,

and expanding the square gives the identity.

## Main results

* `OrientedLines.Discrete.Partition.sum_cells_pairForm_left`: a family of pairs pairs with a
  fixed pair as its glued field does.
* `OrientedLines.Discrete.Partition.sum_pairForm_Ypair`: the manuscript's display for the
  cross terms, which is the Euler equation of the partitioned cell.
* `OrientedLines.Discrete.Partition.coarseForm_sum_sub_coarseForm`: the identity `(strict)`.
* `OrientedLines.Discrete.Partition.coarseForm_le_sum_coarseForm`: `A(U) ≤ ∑_Q (|Q|/|U|)A(Q)`.
-/

@[expose] public section

namespace OrientedLines.Discrete

namespace Partition

variable {d : ℕ} {U : Box d} (P : Partition U)

/-- the weight `|Q|/|U|` of a cell of the partition -/
noncomputable def cellFraction (k : P.Index) : ℝ :=
  ((P.cell k).volume : ℝ) / (U.volume : ℝ)

/-! ### The pairing of a family of pairs -/

theorem sum_cells_pairForm (σ : Site d → Fin d → ℝ) (y y' : EdgePair d) :
    ∑ k : P.Index, P.cellFraction k * (P.cell k).pairForm σ y y' = U.pairForm σ y y' := by
  simp only [Box.pairForm, cellFraction]
  rw [← P.sum_cells_edgeInner y.1 (Box.mulHom σ y'.1),
    ← P.sum_cells_edgeInner y.2 (Box.mulHom (fun x i => (σ x i)⁻¹) y'.2),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- a family of pairs pairs with a fixed pair as its glued field does -/
theorem sum_cells_pairForm_left (σ : Site d → Fin d → ℝ) (A : P.Index → EdgePair d)
    (y : EdgePair d) :
    ∑ k : P.Index, P.cellFraction k * (P.cell k).pairForm σ (A k) y
      = U.pairForm σ (P.glueEdge (fun k => (A k).1), P.glueEdge (fun k => (A k).2)) y := by
  have hcomp : ∀ (H : Site d → Fin d → ℝ) (B : P.Index → Site d → Fin d → ℝ),
      ∑ k : P.Index, P.cellFraction k * (P.cell k).edgeInner (B k) H
        = U.edgeInner (P.glueEdge B) H := by
    intro H B
    rw [U.edgeInner_comm, P.edgeInner_glueEdge H B]
    exact Finset.sum_congr rfl fun k _ => by
      rw [(P.cell k).edgeInner_comm, cellFraction]
  simp only [Box.pairForm]
  rw [← hcomp (Box.mulHom σ y.1) (fun k => (A k).1),
    ← hcomp (Box.mulHom (fun x i => (σ x i)⁻¹) y.2) (fun k => (A k).2),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### The glued pair -/

/-- **the glued pair is admissible, and its image under `T` is the glued field of the images
of the cells'.** -/
theorem exists_gluePair (hU : 0 < U.volume) (σ : Site d → Fin d → ℝ)
    (κ : Site d → Fin d → Fin d → ℝ) {p q : Fin d → ℝ} {zc : P.Index → EdgePair d}
    (hadmc : ∀ k, (P.cell k).IsAdmissible p q (zc k)) :
    ∃ w : EdgePair d, U.IsAdmissible p q w ∧
      ∀ y : EdgePair d,
        U.pairForm σ (P.glueEdge (fun k => ((P.cell k).Ypair κ (zc k)).1),
            P.glueEdge (fun k => ((P.cell k).Ypair κ (zc k)).2)) y
          = U.pairForm σ (U.Ypair κ w) y := by
  classical
  choose u hu hgu using fun k => (hadmc k).1
  set j : P.Index → Site d → Fin d → ℝ := fun k => (zc k).2 - constField q with hjdef
  have hj : ∀ k, j k ∈ (P.cell k).solZero := fun k => (hadmc k).2
  set w : EdgePair d := (constField p + grad (P.glue u), constField q + P.glueEdge j) with hw
  have hadmw : U.IsAdmissible p q w := by
    constructor
    · have h : w.1 - constField p = grad (P.glue u) := by
        funext x i
        simp only [hw, Pi.sub_apply, Pi.add_apply]
        ring
      rw [h]
      exact P.grad_glue_mem_potZero hu
    · have h : w.2 - constField q = P.glueEdge j := by
        funext x i
        simp only [hw, Pi.sub_apply, Pi.add_apply]
        ring
      rw [h]
      exact P.glueEdge_mem_solZero hj
  -- the first component agrees with the glued first components on every edge
  have hfst : ∀ e ∈ U.edges,
      P.glueEdge (fun k => ((P.cell k).Ypair κ (zc k)).1) e.1 e.2 = w.1 e.1 e.2 := by
    intro e he
    refine P.glueEdge_eq_of_forall (fun k e' he' => ?_) he
    have h1 : ((P.cell k).Ypair κ (zc k)).1 = (zc k).1 := rfl
    have h2 : (zc k).1 = constField p + grad (u k) := by
      have hg := hgu k
      rw [gradHom_apply] at hg
      funext x i
      simp only [hg, Pi.sub_apply, Pi.add_apply]
      ring
    rw [h1, h2, hw]
    simp only [Pi.add_apply, add_right_inj]
    exact (P.grad_glue_eq_of_mem_edges hu he').symm
  -- the first components agree, so the local stream operators see the same field
  have hstream : ∀ k, (P.cell k).streamOp κ (zc k).1 = (P.cell k).streamOp κ w.1 := by
    intro k
    refine (P.cell k).streamOp_congr κ fun e' he' => ?_
    have h2 : (zc k).1 = constField p + grad (u k) := by
      have hg := hgu k
      rw [gradHom_apply] at hg
      funext x i
      simp only [hg, Pi.sub_apply, Pi.add_apply]
      ring
    rw [h2, hw]
    simp only [Pi.add_apply, add_right_inj]
    exact (P.grad_glue_eq_of_mem_edges hu he').symm
  -- the second component
  have hsnd : ∀ e ∈ U.edges,
      P.glueEdge (fun k => ((P.cell k).Ypair κ (zc k)).2) e.1 e.2
        = (U.Ypair κ w).2 e.1 e.2 := by
    intro e he
    have hdecomp : (fun k => ((P.cell k).Ypair κ (zc k)).2)
        = fun k => (zc k).2 - (P.cell k).streamOp κ w.1 := by
      funext k
      have : ((P.cell k).Ypair κ (zc k)).2 = (zc k).2 - (P.cell k).streamOp κ (zc k).1 := rfl
      rw [this, hstream k]
    rw [hdecomp, P.glueEdge_sub (fun k => (zc k).2) (fun k => (P.cell k).streamOp κ w.1)]
    have hq : P.glueEdge (fun k => (zc k).2) e.1 e.2 = w.2 e.1 e.2 := by
      have hzc : (fun k => (zc k).2) = fun k => constField q + j k := by
        funext k x i
        simp only [hjdef, Pi.sub_apply, Pi.add_apply]
        ring
      rw [hzc, P.glueEdge_add (fun _ => constField q) j, hw]
      simp only [Pi.add_apply]
      rw [P.glueEdge_const (constField q) he]
    have hs : P.glueEdge (fun k => (P.cell k).streamOp κ w.1) = U.streamOp κ w.1 :=
      (P.streamOp_glue hU κ w.1).symm
    simp only [Pi.sub_apply, hq, hs]
    rfl
  exact ⟨w, hadmw, fun y => U.pairForm_congr σ hfst hsnd⟩

/-! ### The gluing identity -/

/-- **the manuscript's display for the cross terms**: the pairing of the local images with
the global one is the global squared norm. This is the Euler equation of the partitioned
cell. -/
theorem sum_pairForm_Ypair (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) {p q : Fin d → ℝ}
    {z : EdgePair d} (hadm : U.IsAdmissible p q z)
    (hmin : ∀ z' : EdgePair d, U.IsAdmissible p q z' → U.energy σ κ z ≤ U.energy σ κ z')
    {zc : P.Index → EdgePair d} (hadmc : ∀ k, (P.cell k).IsAdmissible p q (zc k)) :
    ∑ k : P.Index, P.cellFraction k *
        (P.cell k).pairForm σ ((P.cell k).Ypair κ (zc k)) (U.Ypair κ z)
      = U.pairForm σ (U.Ypair κ z) (U.Ypair κ z) := by
  obtain ⟨w, hadmw, hglue⟩ := P.exists_gluePair hU σ κ hadmc
  rw [P.sum_cells_pairForm_left σ (fun k => (P.cell k).Ypair κ (zc k)) (U.Ypair κ z),
    hglue (U.Ypair κ z)]
  -- the Euler equation of the partitioned cell at the variation `w - z`
  obtain ⟨v, hv⟩ := U.isAdmissible_iff.1 hadm
  obtain ⟨v', hv'⟩ := U.isAdmissible_iff.1 hadmw
  have hdiff : w - z = U.varIncl (v' - v) := by
    rw [hv, hv', map_sub]
    abel
  have heuler : U.energyBil σ κ z (w - z) = 0 := by
    rw [hdiff]
    exact U.energyBil_eq_zero_of_isMin hσ κ hadm hmin (v' - v)
  have hexp : U.energyBil σ κ z (w - z) = U.pairForm σ (U.Ypair κ z) (U.Ypair κ w)
      - U.pairForm σ (U.Ypair κ z) (U.Ypair κ z) := by
    rw [U.energyBil_eq_pairForm, U.Ypair_sub, U.pairForm_sub_right]
  have hkey : U.pairForm σ (U.Ypair κ z) (U.Ypair κ w)
      = U.pairForm σ (U.Ypair κ z) (U.Ypair κ z) := by
    rw [hexp] at heuler
    linarith
  rw [U.pairForm_comm σ (U.Ypair κ w), hkey]

/-- **Proposition 2.1, the display `(strict)`.** -/
theorem coarseForm_sum_sub_coarseForm (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) {p q : Fin d → ℝ}
    {z : EdgePair d} (hadm : U.IsAdmissible p q z)
    (hmin : ∀ z' : EdgePair d, U.IsAdmissible p q z' → U.energy σ κ z ≤ U.energy σ κ z')
    {zc : P.Index → EdgePair d} (hadmc : ∀ k, (P.cell k).IsAdmissible p q (zc k))
    (hminc : ∀ k, ∀ z' : EdgePair d, (P.cell k).IsAdmissible p q z' →
      (P.cell k).energy σ κ (zc k) ≤ (P.cell k).energy σ κ z') :
    (∑ k : P.Index, P.cellFraction k * (P.cell k).coarseForm σ κ p q)
        - U.coarseForm σ κ p q
      = ∑ k : P.Index, P.cellFraction k *
          (P.cell k).pairForm σ ((P.cell k).Ypair κ (zc k) - U.Ypair κ z)
            ((P.cell k).Ypair κ (zc k) - U.Ypair κ z) := by
  have hσ' : ∀ x i, (0 : ℝ) ≤ σ x i := fun x i => (hσ x i).le
  have hcoarseU : U.coarseForm σ κ p q = U.pairForm σ (U.Ypair κ z) (U.Ypair κ z) := by
    rw [U.coarseForm_eq_of_isMin hσ' hadm hmin, U.energy_eq_pairForm]
  have hcoarsek : ∀ k : P.Index, (P.cell k).coarseForm σ κ p q
      = (P.cell k).pairForm σ ((P.cell k).Ypair κ (zc k)) ((P.cell k).Ypair κ (zc k)) := by
    intro k
    rw [(P.cell k).coarseForm_eq_of_isMin hσ' (hadmc k) (hminc k), Box.energy_eq_pairForm]
  have hexp : ∀ k : P.Index,
      (P.cell k).pairForm σ ((P.cell k).Ypair κ (zc k) - U.Ypair κ z)
          ((P.cell k).Ypair κ (zc k) - U.Ypair κ z)
        = (P.cell k).pairForm σ ((P.cell k).Ypair κ (zc k)) ((P.cell k).Ypair κ (zc k))
          - 2 * (P.cell k).pairForm σ ((P.cell k).Ypair κ (zc k)) (U.Ypair κ z)
          + (P.cell k).pairForm σ (U.Ypair κ z) (U.Ypair κ z) := by
    intro k
    rw [Box.pairForm_sub_left, Box.pairForm_sub_right, Box.pairForm_sub_right,
      (P.cell k).pairForm_comm σ (U.Ypair κ z) ((P.cell k).Ypair κ (zc k))]
    ring
  have hRHS : ∑ k : P.Index, P.cellFraction k *
        (P.cell k).pairForm σ ((P.cell k).Ypair κ (zc k) - U.Ypair κ z)
          ((P.cell k).Ypair κ (zc k) - U.Ypair κ z)
      = (∑ k : P.Index, P.cellFraction k * (P.cell k).coarseForm σ κ p q)
        - 2 * (∑ k : P.Index, P.cellFraction k *
            (P.cell k).pairForm σ ((P.cell k).Ypair κ (zc k)) (U.Ypair κ z))
        + ∑ k : P.Index, P.cellFraction k *
            (P.cell k).pairForm σ (U.Ypair κ z) (U.Ypair κ z) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hexp k, hcoarsek k]
    ring
  rw [hRHS, P.sum_pairForm_Ypair hU hσ κ hadm hmin hadmc,
    P.sum_cells_pairForm σ (U.Ypair κ z) (U.Ypair κ z), hcoarseU]
  ring

/-- **the coarse-grained form is subadditive**: `A(U) ≤ ∑_Q (|Q|/|U|) A(Q)`. -/
theorem coarseForm_le_sum_coarseForm (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) {p q : Fin d → ℝ}
    {z : EdgePair d} (hadm : U.IsAdmissible p q z)
    (hmin : ∀ z' : EdgePair d, U.IsAdmissible p q z' → U.energy σ κ z ≤ U.energy σ κ z')
    {zc : P.Index → EdgePair d} (hadmc : ∀ k, (P.cell k).IsAdmissible p q (zc k))
    (hminc : ∀ k, ∀ z' : EdgePair d, (P.cell k).IsAdmissible p q z' →
      (P.cell k).energy σ κ (zc k) ≤ (P.cell k).energy σ κ z') :
    U.coarseForm σ κ p q
      ≤ ∑ k : P.Index, P.cellFraction k * (P.cell k).coarseForm σ κ p q := by
  have hid := P.coarseForm_sum_sub_coarseForm hU hσ κ hadm hmin hadmc hminc
  have hnonneg : 0 ≤ ∑ k : P.Index, P.cellFraction k *
      (P.cell k).pairForm σ ((P.cell k).Ypair κ (zc k) - U.Ypair κ z)
        ((P.cell k).Ypair κ (zc k) - U.Ypair κ z) := by
    refine Finset.sum_nonneg fun k _ => ?_
    refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
    have := (P.cell k).energy_nonneg (fun x i => (hσ x i).le) κ
      (((P.cell k).Ypair κ (zc k) - U.Ypair κ z).1,
        ((P.cell k).Ypair κ (zc k) - U.Ypair κ z).2 + (P.cell k).streamOp κ
          ((P.cell k).Ypair κ (zc k) - U.Ypair κ z).1)
    rw [Box.energy_eq_pairForm] at this
    have heq : (P.cell k).Ypair κ
        (((P.cell k).Ypair κ (zc k) - U.Ypair κ z).1,
          ((P.cell k).Ypair κ (zc k) - U.Ypair κ z).2 + (P.cell k).streamOp κ
            ((P.cell k).Ypair κ (zc k) - U.Ypair κ z).1)
        = (P.cell k).Ypair κ (zc k) - U.Ypair κ z := by
      refine Prod.ext rfl ?_
      show ((P.cell k).Ypair κ (zc k) - U.Ypair κ z).2 + (P.cell k).streamOp κ
          ((P.cell k).Ypair κ (zc k) - U.Ypair κ z).1
          - (P.cell k).streamOp κ ((P.cell k).Ypair κ (zc k) - U.Ypair κ z).1
        = ((P.cell k).Ypair κ (zc k) - U.Ypair κ z).2
      abel
    rwa [heq] at this
  linarith

end Partition

end OrientedLines.Discrete
