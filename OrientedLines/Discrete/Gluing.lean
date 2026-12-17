module

public import OrientedLines.Discrete.Partition
public import OrientedLines.Discrete.Stream

/-!
# Gluing the potentials of the cells of a partition

The proof of the gluing proposition begins: "We extend each local zero-boundary potential
`u_Q` by zero and define `ũ` by `ũ = u_Q` on each cell. Since `u_Q = 0` on `∂Q`, the values
agree on shared boundaries."

Here a zero-boundary potential of a cell is already a function on the whole lattice
supported in the interior of that cell, so the glued potential is simply the sum over the
cells. The interiors of the cells are disjoint, and no vertex of a cell lies in the interior
of another, so on each cell the sum is the potential of that cell, and its gradient along
every edge of the cell is the gradient of that potential.

## Main results

* `OrientedLines.Discrete.Partition.glue_eq_of_mem_vertices`: the glued potential is the
  potential of the cell at every vertex of that cell.
* `OrientedLines.Discrete.Partition.glue_mem_zeroBoundary`: it vanishes on the boundary of
  the partitioned cell.
* `OrientedLines.Discrete.Partition.grad_glue_eq_of_mem_edges`: its gradient restricts to
  the gradient of the potential of each cell.
-/

@[expose] public section

namespace OrientedLines.Discrete

namespace Partition

variable {d : ℕ} {U : Box d} (P : Partition U)

/-! ### The interiors of the cells -/

theorem cell_interior_subset_interior (k : P.Index) : (P.cell k).interior ⊆ U.interior := by
  intro x hx
  have h := (P.cell k).mem_interior.1 hx
  refine U.mem_interior.2 fun i => ?_
  have hb : (P.grid i).c 0 ≤ (P.grid i).c (k i) :=
    (P.grid i).c_le_c (Nat.zero_le _) (le_of_lt (k i).2)
  have ht : (P.grid i).c (k i + 1) ≤ (P.grid i).c ((P.grid i).m) :=
    (P.grid i).c_le_c (k i).2 (le_refl _)
  have hbi := P.base i
  have hti := P.top i
  have hc : (P.cell k).corner i = (P.grid i).c (k i) := rfl
  have hc' : (P.cell k).corner i + ((P.cell k).size i : ℤ) = (P.grid i).c (k i + 1) :=
    P.cell_top k i
  have := h i
  omega

/-- no vertex of a cell lies in the interior of another cell -/
theorem notMem_cell_interior {k k' : P.Index} (hkk' : k ≠ k') {x : Site d}
    (hx : x ∈ (P.cell k).vertices) : x ∉ (P.cell k').interior := by
  intro hx'
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ k' i := by
    by_contra h
    exact hkk' (funext fun i => not_not.1 (not_exists.1 h i))
  have h1 := P.mem_cell_vertices_iff.1 hx i
  have h2 := (P.cell k').mem_interior.1 hx' i
  have hc : (P.cell k').corner i = (P.grid i).c (k' i) := rfl
  have hc' : (P.cell k').corner i + ((P.cell k').size i : ℤ) = (P.grid i).c (k' i + 1) :=
    P.cell_top k' i
  rcases lt_or_gt_of_ne (fun h : (k i : ℕ) = k' i => hi (Fin.ext h)) with hlt | hgt
  · have : (P.grid i).c (k i + 1) ≤ (P.grid i).c (k' i) :=
      (P.grid i).c_le_c hlt (le_of_lt (k' i).2)
    omega
  · have : (P.grid i).c (k' i + 1) ≤ (P.grid i).c (k i) :=
      (P.grid i).c_le_c hgt (le_of_lt (k i).2)
    omega

/-! ### The glued potential -/

/-- the potentials of the cells, extended by zero and added -/
noncomputable def glue (u : P.Index → Site d → ℝ) : Site d → ℝ := fun x => ∑ k, u k x

/-- on a cell, the glued potential is the potential of that cell -/
theorem glue_eq_of_mem_vertices {u : P.Index → Site d → ℝ}
    (hu : ∀ k, u k ∈ (P.cell k).zeroBoundary) {k : P.Index} {x : Site d}
    (hx : x ∈ (P.cell k).vertices) : P.glue u x = u k x := by
  classical
  refine Finset.sum_eq_single k (fun k' _ hk' => ?_) (fun h => absurd (Finset.mem_univ k) h)
  exact hu k' x (P.notMem_cell_interior (Ne.symm hk') hx)

/-- the glued potential vanishes on the boundary of the partitioned cell -/
theorem glue_mem_zeroBoundary {u : P.Index → Site d → ℝ}
    (hu : ∀ k, u k ∈ (P.cell k).zeroBoundary) : P.glue u ∈ U.zeroBoundary := by
  intro x hx
  refine Finset.sum_eq_zero fun k _ => ?_
  exact hu k x fun h => hx (P.cell_interior_subset_interior k h)

/-- the gradient of the glued potential restricts to the gradient of each cell's -/
theorem grad_glue_eq_of_mem_edges {u : P.Index → Site d → ℝ}
    (hu : ∀ k, u k ∈ (P.cell k).zeroBoundary) {k : P.Index} {e : Site d × Fin d}
    (he : e ∈ (P.cell k).edges) : grad (P.glue u) e.1 e.2 = grad (u k) e.1 e.2 := by
  obtain ⟨h1, h2⟩ := (P.cell k).mem_edges.1 he
  unfold grad
  rw [P.glue_eq_of_mem_vertices hu h1, P.glue_eq_of_mem_vertices hu h2]

/-- the gradient of the glued potential is a zero-boundary gradient of the partitioned cell -/
theorem grad_glue_mem_potZero {u : P.Index → Site d → ℝ}
    (hu : ∀ k, u k ∈ (P.cell k).zeroBoundary) : grad (P.glue u) ∈ U.potZero :=
  U.grad_mem_potZero (P.glue_mem_zeroBoundary hu)

/-! ### The glued solenoidal field -/

theorem sum_cell_edges (k : P.Index) (f : Site d × Fin d → ℝ) :
    ∑ e ∈ U.edges, (if e ∈ (P.cell k).edges then f e else 0) = ∑ e ∈ (P.cell k).edges, f e := by
  classical
  rw [← Finset.sum_subset (P.cell_edges_subset k) (fun e _ he => if_neg he)]
  exact Finset.sum_congr rfl fun e he => if_pos he

/-- the manuscript's glued edge field: at each edge, the average of the fields of the cells
containing it, weighted by the weights of that edge in those cells -/
noncomputable def glueEdge (j : P.Index → Site d → Fin d → ℝ) : Site d → Fin d → ℝ :=
  fun x i =>
    (∑ k : P.Index,
      (if (x, i) ∈ (P.cell k).edges then (P.cell k).edgeWeight x i * j k x i else 0))
      / U.edgeWeight x i

theorem edgeWeight_mul_glueEdge (j : P.Index → Site d → Fin d → ℝ) (x : Site d) (i : Fin d) :
    U.edgeWeight x i * P.glueEdge j x i
      = ∑ k : P.Index,
          (if (x, i) ∈ (P.cell k).edges then (P.cell k).edgeWeight x i * j k x i else 0) := by
  rw [glueEdge, mul_div_cancel₀ _ (ne_of_gt (U.edgeWeight_pos x i))]

/-- **the glued field pairs as the weighted average of the fields of the cells.** -/
theorem edgeInner_glueEdge (G : Site d → Fin d → ℝ) (j : P.Index → Site d → Fin d → ℝ) :
    U.edgeInner G (P.glueEdge j)
      = ∑ k : P.Index,
          ((P.cell k).volume : ℝ) / (U.volume : ℝ) * (P.cell k).edgeInner G (j k) := by
  classical
  have hcell : ∀ k : P.Index,
      ((P.cell k).volume : ℝ) / (U.volume : ℝ) * (P.cell k).edgeInner G (j k)
        = (∑ e ∈ (P.cell k).edges,
            (P.cell k).edgeWeight e.1 e.2 * j k e.1 e.2 * G e.1 e.2) / (U.volume : ℝ) := by
    intro k
    have hv : ((P.cell k).volume : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.ne_of_gt (P.cell_volume_pos k))
    rw [Box.edgeInner]
    field_simp
    exact congrArg (· / (U.volume : ℝ)) (Finset.sum_congr rfl fun e _ => by ring)
  rw [Finset.sum_congr rfl fun k _ => hcell k, ← Finset.sum_div, Box.edgeInner]
  congr 1
  have hswap : ∑ k : P.Index, ∑ e ∈ (P.cell k).edges,
        (P.cell k).edgeWeight e.1 e.2 * j k e.1 e.2 * G e.1 e.2
      = ∑ e ∈ U.edges, ∑ k : P.Index,
          (if e ∈ (P.cell k).edges then (P.cell k).edgeWeight e.1 e.2 * j k e.1 e.2 else 0)
            * G e.1 e.2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← P.sum_cell_edges k
      (fun e => (P.cell k).edgeWeight e.1 e.2 * j k e.1 e.2 * G e.1 e.2)]
    exact Finset.sum_congr rfl fun e _ => by split <;> ring
  rw [hswap]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_mul, ← P.edgeWeight_mul_glueEdge j e.1 e.2]
  ring

theorem glueEdge_mem_edgeSupported {j : P.Index → Site d → Fin d → ℝ} :
    P.glueEdge j ∈ U.edgeSupported := by
  intro x i hx
  rw [glueEdge]
  refine div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero fun k _ => ?_))
  exact if_neg fun h => hx (P.cell_edges_subset k h)

/-- **the glued field of solenoidal fields is solenoidal.** -/
theorem glueEdge_mem_solZero {j : P.Index → Site d → Fin d → ℝ}
    (hj : ∀ k, j k ∈ (P.cell k).solZero) : P.glueEdge j ∈ U.solZero := by
  refine ⟨P.glueEdge_mem_edgeSupported, fun f => ?_⟩
  rw [U.edgeInner_comm, P.edgeInner_glueEdge (grad f) j]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [(P.cell k).edgeInner_comm, (hj k).2 f, mul_zero]

/-- a family that agrees on each cell with one field glues to that field -/
theorem glueEdge_eq_of_forall {A : P.Index → Site d → Fin d → ℝ} {H : Site d → Fin d → ℝ}
    (h : ∀ k, ∀ e ∈ (P.cell k).edges, A k e.1 e.2 = H e.1 e.2)
    {x : Site d} {i : Fin d} (he : (x, i) ∈ U.edges) : P.glueEdge A x i = H x i := by
  classical
  have hterm : ∀ k : P.Index,
      (if (x, i) ∈ (P.cell k).edges then (P.cell k).edgeWeight x i * A k x i else 0)
        = (if (x, i) ∈ (P.cell k).edges then (P.cell k).edgeWeight x i else 0) * H x i := by
    intro k
    by_cases hk : (x, i) ∈ (P.cell k).edges
    · rw [if_pos hk, if_pos hk, h k (x, i) hk]
    · rw [if_neg hk, if_neg hk, zero_mul]
  rw [glueEdge, Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_mul,
    P.sum_edgeWeight he, mul_div_cancel_left₀ _ (ne_of_gt (U.edgeWeight_pos x i))]

/-- a constant field glues to itself -/
theorem glueEdge_const (H : Site d → Fin d → ℝ) {x : Site d} {i : Fin d}
    (he : (x, i) ∈ U.edges) : P.glueEdge (fun _ => H) x i = H x i :=
  P.glueEdge_eq_of_forall (fun _ _ _ => rfl) he

theorem glueEdge_sub (A B : P.Index → Site d → Fin d → ℝ) :
    P.glueEdge (fun k => A k - B k) = P.glueEdge A - P.glueEdge B := by
  funext x i
  simp only [glueEdge, Pi.sub_apply, ← sub_div]
  congr 1
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by split <;> ring

theorem glueEdge_add (A B : P.Index → Site d → Fin d → ℝ) :
    P.glueEdge (fun k => A k + B k) = P.glueEdge A + P.glueEdge B := by
  funext x i
  simp only [glueEdge, Pi.add_apply, ← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by split <;> ring

/-- **the stream operator of the partitioned cell is the glued field of those of its
cells**, the identity `(κ_U F)(e) = w_U(e)⁻¹ ∑_{Q ∋ e} w_Q(e) (κ_Q F)(e)` of the manuscript -/
theorem streamOp_glue (hU : 0 < U.volume) (κ : Site d → Fin d → Fin d → ℝ)
    (F : Site d → Fin d → ℝ) :
    U.streamOp κ F = P.glueEdge (fun k => (P.cell k).streamOp κ F) := by
  refine (U.streamOp_unique hU κ P.glueEdge_mem_edgeSupported fun G => ?_).symm
  rw [P.edgeInner_glueEdge G (fun k => (P.cell k).streamOp κ F)]
  rw [Finset.sum_congr rfl fun k _ => by rw [(P.cell k).edgeInner_streamOp κ G F]]
  exact P.sum_cells_streamForm κ G F

end Partition

end OrientedLines.Discrete
