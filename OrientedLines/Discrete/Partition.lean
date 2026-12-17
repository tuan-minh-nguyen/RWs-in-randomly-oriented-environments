module

public import OrientedLines.Discrete.Box
public import OrientedLines.Discrete.Grid

/-!
# Aligned rectangular partitions of a cell

The partitions of the manuscript: the cells "have disjoint interiors and share a common
grid", one grid per axis, with the extreme cut points on the faces of the cell. The
statement that "for every vertex, edge, or plaquette, the sum of its weights over the cells
containing it equals its weight in `U`" is proved here for all three.

Each weight is a product over the axes of face weights, and membership in a cell is a
condition on each coordinate separately, so the sum over the cells factorises into a product
of one-dimensional sums, each of which is `Grid.sum_cellWeight` or `Grid.sum_edgeIndicator`.

## Main results

* `OrientedLines.Discrete.Partition.sum_vertexWeight`
* `OrientedLines.Discrete.Partition.sum_edgeWeight`
* `OrientedLines.Discrete.Partition.sum_plaquetteWeight`
-/

@[expose] public section

open Finset

namespace OrientedLines.Discrete

/-- an aligned rectangular partition of a cell: one grid per axis, whose extreme cut points
are the faces of the cell -/
structure Partition {d : ℕ} (U : Box d) where
  /-- the grid of each axis -/
  grid : Fin d → Grid
  /-- every axis is cut into at least one cell -/
  pos : ∀ i, 0 < (grid i).m
  /-- the first cut point is the lower face -/
  base : ∀ i, (grid i).c 0 = U.corner i
  /-- the last cut point is the upper face -/
  top : ∀ i, (grid i).c (grid i).m = U.corner i + U.size i

namespace Partition

variable {d : ℕ} {U : Box d} (P : Partition U)

/-- the index of a cell of the partition -/
def Index : Type := ∀ i : Fin d, Fin ((P.grid i).m)

instance : Fintype P.Index := Pi.instFintype

instance : DecidableEq P.Index :=
  inferInstanceAs (DecidableEq (∀ i : Fin d, Fin ((P.grid i).m)))

/-- the cell of an index -/
noncomputable def cell (k : P.Index) : Box d where
  corner := fun i => (P.grid i).c (k i)
  size := fun i => ((P.grid i).c (k i + 1) - (P.grid i).c (k i)).toNat

theorem cell_corner (k : P.Index) (i : Fin d) :
    (P.cell k).corner i = (P.grid i).c (k i) := rfl

theorem cell_top (k : P.Index) (i : Fin d) :
    (P.cell k).corner i + (P.cell k).size i = (P.grid i).c (k i + 1) := by
  have h : (P.grid i).c (k i) < (P.grid i).c (k i + 1) := (P.grid i).lt (k i) (k i).2
  simp only [cell]
  omega

theorem cell_top' (k : P.Index) (i : Fin d) :
    (P.grid i).c (k i) + ((P.cell k).size i : ℤ) = (P.grid i).c (k i + 1) := P.cell_top k i

theorem mem_cell_vertices_iff {k : P.Index} {x : Site d} :
    x ∈ (P.cell k).vertices
      ↔ ∀ i, (P.grid i).c (k i) ≤ x i ∧ x i ≤ (P.grid i).c (k i + 1) := by
  rw [Box.mem_vertices]
  exact forall_congr' fun i => by rw [P.cell_corner, ← P.cell_top k i]; exact Iff.rfl

/-! ### The one-dimensional factors -/

theorem faceWeight_cell (k : P.Index) (x : Site d) (i : Fin d)
    (hx : (P.grid i).c (k i) ≤ x i ∧ x i ≤ (P.grid i).c (k i + 1)) :
    (P.cell k).faceWeight x i = (P.grid i).cellWeight (x i) (k i) := by
  unfold Box.faceWeight Grid.cellWeight
  rw [if_pos hx, P.cell_top k i, P.cell_corner]

/-- the weight of a vertex in a cell, zero outside it, is a product of grid weights -/
theorem vertexWeight_indicator (k : P.Index) (x : Site d) :
    (if x ∈ (P.cell k).vertices then (P.cell k).vertexWeight x else 0)
      = ∏ i, (P.grid i).cellWeight (x i) (k i) := by
  classical
  by_cases hx : x ∈ (P.cell k).vertices
  · rw [if_pos hx, Box.vertexWeight]
    exact Finset.prod_congr rfl fun i _ =>
      P.faceWeight_cell k x i (P.mem_cell_vertices_iff.1 hx i)
  · rw [if_neg hx]
    obtain ⟨i, hi⟩ : ∃ i, ¬((P.grid i).c (k i) ≤ x i ∧ x i ≤ (P.grid i).c (k i + 1)) := by
      by_contra h
      exact hx (P.mem_cell_vertices_iff.2 (fun i => not_not.1 (not_exists.1 h i)))
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    unfold Grid.cellWeight
    rw [if_neg hi]

/-! ### Additivity of the weights -/

theorem sum_prod_cellWeight (f : Fin d → ℕ → ℝ) :
    ∑ k : P.Index, ∏ i, f i (k i) = ∏ i, ∑ j ∈ Finset.range ((P.grid i).m), f i j := by
  classical
  have h1 : ∀ i : Fin d, ∑ j ∈ Finset.range ((P.grid i).m), f i j
      = ∑ j : Fin ((P.grid i).m), f i j := fun i =>
    (Fin.sum_univ_eq_sum_range (fun j => f i j) ((P.grid i).m)).symm
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_univ_sum, Fintype.piFinset_univ]
  rfl

/-- **the weights of a vertex add up over the cells of the partition.** -/
theorem sum_vertexWeight {x : Site d} (hx : x ∈ U.vertices) :
    ∑ k : P.Index, (if x ∈ (P.cell k).vertices then (P.cell k).vertexWeight x else 0)
      = U.vertexWeight x := by
  classical
  rw [Finset.sum_congr rfl fun k _ => P.vertexWeight_indicator k x]
  rw [P.sum_prod_cellWeight (fun i j => (P.grid i).cellWeight (x i) j)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hb := P.base i
  have ht := P.top i
  have hv := U.mem_vertices.1 hx i
  rw [(P.grid i).sum_cellWeight (P.pos i) (by omega) (by omega)]
  unfold Box.faceWeight
  rw [hb, ht]

theorem edgeWeight_indicator (k : P.Index) (x : Site d) (i : Fin d) :
    (if (x, i) ∈ (P.cell k).edges then (P.cell k).edgeWeight x i else 0)
      = (P.grid i).edgeIndicator (x i) (k i)
          * ∏ j ∈ ({i} : Finset (Fin d))ᶜ, (P.grid j).cellWeight (x j) (k j) := by
  classical
  have hmem : (x, i) ∈ (P.cell k).edges
      ↔ ((P.grid i).c (k i) ≤ x i ∧ x i + 1 ≤ (P.grid i).c (k i + 1))
        ∧ ∀ j ∈ ({i} : Finset (Fin d))ᶜ,
            (P.grid j).c (k j) ≤ x j ∧ x j ≤ (P.grid j).c (k j + 1) := by
    have e1 : ((x, i) : Site d × Fin d).1 = x := rfl
    have e2 : ((x, i) : Site d × Fin d).2 = i := rfl
    rw [Box.mem_edges, e1, e2, P.mem_cell_vertices_iff, P.mem_cell_vertices_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨(h1 i).1, ?_⟩, fun j _ => ?_⟩
      · have := (h2 i).2
        simp only [Pi.add_apply, unit_self] at this
        omega
      · exact h1 j
    · rintro ⟨hi, hj⟩
      constructor
      · intro j
        rcases eq_or_ne j i with rfl | hji
        · exact ⟨hi.1, by omega⟩
        · exact hj j (by simp [hji])
      · intro j
        rcases eq_or_ne j i with rfl | hji
        · simp only [Pi.add_apply, unit_self]
          omega
        · have := hj j (by simp [hji])
          simp only [Pi.add_apply, unit_of_ne hji]
          omega
  by_cases hx : (x, i) ∈ (P.cell k).edges
  · rw [if_pos hx, Box.edgeWeight]
    have h := hmem.1 hx
    rw [Grid.edgeIndicator, if_pos h.1, one_mul]
    exact Finset.prod_congr rfl fun j hj => P.faceWeight_cell k x j (h.2 j hj)
  · rw [if_neg hx]
    rw [hmem, not_and_or] at hx
    rcases hx with h | h
    · rw [Grid.edgeIndicator, if_neg h, zero_mul]
    · obtain ⟨j, hj, hjx⟩ := by
        simpa only [not_forall, exists_prop] using h
      rw [Finset.prod_eq_zero hj (by unfold Grid.cellWeight; rw [if_neg hjx]), mul_zero]

/-- **the weights of an edge add up over the cells of the partition.** -/
theorem sum_edgeWeight {x : Site d} {i : Fin d} (hx : (x, i) ∈ U.edges) :
    ∑ k : P.Index, (if (x, i) ∈ (P.cell k).edges then (P.cell k).edgeWeight x i else 0)
      = U.edgeWeight x i := by
  classical
  rw [Finset.sum_congr rfl fun k _ => P.edgeWeight_indicator k x i]
  have hsplit : ∀ k : P.Index,
      (P.grid i).edgeIndicator (x i) (k i)
          * ∏ j ∈ ({i} : Finset (Fin d))ᶜ, (P.grid j).cellWeight (x j) (k j)
        = ∏ j, (if j = i then (P.grid i).edgeIndicator (x i) (k j)
            else (P.grid j).cellWeight (x j) (k j)) := by
    intro k
    rw [← Finset.prod_compl_mul_prod ({i} : Finset (Fin d))]
    rw [Finset.prod_congr rfl fun j hj => (if_neg (by simpa using hj) :
      (if j = i then (P.grid i).edgeIndicator (x i) (k j)
        else (P.grid j).cellWeight (x j) (k j)) = (P.grid j).cellWeight (x j) (k j)).symm]
    rw [Finset.prod_singleton, if_pos rfl]
    ring
  rw [Finset.sum_congr rfl fun k _ => hsplit k]
  rw [P.sum_prod_cellWeight (fun j l => if j = i then (P.grid i).edgeIndicator (x i) l
      else (P.grid j).cellWeight (x j) l)]
  have hv : x ∈ U.vertices ∧ x + unit i ∈ U.vertices := U.mem_edges.1 hx
  have h1 := U.mem_vertices.1 hv.1
  have h2 := U.mem_vertices.1 hv.2
  rw [Box.edgeWeight, ← Finset.prod_compl_mul_prod ({i} : Finset (Fin d)), Finset.prod_singleton]
  simp only [↓reduceIte]
  have hi : ∑ l ∈ Finset.range ((P.grid i).m), (P.grid i).edgeIndicator (x i) l = 1 := by
    refine (P.grid i).sum_edgeIndicator (by rw [P.base i]; exact (h1 i).1) ?_
    have := (h2 i).2
    simp only [Pi.add_apply, unit_self] at this
    rw [P.top i]
    omega
  rw [hi, mul_one]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := by simpa using hj
  simp only [if_neg hji]
  rw [(P.grid j).sum_cellWeight (P.pos j) (by rw [P.base j]; exact (h1 j).1) ?_]
  · unfold Box.faceWeight
    rw [P.base j, P.top j]
  · have := (h1 j).2
    rw [P.top j]
    omega

/-! ### Plaquettes -/

theorem mem_cell_plaquettes_iff {k : P.Index} {x : Site d} {i j : Fin d} (hij : i < j) :
    (x, i, j) ∈ (P.cell k).plaquettes
      ↔ ((P.grid i).c (k i) ≤ x i ∧ x i + 1 ≤ (P.grid i).c (k i + 1))
        ∧ ((P.grid j).c (k j) ≤ x j ∧ x j + 1 ≤ (P.grid j).c (k j + 1))
        ∧ ∀ l ∈ ({i, j} : Finset (Fin d))ᶜ,
            (P.grid l).c (k l) ≤ x l ∧ x l ≤ (P.grid l).c (k l + 1) := by
  have e1 : ((x, i, j) : Site d × Fin d × Fin d).1 = x := rfl
  have e2 : ((x, i, j) : Site d × Fin d × Fin d).2.1 = i := rfl
  have e3 : ((x, i, j) : Site d × Fin d × Fin d).2.2 = j := rfl
  rw [Box.mem_plaquettes, e1, e2, e3]
  simp only [P.mem_cell_vertices_iff]
  constructor
  · rintro ⟨h0, -, hi, hj, -⟩
    refine ⟨⟨(h0 i).1, ?_⟩, ⟨(h0 j).1, ?_⟩, fun l _ => h0 l⟩
    · have := (hi i).2
      simp only [Pi.add_apply, unit_self] at this
      omega
    · have := (hj j).2
      simp only [Pi.add_apply, unit_self] at this
      omega
  · rintro ⟨hi, hj, hl⟩
    have hx : ∀ l, (P.grid l).c (k l) ≤ x l ∧ x l ≤ (P.grid l).c (k l + 1) := by
      intro l
      rcases eq_or_ne l i with rfl | hli
      · exact ⟨hi.1, by omega⟩
      rcases eq_or_ne l j with rfl | hlj
      · exact ⟨hj.1, by omega⟩
      · exact hl l (by simp [hli, hlj])
    refine ⟨hx, hij, fun l => ?_, fun l => ?_, fun l => ?_⟩
    · rcases eq_or_ne l i with rfl | hli
      · simp only [Pi.add_apply, unit_self]
        exact ⟨by omega, by omega⟩
      · simp only [Pi.add_apply, unit_of_ne hli, add_zero]
        exact hx l
    · rcases eq_or_ne l j with rfl | hlj
      · simp only [Pi.add_apply, unit_self]
        exact ⟨by omega, by omega⟩
      · simp only [Pi.add_apply, unit_of_ne hlj, add_zero]
        exact hx l
    · rcases eq_or_ne l i with rfl | hli
      · have hlj : l ≠ j := ne_of_lt hij
        simp only [Pi.add_apply, unit_self, unit_of_ne hlj, add_zero]
        exact ⟨by omega, by omega⟩
      rcases eq_or_ne l j with rfl | hlj
      · simp only [Pi.add_apply, unit_self, unit_of_ne hli, add_zero]
        exact ⟨by omega, by omega⟩
      · simp only [Pi.add_apply, unit_of_ne hli, unit_of_ne hlj, add_zero]
        exact hx l

theorem plaquetteWeight_indicator (k : P.Index) (x : Site d) {i j : Fin d} (hij : i < j) :
    (if (x, i, j) ∈ (P.cell k).plaquettes then (P.cell k).plaquetteWeight x i j else 0)
      = ∏ l, (if l = i ∨ l = j then (P.grid l).edgeIndicator (x l) (k l)
          else (P.grid l).cellWeight (x l) (k l)) := by
  classical
  have hne : i ≠ j := ne_of_lt hij
  have hsplit : ∀ f : Fin d → ℝ, ∏ l, f l = (∏ l ∈ ({i, j} : Finset (Fin d))ᶜ, f l) * (f i * f j) := by
    intro f
    rw [← Finset.prod_compl_mul_prod ({i, j} : Finset (Fin d)), Finset.prod_pair hne]
  rw [hsplit]
  by_cases hx : (x, i, j) ∈ (P.cell k).plaquettes
  · rw [if_pos hx, Box.plaquetteWeight]
    obtain ⟨hi, hj, hl⟩ := (P.mem_cell_plaquettes_iff hij).1 hx
    rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl), Grid.edgeIndicator, Grid.edgeIndicator,
      if_pos hi, if_pos hj, one_mul, mul_one]
    exact Finset.prod_congr rfl fun l hl' => by
      rw [if_neg (by simpa using Finset.mem_compl.1 hl'), P.faceWeight_cell k x l (hl l hl')]
  · rw [if_neg hx]
    rw [P.mem_cell_plaquettes_iff hij] at hx
    by_cases hi : (P.grid i).c (k i) ≤ x i ∧ x i + 1 ≤ (P.grid i).c (k i + 1)
    · by_cases hj : (P.grid j).c (k j) ≤ x j ∧ x j + 1 ≤ (P.grid j).c (k j + 1)
      · obtain ⟨l, hlmem, hlx⟩ : ∃ l ∈ ({i, j} : Finset (Fin d))ᶜ,
            ¬((P.grid l).c (k l) ≤ x l ∧ x l ≤ (P.grid l).c (k l + 1)) := by
          by_contra hcon
          exact hx ⟨hi, hj, fun l hl => not_not.1 fun hn => hcon ⟨l, hl, hn⟩⟩
        have hzero : (if l = i ∨ l = j then (P.grid l).edgeIndicator (x l) (k l)
            else (P.grid l).cellWeight (x l) (k l)) = 0 := by
          rw [if_neg (by simpa using Finset.mem_compl.1 hlmem), Grid.cellWeight, if_neg hlx]
        rw [Finset.prod_eq_zero hlmem hzero, zero_mul]
      · have hgj : (if j = i ∨ j = j then (P.grid j).edgeIndicator (x j) (k j)
            else (P.grid j).cellWeight (x j) (k j)) = 0 := by
          rw [if_pos (Or.inr rfl), Grid.edgeIndicator, if_neg hj]
        rw [hgj]
        ring
    · have hgi : (if i = i ∨ i = j then (P.grid i).edgeIndicator (x i) (k i)
          else (P.grid i).cellWeight (x i) (k i)) = 0 := by
        rw [if_pos (Or.inl rfl), Grid.edgeIndicator, if_neg hi]
      rw [hgi]
      ring

/-- **the weights of a plaquette add up over the cells of the partition.** -/
theorem sum_plaquetteWeight {x : Site d} {i j : Fin d} (hij : i < j)
    (hp : (x, i, j) ∈ U.plaquettes) :
    ∑ k : P.Index,
        (if (x, i, j) ∈ (P.cell k).plaquettes then (P.cell k).plaquetteWeight x i j else 0)
      = U.plaquetteWeight x i j := by
  classical
  have hne : i ≠ j := ne_of_lt hij
  rw [Finset.sum_congr rfl fun k _ => P.plaquetteWeight_indicator k x hij]
  rw [P.sum_prod_cellWeight (fun l m => if l = i ∨ l = j then (P.grid l).edgeIndicator (x l) m
      else (P.grid l).cellWeight (x l) m)]
  have hmem : x ∈ U.vertices ∧ i < j ∧ x + unit i ∈ U.vertices ∧ x + unit j ∈ U.vertices
      ∧ x + unit i + unit j ∈ U.vertices := U.mem_plaquettes.1 hp
  obtain ⟨h0, -, hi, hj, -⟩ := hmem
  have hv := U.mem_vertices.1 h0
  have hvi := U.mem_vertices.1 hi
  have hvj := U.mem_vertices.1 hj
  rw [Box.plaquetteWeight, ← Finset.prod_compl_mul_prod ({i, j} : Finset (Fin d)),
    Finset.prod_pair hne]
  have hsumi : ∑ m ∈ Finset.range ((P.grid i).m), (P.grid i).edgeIndicator (x i) m = 1 := by
    refine (P.grid i).sum_edgeIndicator (by rw [P.base i]; exact (hv i).1) ?_
    have := (hvi i).2
    simp only [Pi.add_apply, unit_self] at this
    rw [P.top i]
    omega
  have hsumj : ∑ m ∈ Finset.range ((P.grid j).m), (P.grid j).edgeIndicator (x j) m = 1 := by
    refine (P.grid j).sum_edgeIndicator (by rw [P.base j]; exact (hv j).1) ?_
    have := (hvj j).2
    simp only [Pi.add_apply, unit_self] at this
    rw [P.top j]
    omega
  simp only [true_or, or_true, ↓reduceIte]
  rw [hsumi, hsumj, mul_one, mul_one]
  refine Finset.prod_congr rfl fun l hl => ?_
  have hl' : ¬(l = i ∨ l = j) := by simpa using Finset.mem_compl.1 hl
  simp only [if_neg hl']
  rw [(P.grid l).sum_cellWeight (P.pos l) (by rw [P.base l]; exact (hv l).1)
    (by rw [P.top l]; exact (hv l).2)]
  unfold Box.faceWeight
  rw [P.base l, P.top l]

/-! ### The cells sit inside the partitioned cell -/

theorem cell_vertices_subset (k : P.Index) : (P.cell k).vertices ⊆ U.vertices := by
  intro x hx
  have h := P.mem_cell_vertices_iff.1 hx
  refine U.mem_vertices.2 fun i => ?_
  have hb : (P.grid i).c 0 ≤ (P.grid i).c (k i) :=
    (P.grid i).c_le_c (Nat.zero_le _) (le_of_lt (k i).2)
  have ht : (P.grid i).c (k i + 1) ≤ (P.grid i).c ((P.grid i).m) :=
    (P.grid i).c_le_c (k i).2 (le_refl _)
  have hbi := P.base i
  have hti := P.top i
  have := h i
  omega

theorem cell_edges_subset (k : P.Index) : (P.cell k).edges ⊆ U.edges := by
  intro e he
  have h := (P.cell k).mem_edges.1 he
  exact U.mem_edges.2 ⟨P.cell_vertices_subset k h.1, P.cell_vertices_subset k h.2⟩

theorem cell_plaquettes_subset (k : P.Index) : (P.cell k).plaquettes ⊆ U.plaquettes := by
  intro p hp
  obtain ⟨h0, hlt, hi, hj, hij⟩ := (P.cell k).mem_plaquettes.1 hp
  exact U.mem_plaquettes.2 ⟨P.cell_vertices_subset k h0, hlt, P.cell_vertices_subset k hi,
    P.cell_vertices_subset k hj, P.cell_vertices_subset k hij⟩

/-! ### The pairings are additive over a partition -/

/-- a sum over the cells of a partition of a quantity carried by the vertices, each weighted
in its cell, is the sum over the partitioned cell -/
theorem sum_cells_vertices (f : Site d → ℝ) :
    ∑ k : P.Index, ∑ x ∈ (P.cell k).vertices, (P.cell k).vertexWeight x * f x
      = ∑ x ∈ U.vertices, U.vertexWeight x * f x := by
  classical
  have hterm : ∀ k : P.Index, ∑ x ∈ (P.cell k).vertices, (P.cell k).vertexWeight x * f x
      = ∑ x ∈ U.vertices,
          (if x ∈ (P.cell k).vertices then (P.cell k).vertexWeight x else 0) * f x := by
    intro k
    rw [← Finset.sum_filter_add_sum_filter_not U.vertices (· ∈ (P.cell k).vertices)]
    rw [Finset.sum_congr rfl (fun x hx => by
      rw [if_neg (Finset.mem_filter.1 hx).2, zero_mul] : ∀ x ∈ U.vertices.filter
        (fun x => x ∉ (P.cell k).vertices),
        (if x ∈ (P.cell k).vertices then (P.cell k).vertexWeight x else 0) * f x = 0)]
    rw [Finset.sum_const_zero, add_zero]
    refine (Finset.sum_congr ?_ fun x hx => ?_).symm
    · ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨P.cell_vertices_subset k h, h⟩⟩
    · rw [if_pos hx]
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_mul, P.sum_vertexWeight hx]

/-- the same for the edges: this is what makes the weighted edge inner product additive -/
theorem sum_cells_edges (g : Site d → Fin d → ℝ) :
    ∑ k : P.Index, ∑ e ∈ (P.cell k).edges, (P.cell k).edgeWeight e.1 e.2 * g e.1 e.2
      = ∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * g e.1 e.2 := by
  classical
  have hterm : ∀ k : P.Index,
      ∑ e ∈ (P.cell k).edges, (P.cell k).edgeWeight e.1 e.2 * g e.1 e.2
        = ∑ e ∈ U.edges,
            (if e ∈ (P.cell k).edges then (P.cell k).edgeWeight e.1 e.2 else 0) * g e.1 e.2 := by
    intro k
    rw [← Finset.sum_filter_add_sum_filter_not U.edges (· ∈ (P.cell k).edges)]
    rw [Finset.sum_congr rfl (fun e he => by
      rw [if_neg (Finset.mem_filter.1 he).2, zero_mul] : ∀ e ∈ U.edges.filter
        (fun e => e ∉ (P.cell k).edges),
        (if e ∈ (P.cell k).edges then (P.cell k).edgeWeight e.1 e.2 else 0) * g e.1 e.2 = 0)]
    rw [Finset.sum_const_zero, add_zero]
    refine (Finset.sum_congr ?_ fun e he => ?_).symm
    · ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨P.cell_edges_subset k h, h⟩⟩
    · rw [if_pos he]
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_mul, P.sum_edgeWeight he]

/-- the same for the plaquettes, which is what the stream operator needs -/
theorem sum_cells_plaquettes (h : Site d → Fin d → Fin d → ℝ) :
    ∑ k : P.Index, ∑ p ∈ (P.cell k).plaquettes,
        (P.cell k).plaquetteWeight p.1 p.2.1 p.2.2 * h p.1 p.2.1 p.2.2
      = ∑ p ∈ U.plaquettes, U.plaquetteWeight p.1 p.2.1 p.2.2 * h p.1 p.2.1 p.2.2 := by
  classical
  have hterm : ∀ k : P.Index,
      ∑ p ∈ (P.cell k).plaquettes,
          (P.cell k).plaquetteWeight p.1 p.2.1 p.2.2 * h p.1 p.2.1 p.2.2
        = ∑ p ∈ U.plaquettes,
            (if p ∈ (P.cell k).plaquettes then (P.cell k).plaquetteWeight p.1 p.2.1 p.2.2
              else 0) * h p.1 p.2.1 p.2.2 := by
    intro k
    rw [← Finset.sum_filter_add_sum_filter_not U.plaquettes (· ∈ (P.cell k).plaquettes)]
    rw [Finset.sum_congr rfl (fun p hp => by
      rw [if_neg (Finset.mem_filter.1 hp).2, zero_mul] : ∀ p ∈ U.plaquettes.filter
        (fun p => p ∉ (P.cell k).plaquettes),
        (if p ∈ (P.cell k).plaquettes then (P.cell k).plaquetteWeight p.1 p.2.1 p.2.2
          else 0) * h p.1 p.2.1 p.2.2 = 0)]
    rw [Finset.sum_const_zero, add_zero]
    refine (Finset.sum_congr ?_ fun p hp => ?_).symm
    · ext p
      simp only [Finset.mem_filter]
      exact ⟨fun hq => hq.2, fun hq => ⟨P.cell_plaquettes_subset k hq, hq⟩⟩
    · rw [if_pos hp]
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨-, hlt, -⟩ := U.mem_plaquettes.1 hp
  rw [← Finset.sum_mul, P.sum_plaquetteWeight hlt hp]

/-! ### The weighted inner products of the manuscript -/

theorem cell_size_pos (k : P.Index) (i : Fin d) : 0 < (P.cell k).size i := by
  have h : (P.grid i).c (k i) < (P.grid i).c (k i + 1) := (P.grid i).lt (k i) (k i).2
  simp only [cell]
  omega

theorem cell_volume_pos (k : P.Index) : 0 < (P.cell k).volume :=
  (P.cell k).volume_pos_iff.2 fun i => P.cell_size_pos k i

/-- **the weighted inner product of the manuscript is additive over a partition**:
`⟨f, g⟩_U = ∑_Q (|Q|/|U|) ⟨f, g⟩_Q`. -/
theorem sum_cells_inner (f g : Site d → ℝ) :
    ∑ k : P.Index, ((P.cell k).volume : ℝ) / (U.volume : ℝ) * (P.cell k).inner f g
      = U.inner f g := by
  have hterm : ∀ k : P.Index,
      ((P.cell k).volume : ℝ) / (U.volume : ℝ) * (P.cell k).inner f g
        = (∑ x ∈ (P.cell k).vertices, (P.cell k).vertexWeight x * (f x * g x))
            / (U.volume : ℝ) := by
    intro k
    have hv : ((P.cell k).volume : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.ne_of_gt (P.cell_volume_pos k))
    rw [Box.inner]
    field_simp
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_div,
    P.sum_cells_vertices (fun x => f x * g x), Box.inner]
  exact congrArg (· / (U.volume : ℝ)) (Finset.sum_congr rfl fun x _ => by ring)

/-- the same for the weighted edge inner product -/
theorem sum_cells_edgeInner (F G : Site d → Fin d → ℝ) :
    ∑ k : P.Index, ((P.cell k).volume : ℝ) / (U.volume : ℝ) * (P.cell k).edgeInner F G
      = U.edgeInner F G := by
  have hterm : ∀ k : P.Index,
      ((P.cell k).volume : ℝ) / (U.volume : ℝ) * (P.cell k).edgeInner F G
        = (∑ e ∈ (P.cell k).edges, (P.cell k).edgeWeight e.1 e.2 * (F e.1 e.2 * G e.1 e.2))
            / (U.volume : ℝ) := by
    intro k
    have hv : ((P.cell k).volume : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.ne_of_gt (P.cell_volume_pos k))
    rw [Box.edgeInner]
    field_simp
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_div,
    P.sum_cells_edges (fun x i => F x i * G x i), Box.edgeInner]
  exact congrArg (· / (U.volume : ℝ)) (Finset.sum_congr rfl fun e _ => by ring)

/-- the same for the bilinear form of the stream operator -/
theorem sum_cells_streamForm (κ : Site d → Fin d → Fin d → ℝ) (F G : Site d → Fin d → ℝ) :
    ∑ k : P.Index, ((P.cell k).volume : ℝ) / (U.volume : ℝ) * (P.cell k).streamForm κ F G
      = U.streamForm κ F G := by
  have hterm : ∀ k : P.Index,
      ((P.cell k).volume : ℝ) / (U.volume : ℝ) * (P.cell k).streamForm κ F G
        = (∑ p ∈ (P.cell k).plaquettes, (P.cell k).plaquetteWeight p.1 p.2.1 p.2.2 *
            (κ p.1 p.2.1 p.2.2 * (faceA F p.1 p.2.1 p.2.2 * faceB G p.1 p.2.1 p.2.2
              - faceB F p.1 p.2.1 p.2.2 * faceA G p.1 p.2.1 p.2.2))) / (U.volume : ℝ) := by
    intro k
    have hv : ((P.cell k).volume : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.ne_of_gt (P.cell_volume_pos k))
    rw [Box.streamForm]
    field_simp
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_div,
    P.sum_cells_plaquettes (fun x i j => κ x i j * (faceA F x i j * faceB G x i j
      - faceB F x i j * faceA G x i j)), Box.streamForm]
  exact congrArg (· / (U.volume : ℝ)) (Finset.sum_congr rfl fun p _ => by ring)

end Partition

end OrientedLines.Discrete
