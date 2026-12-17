module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Discrete calculus on a rectangular cell

Section 2.2 of the manuscript works on rectangular cells
`U = ∏ᵢ {aᵢ, …, aᵢ + Rᵢ}` of `ℤ^d` with weights that halve on each face, so that the weights
of a vertex, edge or plaquette add up across the cells of a partition. This file is that
setting, with nothing of the random environment in it: the cell, its weights, the normalised
inner products on vertex functions and edge fields, the discrete gradient and the weighted
adjoint of the display `(adjoint)`, the product rule `(product)`, the plaquette averages
`(faceavg)` and the bilinear form of the stream operator `(stream)`.

The two facts the rest of Section 2 rests on are here:

* `OrientedLines.Discrete.Box.edgeInner_grad`: `⟨∇f, F⟩_U = ⟨f, ∇^*F⟩_U` — the weighted
  adjoint really is the adjoint. The proof shifts each edge sum by one unit vector, which is
  where the boundary weights earn their halves.
* `OrientedLines.Discrete.Box.streamForm_skew`: the stream operator is skew-symmetric for the
  weighted edge inner product, so it contributes nothing to the energy
  (`OrientedLines.Discrete.Box.streamForm_self`).

Everything is stated for an arbitrary dimension and arbitrary coefficients: no stationarity,
no ellipticity, and no connection to the walk, exactly as the manuscript notes after the
display `(divform)`.
-/

@[expose] public section

open Finset

namespace OrientedLines.Discrete

variable {d : ℕ}

abbrev Site (d : ℕ) := Fin d → ℤ

def unit (i : Fin d) : Site d := Pi.single i 1

@[simp] theorem unit_self (i : Fin d) : unit i i = 1 := by simp [unit]

@[simp] theorem unit_of_ne {i j : Fin d} (h : j ≠ i) : unit i j = 0 := by
  simp [unit, h]

/-- a rectangular cell `∏ i {a i, …, a i + R i}` of `ℤ^d` -/
structure Box (d : ℕ) where
  corner : Fin d → ℤ
  size : Fin d → ℕ

namespace Box

variable (U : Box d)

/-- the vertices of the cell -/
noncomputable def vertices : Finset (Site d) :=
  Fintype.piFinset fun i => Finset.Icc (U.corner i) (U.corner i + U.size i)

theorem mem_vertices {x : Site d} :
    x ∈ U.vertices ↔ ∀ i, U.corner i ≤ x i ∧ x i ≤ U.corner i + U.size i := by
  simp [vertices, Fintype.mem_piFinset, Finset.mem_Icc]

/-- `|U| = ∏ i R i`, the volume of the manuscript -/
def volume : ℕ := ∏ i, U.size i

/-- one half on a face of the cell, one inside -/
noncomputable def faceWeight (x : Site d) (i : Fin d) : ℝ :=
  if x i = U.corner i ∨ x i = U.corner i + U.size i then 1 / 2 else 1

theorem faceWeight_pos (x : Site d) (i : Fin d) : 0 < U.faceWeight x i := by
  unfold faceWeight; split <;> norm_num

/-- `w_U(x)` -/
noncomputable def vertexWeight (x : Site d) : ℝ := ∏ i, U.faceWeight x i

/-- `w_U(x, i)` -/
noncomputable def edgeWeight (x : Site d) (i : Fin d) : ℝ := ∏ j ∈ ({i} : Finset (Fin d))ᶜ, U.faceWeight x j

/-- `w_U(x, i, j)` -/
noncomputable def plaquetteWeight (x : Site d) (i j : Fin d) : ℝ :=
  ∏ l ∈ ({i, j} : Finset (Fin d))ᶜ, U.faceWeight x l

theorem vertexWeight_pos (x : Site d) : 0 < U.vertexWeight x :=
  Finset.prod_pos fun i _ => U.faceWeight_pos x i

theorem vertexWeight_ne_zero (x : Site d) : U.vertexWeight x ≠ 0 :=
  ne_of_gt (U.vertexWeight_pos x)

theorem edgeWeight_pos (x : Site d) (i : Fin d) : 0 < U.edgeWeight x i :=
  Finset.prod_pos fun j _ => U.faceWeight_pos x j

/-! ### The total weight of an axis -/

/-- the face weight as a function of one coordinate -/
noncomputable def axisWeight (i : Fin d) (t : ℤ) : ℝ :=
  if t = U.corner i ∨ t = U.corner i + U.size i then 1 / 2 else 1

theorem faceWeight_eq_axisWeight (x : Site d) (i : Fin d) :
    U.faceWeight x i = U.axisWeight i (x i) := rfl

/-- **the face weights along an axis add up to the side length**: the two faces carry one
half each and the vertices between them carry one. -/
theorem sum_axisWeight (i : Fin d) (hi : 0 < U.size i) :
    ∑ t ∈ Finset.Icc (U.corner i) (U.corner i + U.size i), U.axisWeight i t
      = (U.size i : ℝ) := by
  classical
  have hab : U.corner i < U.corner i + U.size i := by
    have : (0 : ℤ) < U.size i := by exact_mod_cast hi
    omega
  have hrw : ∀ t ∈ Finset.Icc (U.corner i) (U.corner i + U.size i),
      U.axisWeight i t = 1 - (if t = U.corner i then 1 / 2 else 0)
        - (if t = U.corner i + U.size i then 1 / 2 else 0) := by
    intro t _
    unfold axisWeight
    by_cases h1 : t = U.corner i
    · rw [if_pos (Or.inl h1), if_pos h1, if_neg (by omega)]
      ring
    · by_cases h2 : t = U.corner i + U.size i
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]
        ring
      · rw [if_neg (by tauto), if_neg h1, if_neg h2]
        ring
  rw [Finset.sum_congr rfl hrw, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_ite_eq' _ (U.corner i), Finset.sum_ite_eq' _ (U.corner i + U.size i),
    if_pos (Finset.mem_Icc.2 ⟨le_refl _, le_of_lt hab⟩),
    if_pos (Finset.mem_Icc.2 ⟨le_of_lt hab, le_refl _⟩), Int.card_Icc]
  have hcard : ((U.corner i + U.size i + 1 - U.corner i).toNat : ℝ) = (U.size i : ℝ) + 1 := by
    have h : (U.corner i + U.size i + 1 - U.corner i) = (U.size i : ℤ) + 1 := by ring
    rw [h]
    have : ((U.size i : ℤ) + 1).toNat = U.size i + 1 := by omega
    rw [this]
    push_cast
    ring
  rw [nsmul_eq_mul, hcard]
  ring

/-- the edges contained in the cell: both endpoints are vertices -/
noncomputable def edges : Finset (Site d × Fin d) :=
  (U.vertices ×ˢ Finset.univ).filter fun p => p.1 + unit p.2 ∈ U.vertices

theorem mem_edges {p : Site d × Fin d} :
    p ∈ U.edges ↔ p.1 ∈ U.vertices ∧ p.1 + unit p.2 ∈ U.vertices := by
  simp [edges, Finset.mem_filter, Finset.mem_product]

/-- the edges of the cell in direction `i`, by their lower endpoint -/
noncomputable def edgeSet (i : Fin d) : Finset (Site d) :=
  U.vertices.filter fun x => x + unit i ∈ U.vertices

theorem sum_edges (g : Site d → Fin d → ℝ) :
    ∑ p ∈ U.edges, g p.1 p.2 = ∑ i, ∑ x ∈ U.edgeSet i, g x i := by
  classical
  rw [edges, Finset.sum_filter, Finset.sum_product]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by
    rw [edgeSet, Finset.sum_filter]

/-- **the weights of the vertices add up to the volume of the cell.** -/
theorem sum_vertexWeight_vertices (h : ∀ j, 0 < U.size j) :
    ∑ x ∈ U.vertices, U.vertexWeight x = (U.volume : ℝ) := by
  classical
  have hv : U.vertices = Fintype.piFinset (fun j =>
      Finset.Icc (U.corner j) (U.corner j + U.size j)) := by
    ext x
    rw [mem_vertices, Fintype.mem_piFinset]
    exact forall_congr' fun j => by rw [Finset.mem_Icc]
  have hsum : ∀ x : Site d, U.vertexWeight x = ∏ j, U.axisWeight j (x j) := fun _ => rfl
  rw [hv, Finset.sum_congr rfl (fun x _ => hsum x),
    ← Finset.prod_univ_sum (fun j : Fin d => Finset.Icc (U.corner j) (U.corner j + U.size j))
      (fun (j : Fin d) (s : ℤ) => U.axisWeight j s)]
  rw [volume, Nat.cast_prod]
  exact Finset.prod_congr rfl fun j _ => U.sum_axisWeight j (h j)

/-- the edges of the cell in one direction, as a product of intervals -/
theorem edgeSet_eq (i : Fin d) :
    U.edgeSet i = Fintype.piFinset (fun j =>
      if j = i then Finset.Icc (U.corner i) (U.corner i + U.size i - 1)
      else Finset.Icc (U.corner j) (U.corner j + U.size j)) := by
  classical
  ext x
  simp only [edgeSet, Finset.mem_filter, Fintype.mem_piFinset, mem_vertices]
  constructor
  · rintro ⟨h1, h2⟩
    intro j
    rcases eq_or_ne j i with rfl | hji
    · rw [if_pos rfl, Finset.mem_Icc]
      have := h2 j
      simp only [Pi.add_apply, unit_self] at this
      exact ⟨(h1 j).1, by omega⟩
    · rw [if_neg hji, Finset.mem_Icc]
      exact h1 j
  · intro h
    constructor
    · intro j
      rcases eq_or_ne j i with rfl | hji
      · have := h j
        rw [if_pos rfl, Finset.mem_Icc] at this
        exact ⟨this.1, by omega⟩
      · have := h j
        rw [if_neg hji, Finset.mem_Icc] at this
        exact this
    · intro j
      rcases eq_or_ne j i with rfl | hji
      · have := h j
        rw [if_pos rfl, Finset.mem_Icc] at this
        simp only [Pi.add_apply, unit_self]
        omega
      · have := h j
        rw [if_neg hji, Finset.mem_Icc] at this
        simp only [Pi.add_apply, unit_of_ne hji]
        omega

/-- **the weights of the edges in one direction add up to the volume of the cell.** -/
theorem sum_edgeWeight_edgeSet (i : Fin d) (h : ∀ j, 0 < U.size j) :
    ∑ x ∈ U.edgeSet i, U.edgeWeight x i = (U.volume : ℝ) := by
  classical
  have hw : ∀ x : Site d,
      U.edgeWeight x i = ∏ j, (if j = i then (1 : ℝ) else U.axisWeight j (x j)) := by
    intro x
    rw [edgeWeight, ← Finset.prod_compl_mul_prod ({i} : Finset (Fin d)), Finset.prod_singleton,
      if_pos rfl, mul_one]
    exact Finset.prod_congr rfl fun j hj => by
      rw [if_neg (by simpa using hj), faceWeight_eq_axisWeight]
  rw [U.edgeSet_eq i, Finset.sum_congr rfl fun x _ => hw x,
    ← Finset.prod_univ_sum (fun j : Fin d =>
        if j = i then Finset.Icc (U.corner i) (U.corner i + U.size i - 1)
        else Finset.Icc (U.corner j) (U.corner j + U.size j))
      (fun (j : Fin d) (s : ℤ) => if j = i then (1 : ℝ) else U.axisWeight j s)]
  rw [volume, Nat.cast_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases eq_or_ne j i with rfl | hji
  · rw [if_pos rfl, Finset.sum_congr rfl fun s _ => (if_pos rfl : (if j = j then (1:ℝ) else
      U.axisWeight j s) = 1), Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    have hj : (0 : ℤ) < U.size j := by exact_mod_cast h j
    have : (U.corner j + U.size j - 1 + 1 - U.corner j).toNat = U.size j := by omega
    rw [this]
  · rw [if_neg hji, Finset.sum_congr rfl fun s _ =>
      (if_neg hji : (if j = i then (1:ℝ) else U.axisWeight j s) = U.axisWeight j s),
      U.sum_axisWeight j (h j)]

/-- `⟨f, g⟩_U` -/
noncomputable def inner (f g : Site d → ℝ) : ℝ :=
  (∑ x ∈ U.vertices, U.vertexWeight x * f x * g x) / U.volume

/-- `⟨F, Q⟩_U` on edge fields -/
noncomputable def edgeInner (F Q : Site d → Fin d → ℝ) : ℝ :=
  (∑ p ∈ U.edges, U.edgeWeight p.1 p.2 * F p.1 p.2 * Q p.1 p.2) / U.volume

theorem edgeInner_congr_left {F F' G : Site d → Fin d → ℝ}
    (h : ∀ e ∈ U.edges, F e.1 e.2 = F' e.1 e.2) : U.edgeInner F G = U.edgeInner F' G := by
  unfold edgeInner
  exact congrArg (· / (U.volume : ℝ)) (Finset.sum_congr rfl fun e he => by rw [h e he])

theorem edgeInner_congr_right {F G G' : Site d → Fin d → ℝ}
    (h : ∀ e ∈ U.edges, G e.1 e.2 = G' e.1 e.2) : U.edgeInner F G = U.edgeInner F G' := by
  unfold edgeInner
  exact congrArg (· / (U.volume : ℝ)) (Finset.sum_congr rfl fun e he => by rw [h e he])

/-- the weighted adjoint `∇^*` of the manuscript's `(adjoint)` -/
noncomputable def adjDiv (F : Site d → Fin d → ℝ) (x : Site d) : ℝ :=
  ((∑ i, if x - unit i ∈ U.vertices then U.edgeWeight (x - unit i) i * F (x - unit i) i else 0)
    - ∑ i, if x + unit i ∈ U.vertices then U.edgeWeight x i * F x i else 0)
  / U.vertexWeight x

end Box

/-- the discrete gradient `∇_i f(x) = f(x + e_i) - f(x)` -/
def grad (f : Site d → ℝ) (x : Site d) (i : Fin d) : ℝ := f (x + unit i) - f x

namespace Box
variable (U : Box d)

theorem grad_add (f g : Site d → ℝ) : grad (f + g) = grad f + grad g := by
  funext x i
  simp only [grad, Pi.add_apply]
  ring

theorem adjDiv_add (F G : Site d → Fin d → ℝ) (x : Site d) :
    U.adjDiv (F + G) x = U.adjDiv F x + U.adjDiv G x := by
  classical
  unfold adjDiv
  rw [← add_div]
  congr 1
  have h1 : (∑ i, if x - unit i ∈ U.vertices then
        U.edgeWeight (x - unit i) i * (F + G) (x - unit i) i else 0)
      = (∑ i, if x - unit i ∈ U.vertices then
          U.edgeWeight (x - unit i) i * F (x - unit i) i else 0)
        + ∑ i, if x - unit i ∈ U.vertices then
          U.edgeWeight (x - unit i) i * G (x - unit i) i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · simp only [Pi.add_apply]; ring
    · ring
  have h2 : (∑ i, if x + unit i ∈ U.vertices then U.edgeWeight x i * (F + G) x i else 0)
      = (∑ i, if x + unit i ∈ U.vertices then U.edgeWeight x i * F x i else 0)
        + ∑ i, if x + unit i ∈ U.vertices then U.edgeWeight x i * G x i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · simp only [Pi.add_apply]; ring
    · ring
  rw [h1, h2]
  ring

theorem adjDiv_sub (F G : Site d → Fin d → ℝ) (x : Site d) :
    U.adjDiv (F - G) x = U.adjDiv F x - U.adjDiv G x := by
  have hneg : ∀ H : Site d → Fin d → ℝ, U.adjDiv (-H) x = -U.adjDiv H x := by
    intro H
    classical
    unfold adjDiv
    rw [← neg_div]
    congr 1
    have e1 : (∑ i, if x - unit i ∈ U.vertices then
          U.edgeWeight (x - unit i) i * (-H) (x - unit i) i else 0)
        = -∑ i, if x - unit i ∈ U.vertices then
          U.edgeWeight (x - unit i) i * H (x - unit i) i else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split
      · simp only [Pi.neg_apply]; ring
      · ring
    have e2 : (∑ i, if x + unit i ∈ U.vertices then U.edgeWeight x i * (-H) x i else 0)
        = -∑ i, if x + unit i ∈ U.vertices then U.edgeWeight x i * H x i else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split
      · simp only [Pi.neg_apply]; ring
      · ring
    rw [e1, e2]
    ring
  rw [sub_eq_add_neg, U.adjDiv_add, hneg]
  ring

/-- the divergence at a vertex of the cell sees the field only on the edges of the cell -/
theorem adjDiv_congr {F G : Site d → Fin d → ℝ} (h : ∀ e ∈ U.edges, F e.1 e.2 = G e.1 e.2)
    {x : Site d} (hx : x ∈ U.vertices) : U.adjDiv F x = U.adjDiv G x := by
  classical
  unfold adjDiv
  congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : x - unit i ∈ U.vertices
    · rw [if_pos h1, if_pos h1, h (x - unit i, i) (U.mem_edges.2 ⟨h1, by simpa using hx⟩)]
    · rw [if_neg h1, if_neg h1]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h2 : x + unit i ∈ U.vertices
    · rw [if_pos h2, if_pos h2, h (x, i) (U.mem_edges.2 ⟨hx, h2⟩)]
    · rw [if_neg h2, if_neg h2]

/-- a double sum over the cell, with the second index filtered, as a sum over directions -/
theorem sum_vertices_sum_filter (P : Fin d → Site d → Prop) [∀ i x, Decidable (P i x)]
    (g : Site d → Fin d → ℝ) :
    (∑ x ∈ U.vertices, ∑ i, if P i x then g x i else 0)
      = ∑ i, ∑ x ∈ U.vertices.filter (P i), g x i := by
  classical
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm

/-- **`∇` and `∇^*` are adjoint for the weighted inner products on a cell.**
This is the display `(adjoint)` of the manuscript. -/
theorem edgeInner_grad (f : Site d → ℝ) (F : Site d → Fin d → ℝ) :
    U.edgeInner (grad f) F = U.inner f (U.adjDiv F) := by
  classical
  unfold edgeInner inner
  congr 1
  have hvertex : ∑ x ∈ U.vertices, U.vertexWeight x * f x * U.adjDiv F x
      = ∑ x ∈ U.vertices,
          ((∑ i, if x - unit i ∈ U.vertices then
              U.edgeWeight (x - unit i) i * F (x - unit i) i * f x else 0)
            - ∑ i, if x + unit i ∈ U.vertices then U.edgeWeight x i * F x i * f x else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hw := U.vertexWeight_ne_zero x
    have cancel : ∀ w a b : ℝ, w ≠ 0 → w * a * (b / w) = a * b := by
      intro w a b hw
      field_simp
    unfold adjDiv
    rw [cancel _ _ _ hw, mul_sub, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : x - unit i ∈ U.vertices <;> by_cases h2 : x + unit i ∈ U.vertices <;>
      simp [h1, h2] <;> ring
  rw [hvertex, Finset.sum_sub_distrib,
    sum_vertices_sum_filter U (fun i x => x - unit i ∈ U.vertices)
      (fun x i => U.edgeWeight (x - unit i) i * F (x - unit i) i * f x),
    sum_vertices_sum_filter U (fun i x => x + unit i ∈ U.vertices)
      (fun x i => U.edgeWeight x i * F x i * f x),
    sum_edges U (fun x i => U.edgeWeight x i * grad f x i * F x i)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hshift : ∑ x ∈ U.vertices.filter (fun x => x - unit i ∈ U.vertices),
        U.edgeWeight (x - unit i) i * F (x - unit i) i * f x
      = ∑ y ∈ U.edgeSet i, U.edgeWeight y i * F y i * f (y + unit i) := by
    refine Finset.sum_nbij' (fun x => x - unit i) (fun y => y + unit i) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [edgeSet, Finset.mem_filter]
      exact ⟨hx.2, by simpa using hx.1⟩
    · intro y hy
      rw [edgeSet, Finset.mem_filter] at hy
      rw [Finset.mem_filter]
      exact ⟨hy.2, by simpa using hy.1⟩
    · intro x _; simp
    · intro y _; simp
    · intro x hx
      rw [Finset.mem_filter] at hx
      congr 2
      simp
  rw [hshift, edgeSet, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold grad
  ring

/-! ### Interior vertices -/

/-- the vertices that are on no face of the cell -/
noncomputable def interior : Finset (Site d) :=
  U.vertices.filter fun x => ∀ i, U.corner i < x i ∧ x i < U.corner i + U.size i

theorem mem_interior {x : Site d} :
    x ∈ U.interior ↔ ∀ i, U.corner i < x i ∧ x i < U.corner i + U.size i := by
  classical
  rw [interior, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  rw [mem_vertices]
  exact fun i => ⟨le_of_lt (h i).1, le_of_lt (h i).2⟩

theorem faceWeight_interior {x : Site d} (hx : x ∈ U.interior) (i : Fin d) :
    U.faceWeight x i = 1 := by
  rw [mem_interior] at hx
  unfold faceWeight
  rw [if_neg]
  rintro (h | h)
  · exact absurd h (ne_of_gt (hx i).1)
  · exact absurd h (ne_of_lt (hx i).2)

theorem vertexWeight_interior {x : Site d} (hx : x ∈ U.interior) : U.vertexWeight x = 1 := by
  unfold vertexWeight
  exact Finset.prod_eq_one fun i _ => U.faceWeight_interior hx i

theorem edgeWeight_interior {x : Site d} (hx : x ∈ U.interior) (i : Fin d) :
    U.edgeWeight x i = 1 := by
  unfold edgeWeight
  exact Finset.prod_eq_one fun j _ => U.faceWeight_interior hx j

theorem mem_vertices_of_interior_add {x : Site d} (hx : x ∈ U.interior) (i : Fin d)
    (s : ℤ) (hs : s = 1 ∨ s = -1) : x + s • unit i ∈ U.vertices := by
  rw [mem_interior] at hx
  rw [mem_vertices]
  intro j
  by_cases hj : j = i
  · subst hj
    have h := hx j
    rcases hs with rfl | rfl <;>
      · simp only [Pi.add_apply, Pi.smul_apply, unit_self, smul_eq_mul, mul_one]
        omega
  · have h := hx j
    simp only [Pi.add_apply, Pi.smul_apply, unit_of_ne hj, smul_eq_mul, mul_zero, add_zero]
    omega

theorem sub_unit_mem_vertices {x : Site d} (hx : x ∈ U.interior) (i : Fin d) :
    x - unit i ∈ U.vertices := by
  have h := U.mem_vertices_of_interior_add hx i (-1) (Or.inr rfl)
  simpa [sub_eq_add_neg] using h

theorem add_unit_mem_vertices {x : Site d} (hx : x ∈ U.interior) (i : Fin d) :
    x + unit i ∈ U.vertices := by
  have h := U.mem_vertices_of_interior_add hx i 1 (Or.inl rfl)
  simpa using h

theorem edgeWeight_sub_unit {x : Site d} (hx : x ∈ U.interior) (i : Fin d) :
    U.edgeWeight (x - unit i) i = 1 := by
  rw [mem_interior] at hx
  unfold edgeWeight
  refine Finset.prod_eq_one fun j hj => ?_
  have hji : j ≠ i := by simpa using hj
  have hx' : (x - unit i) j = x j := by simp [unit_of_ne hji]
  unfold faceWeight
  rw [hx', if_neg]
  rintro (h | h)
  · exact absurd h (ne_of_gt (hx j).1)
  · exact absurd h (ne_of_lt (hx j).2)

/-- **At an interior vertex the weighted adjoint is the full-lattice adjoint.** -/
theorem adjDiv_interior {x : Site d} (hx : x ∈ U.interior) (F : Site d → Fin d → ℝ) :
    U.adjDiv F x = ∑ i, (F (x - unit i) i - F x i) := by
  classical
  have h1 : (∑ i, if x - unit i ∈ U.vertices then
      U.edgeWeight (x - unit i) i * F (x - unit i) i else 0) = ∑ i, F (x - unit i) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_pos (U.sub_unit_mem_vertices hx i), U.edgeWeight_sub_unit hx i, one_mul]
  have h2 : (∑ i, if x + unit i ∈ U.vertices then U.edgeWeight x i * F x i else 0)
      = ∑ i, F x i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_pos (U.add_unit_mem_vertices hx i), U.edgeWeight_interior hx i, one_mul]
  unfold adjDiv
  rw [U.vertexWeight_interior hx, div_one, h1, h2, ← Finset.sum_sub_distrib]

/-- a plaquette weighs at most twice an edge it contains -/
theorem plaquetteWeight_le {x : Site d} {i j : Fin d} (hij : i ≠ j) :
    U.plaquetteWeight x i j ≤ 2 * U.edgeWeight x i := by
  classical
  have hsplit : U.edgeWeight x i = U.faceWeight x j * U.plaquetteWeight x i j := by
    unfold edgeWeight plaquetteWeight
    rw [show ({i} : Finset (Fin d))ᶜ = insert j (({i, j} : Finset (Fin d))ᶜ) by
      ext l
      by_cases hl : l = j
      · subst hl; simp [Ne.symm hij]
      · simp [hl]]
    rw [Finset.prod_insert (by simp)]
  have hf : (1 : ℝ) / 2 ≤ U.faceWeight x j := by
    unfold faceWeight; split <;> norm_num
  have hp : 0 < U.plaquetteWeight x i j :=
    Finset.prod_pos fun l _ => U.faceWeight_pos x l
  rw [hsplit]
  nlinarith

/-! ### Solenoidal fields -/

theorem inner_comm (f g : Site d → ℝ) : U.inner f g = U.inner g f := by
  unfold inner
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

theorem edgeInner_comm (F Q : Site d → Fin d → ℝ) : U.edgeInner F Q = U.edgeInner Q F := by
  unfold edgeInner
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

theorem volume_pos_iff : 0 < U.volume ↔ ∀ i, 0 < U.size i := by
  unfold volume
  constructor
  · intro h i
    by_contra hi
    rw [Nat.not_lt, Nat.le_zero] at hi
    exact absurd h (by simp [Finset.prod_eq_zero (Finset.mem_univ i) hi])
  · exact fun h => Finset.prod_pos fun i _ => h i

/-- **the solenoidal fields are those the weighted adjoint annihilates on the cell**:
`L²_{sol,0}(U) = {g : ∇^*g = 0 on U}`, the characterisation of Section 2.3. -/
theorem forall_edgeInner_grad_eq_zero_iff (hU : 0 < U.volume) (G : Site d → Fin d → ℝ) :
    (∀ f : Site d → ℝ, U.edgeInner G (grad f) = 0) ↔ ∀ x ∈ U.vertices, U.adjDiv G x = 0 := by
  classical
  have hvol : ((U.volume : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hU)
  constructor
  · intro h y hy
    have hf := h (fun z => if z = y then 1 else 0)
    rw [edgeInner_comm, U.edgeInner_grad] at hf
    unfold inner at hf
    rw [div_eq_zero_iff] at hf
    rcases hf with hf | hf
    · rw [Finset.sum_eq_single y] at hf
      · simpa [U.vertexWeight_ne_zero y] using hf
      · intro b _ hb
        simp [hb]
      · intro hy'
        exact absurd hy hy'
    · exact absurd hf hvol
  · intro h f
    rw [edgeInner_comm, U.edgeInner_grad]
    unfold inner
    rw [div_eq_zero_iff]
    left
    exact Finset.sum_eq_zero fun x hx => by rw [h x hx, mul_zero]

/-! ### Boundary values and lines -/

/-- the vertices on at least one face of the cell -/
noncomputable def boundary : Finset (Site d) :=
  U.vertices.filter fun x => ∃ i, x i = U.corner i ∨ x i = U.corner i + U.size i

theorem mem_boundary {x : Site d} (hx : x ∈ U.vertices)
    (h : ∃ i, x i = U.corner i ∨ x i = U.corner i + U.size i) : x ∈ U.boundary := by
  classical
  rw [boundary, Finset.mem_filter]
  exact ⟨hx, h⟩

/-- the lower face of the cell in direction `i` -/
noncomputable def base (i : Fin d) : Finset (Site d) :=
  U.vertices.filter fun y => y i = U.corner i

theorem edgeWeight_add_zsmul (x : Site d) (i : Fin d) (k : ℤ) :
    U.edgeWeight (x + k • unit i) i = U.edgeWeight x i := by
  unfold edgeWeight
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := by simpa using hj
  have hcoord : (x + k • unit i) j = x j := by simp [unit_of_ne hji]
  unfold faceWeight
  rw [hcoord]

theorem mem_edgeSet_iff {x : Site d} {i : Fin d} :
    x ∈ U.edgeSet i ↔ x ∈ U.vertices ∧ x + unit i ∈ U.vertices := by
  classical
  rw [edgeSet, Finset.mem_filter]

theorem mem_vertices_add_zsmul {y : Site d} (hy : y ∈ U.vertices) (i : Fin d) {k : ℤ}
    (hk0 : 0 ≤ k) (hk : y i + k ≤ U.corner i + U.size i) : y + k • unit i ∈ U.vertices := by
  rw [mem_vertices] at hy ⊢
  intro j
  by_cases hj : j = i
  · subst hj
    have h := hy j
    simp only [Pi.add_apply, Pi.smul_apply, unit_self, smul_eq_mul, mul_one]
    omega
  · have h := hy j
    simpa [unit_of_ne hj] using h

/-- the edges of a line in direction `i`, indexed by their position along it -/
theorem sum_edgeSet_line (i : Fin d) (g : Site d → ℝ) :
    ∑ x ∈ U.edgeSet i, g x
      = ∑ y ∈ U.base i, ∑ k ∈ Finset.range (U.size i), g (y + (k : ℤ) • unit i) := by
  classical
  have hinv : ∀ x ∈ U.edgeSet i,
      Function.update x i (U.corner i) + ((x i - U.corner i).toNat : ℤ) • unit i = x := by
    intro x hx
    simp only [mem_edgeSet_iff, mem_vertices] at hx
    have hi := hx.1 i
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, unit_self, smul_eq_mul,
        mul_one]
      omega
    · simp [Function.update_of_ne hj, unit_of_ne hj]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (Function.update x i (U.corner i), (x i - U.corner i).toNat))
    (fun p => p.1 + (p.2 : ℤ) • unit i) ?_ ?_ (fun x hx => hinv x hx) ?_
    (fun x hx => by rw [hinv x hx])
  · rintro x hx
    simp only [mem_edgeSet_iff, mem_vertices] at hx
    have hi := hx.1 i
    have hi' := hx.2 i
    simp only [Pi.add_apply, unit_self] at hi'
    rw [Finset.mem_product]
    refine ⟨?_, ?_⟩
    · rw [base, Finset.mem_filter]
      refine ⟨?_, by simp⟩
      rw [mem_vertices]
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using hx.1 j
    · rw [Finset.mem_range]
      omega
  · rintro ⟨y, k⟩ hp
    simp only [Finset.mem_product, base, Finset.mem_filter, Finset.mem_range] at hp
    have hy := hp.1.1
    have hyi := hp.1.2
    have hk := hp.2
    rw [mem_edgeSet_iff]
    constructor
    · refine U.mem_vertices_add_zsmul hy i (by positivity) ?_
      rw [hyi]
      omega
    · have hstep : y + (k : ℤ) • unit i + unit i = y + ((k : ℤ) + 1) • unit i := by
        rw [add_smul, one_smul]
        abel
      rw [hstep]
      refine U.mem_vertices_add_zsmul hy i (by positivity) ?_
      rw [hyi]
      omega
  · rintro ⟨y, k⟩ hp
    simp only [Finset.mem_product, base, Finset.mem_filter, Finset.mem_range] at hp
    have hyi := hp.1.2
    refine Prod.ext ?_ ?_
    · funext j
      by_cases hj : j = i
      · subst hj; simpa using hyi.symm
      · simp [Function.update_of_ne hj, unit_of_ne hj]
    · show ((y + (k : ℤ) • unit i) i - U.corner i).toNat = k
      simp only [Pi.add_apply, Pi.smul_apply, unit_self, smul_eq_mul, mul_one, hyi]
      omega

theorem mem_base_mem_boundary {i : Fin d} {y : Site d} (hy : y ∈ U.base i) :
    y ∈ U.boundary := by
  classical
  rw [base, Finset.mem_filter] at hy
  exact U.mem_boundary hy.1 ⟨i, Or.inl hy.2⟩

/-- **A zero-boundary potential has mean-zero gradient**: for each direction the weighted
gradients along every line of the cell telescope to the difference of two boundary values.
This is the display before `L²_{pot,0}` in Section 2.3. -/
theorem sum_edgeSet_grad_eq_zero {u : Site d → ℝ} (hu : ∀ x ∈ U.boundary, u x = 0)
    (i : Fin d) : ∑ x ∈ U.edgeSet i, U.edgeWeight x i * grad u x i = 0 := by
  classical
  rw [U.sum_edgeSet_line i (fun x => U.edgeWeight x i * grad u x i)]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hyv : y ∈ U.vertices := by
    rw [base, Finset.mem_filter] at hy; exact hy.1
  have hyi : y i = U.corner i := by
    rw [base, Finset.mem_filter] at hy; exact hy.2
  set f : ℕ → ℝ := fun k => u (y + (k : ℤ) • unit i) with hf
  have hterm : ∀ k ∈ Finset.range (U.size i),
      U.edgeWeight (y + (k : ℤ) • unit i) i * grad u (y + (k : ℤ) • unit i) i
        = U.edgeWeight y i * (f (k + 1) - f k) := by
    intro k _
    rw [U.edgeWeight_add_zsmul y i k]
    congr 1
    unfold grad
    congr 2
    push_cast
    rw [add_smul, one_smul]
    abel
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_range_sub]
  have hzero : f 0 = 0 := by
    simp only [hf, Nat.cast_zero, zero_smul, add_zero]
    exact hu y (U.mem_base_mem_boundary hy)
  have htop : f (U.size i) = 0 := by
    refine hu _ (U.mem_boundary ?_ ⟨i, Or.inr ?_⟩)
    · refine U.mem_vertices_add_zsmul hyv i (by positivity) ?_
      rw [hyi]
    · simp only [Pi.add_apply, Pi.smul_apply, unit_self, smul_eq_mul, mul_one, hyi]
  rw [hzero, htop, sub_zero, mul_zero]

/-- `(⟨F⟩_U)_i`, the mean of an edge field in direction `i` -/
noncomputable def edgeMean (F : Site d → Fin d → ℝ) (i : Fin d) : ℝ :=
  (∑ x ∈ U.edgeSet i, U.edgeWeight x i * F x i) / U.volume

theorem edgeMean_add (F G : Site d → Fin d → ℝ) (i : Fin d) :
    U.edgeMean (F + G) i = U.edgeMean F i + U.edgeMean G i := by
  unfold edgeMean
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by simp only [Pi.add_apply]; ring

theorem edgeMean_sub (F G : Site d → Fin d → ℝ) (i : Fin d) :
    U.edgeMean (F - G) i = U.edgeMean F i - U.edgeMean G i := by
  unfold edgeMean
  rw [← sub_div]
  congr 1
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by simp only [Pi.sub_apply]; ring

theorem edgeMean_eq_zero_of_eq_zero_on_edges {F : Site d → Fin d → ℝ} (i : Fin d)
    (hF : ∀ x ∈ U.edgeSet i, F x i = 0) : U.edgeMean F i = 0 := by
  unfold edgeMean
  rw [Finset.sum_congr rfl fun x hx => by rw [hF x hx, mul_zero], Finset.sum_const_zero,
    zero_div]

/-- **the mean of a field that is constant along an axis is that constant** -/
theorem edgeMean_of_const (h : ∀ j, 0 < U.size j) {F : Site d → Fin d → ℝ} {c : ℝ}
    (i : Fin d) (hF : ∀ x, F x i = c) : U.edgeMean F i = c := by
  have hvol : ((U.volume : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.ne_of_gt (U.volume_pos_iff.2 h))
  unfold edgeMean
  rw [Finset.sum_congr rfl fun x _ => by rw [hF x], ← Finset.sum_mul,
    U.sum_edgeWeight_edgeSet i h, mul_comm, mul_div_assoc, div_self hvol, mul_one]

/-- `⟨∇u⟩_U = 0` for every zero-boundary potential -/
theorem edgeMean_grad_eq_zero {u : Site d → ℝ} (hu : ∀ x ∈ U.boundary, u x = 0) (i : Fin d) :
    U.edgeMean (grad u) i = 0 := by
  unfold edgeMean
  rw [U.sum_edgeSet_grad_eq_zero hu i, zero_div]

end Box

/-- the midpoint value `f_e = (f(x) + f(x + e_i))/2` of the manuscript -/
noncomputable def edgeAvg (f : Site d → ℝ) (x : Site d) (i : Fin d) : ℝ := (f x + f (x + unit i)) / 2

/-- **the discrete product rule** `∇_i(fh) = f_e ∇_i h + h_e ∇_i f`, the display `(product)`. -/
theorem grad_mul (f h : Site d → ℝ) (x : Site d) (i : Fin d) :
    grad (fun y => f y * h y) x i = edgeAvg f x i * grad h x i + edgeAvg h x i * grad f x i := by
  unfold grad edgeAvg
  ring

/-- the plaquette averages `a_f(F)` and `b_f(F)` of the display `(faceavg)` -/
noncomputable def faceA (F : Site d → Fin d → ℝ) (x : Site d) (i j : Fin d) : ℝ :=
  (F x i + F (x + unit j) i) / 2

noncomputable def faceB (F : Site d → Fin d → ℝ) (x : Site d) (i j : Fin d) : ℝ :=
  (F x j + F (x + unit i) j) / 2

namespace Box
variable (U : Box d)

/-- the plaquettes `(x, i, j)` with `i < j` contained in the cell -/
noncomputable def plaquettes : Finset (Site d × Fin d × Fin d) :=
  (U.vertices ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun p =>
    p.2.1 < p.2.2 ∧ p.1 + unit p.2.1 ∈ U.vertices ∧ p.1 + unit p.2.2 ∈ U.vertices
      ∧ p.1 + unit p.2.1 + unit p.2.2 ∈ U.vertices

theorem mem_plaquettes {p : Site d × Fin d × Fin d} :
    p ∈ U.plaquettes ↔ p.1 ∈ U.vertices ∧ p.2.1 < p.2.2 ∧ p.1 + unit p.2.1 ∈ U.vertices
      ∧ p.1 + unit p.2.2 ∈ U.vertices ∧ p.1 + unit p.2.1 + unit p.2.2 ∈ U.vertices := by
  classical
  simp only [plaquettes, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]

/-- the bilinear form of the stream operator, the display `(stream)` -/
noncomputable def streamForm (κ : Site d → Fin d → Fin d → ℝ)
    (F Q : Site d → Fin d → ℝ) : ℝ :=
  (∑ p ∈ U.plaquettes, U.plaquetteWeight p.1 p.2.1 p.2.2 * κ p.1 p.2.1 p.2.2 *
      (faceA F p.1 p.2.1 p.2.2 * faceB Q p.1 p.2.1 p.2.2
        - faceB F p.1 p.2.1 p.2.2 * faceA Q p.1 p.2.1 p.2.2)) / U.volume

/-- **the stream operator is skew-symmetric** for the weighted edge inner product. -/
theorem streamForm_skew (κ : Site d → Fin d → Fin d → ℝ) (F Q : Site d → Fin d → ℝ) :
    U.streamForm κ F Q = -U.streamForm κ Q F := by
  unfold streamForm
  rw [← neg_div]
  congr 1
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

@[simp] theorem streamForm_self (κ : Site d → Fin d → Fin d → ℝ) (F : Site d → Fin d → ℝ) :
    U.streamForm κ F F = 0 := by
  have h := U.streamForm_skew κ F F
  linarith

end Box

end OrientedLines.Discrete
