module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import OrientedLines.Discrete.Subspaces

/-!
# The one-dimensional discrete Poincaré inequality

Lemma 4.3 and Proposition 5.2 bound the minimizing potentials by "zero-boundary Poincaré",
applied along the lines of a cell. The content of that inequality is one-dimensional: a
sequence vanishing at one end is controlled by its increments, by telescoping and
Cauchy–Schwarz.

That is what this module proves, in the two forms the application needs: the pointwise bound
on a single value, and the bound on the sum of the squares along the whole line.

## Main results

* `OrientedLines.Discrete.sq_le_mul_sum_sq`: `|f n|² ≤ N ∑_{t<N} |f(t+1) - f(t)|²`.
* `OrientedLines.Discrete.sum_sq_le_mul_sum_sq`: the same summed along the line.
* `OrientedLines.Discrete.Box.sum_vertices_eq_sum_lowerFace`: a sum over the vertices of a
  cell splits along the lines in a fixed direction.
* `OrientedLines.Discrete.Box.sum_sq_le_of_zeroBoundary`: hence the inequality on a cell, with
  the square of the side length in that direction.
-/

@[expose] public section

namespace OrientedLines.Discrete

/-- **the one-dimensional discrete Poincaré inequality**: a sequence vanishing at `0` is
bounded at every point of `[0,N]` by the sum of the squares of its increments, by telescoping
and Cauchy–Schwarz. -/
theorem sq_le_mul_sum_sq {f : ℕ → ℝ} (hf : f 0 = 0) {n N : ℕ} (hn : n ≤ N) :
    (f n) ^ 2 ≤ (N : ℝ) * ∑ t ∈ Finset.range N, (f (t + 1) - f t) ^ 2 := by
  have htel : f n = ∑ t ∈ Finset.range n, (f (t + 1) - f t) := by
    rw [Finset.sum_range_sub, hf, sub_zero]
  have hcs : (∑ t ∈ Finset.range n, (f (t + 1) - f t)) ^ 2
      ≤ (n : ℝ) * ∑ t ∈ Finset.range n, (f (t + 1) - f t) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range n)
      (f := fun t => f (t + 1) - f t)
  have hmono : (∑ t ∈ Finset.range n, (f (t + 1) - f t) ^ 2)
      ≤ ∑ t ∈ Finset.range N, (f (t + 1) - f t) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun t _ _ => sq_nonneg _)
  have hnn : (0:ℝ) ≤ ∑ t ∈ Finset.range n, (f (t + 1) - f t) ^ 2 :=
    Finset.sum_nonneg fun t _ => sq_nonneg _
  have hcast : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have hnnn : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc (f n) ^ 2 = (∑ t ∈ Finset.range n, (f (t + 1) - f t)) ^ 2 := by rw [htel]
    _ ≤ (n : ℝ) * ∑ t ∈ Finset.range n, (f (t + 1) - f t) ^ 2 := hcs
    _ ≤ (N : ℝ) * ∑ t ∈ Finset.range N, (f (t + 1) - f t) ^ 2 := by
        exact mul_le_mul hcast hmono hnn (le_trans hnnn hcast)

/-- **the same summed along the line**, which is the form in which the inequality enters an
energy estimate. -/
theorem sum_sq_le_mul_sum_sq {f : ℕ → ℝ} (hf : f 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (f n) ^ 2
      ≤ (N : ℝ) * (N + 1) * ∑ t ∈ Finset.range N, (f (t + 1) - f t) ^ 2 := by
  have hbd : ∀ n ∈ Finset.range (N + 1),
      (f n) ^ 2 ≤ (N : ℝ) * ∑ t ∈ Finset.range N, (f (t + 1) - f t) ^ 2 := by
    intro n hn
    exact sq_le_mul_sum_sq hf (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  calc ∑ n ∈ Finset.range (N + 1), (f n) ^ 2
      ≤ ∑ _n ∈ Finset.range (N + 1),
          (N : ℝ) * ∑ t ∈ Finset.range N, (f (t + 1) - f t) ^ 2 :=
        Finset.sum_le_sum hbd
    _ = (N : ℝ) * (N + 1) * ∑ t ∈ Finset.range N, (f (t + 1) - f t) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

namespace Box

variable {d : ℕ} (U : Box d)

/-- the lower face of the cell in the direction `i₀` -/
noncomputable def lowerFace (i₀ : Fin d) : Finset (Site d) :=
  U.vertices.filter fun x => x i₀ = U.corner i₀

/-- the point of a line of the cell at height `t` -/
def liftAt (i₀ : Fin d) (y : Site d) (t : ℕ) : Site d :=
  Function.update y i₀ (U.corner i₀ + t)

theorem liftAt_self (i₀ : Fin d) (y : Site d) (t : ℕ) :
    U.liftAt i₀ y t i₀ = U.corner i₀ + t := by simp [liftAt]

theorem liftAt_of_ne {i₀ j : Fin d} (h : j ≠ i₀) (y : Site d) (t : ℕ) :
    U.liftAt i₀ y t j = y j := by simp [liftAt, Function.update_of_ne h]

/-- the projection of a vertex to the lower face -/
def proj (i₀ : Fin d) (x : Site d) : Site d := Function.update x i₀ (U.corner i₀)

theorem liftAt_proj (i₀ : Fin d) {x : Site d} (hx : x ∈ U.vertices) :
    U.liftAt i₀ (U.proj i₀ x) ((x i₀ - U.corner i₀).toNat) = x := by
  have hb := U.mem_vertices.1 hx i₀
  funext j
  by_cases hj : j = i₀
  · subst hj
    rw [liftAt_self]
    have : ((x j - U.corner j).toNat : ℤ) = x j - U.corner j := Int.toNat_of_nonneg (by omega)
    omega
  · rw [U.liftAt_of_ne hj, proj, Function.update_of_ne hj]

theorem proj_mem_lowerFace (i₀ : Fin d) {x : Site d} (hx : x ∈ U.vertices) :
    U.proj i₀ x ∈ U.lowerFace i₀ := by
  rw [lowerFace, Finset.mem_filter]
  refine ⟨?_, by simp [proj]⟩
  rw [U.mem_vertices]
  intro j
  by_cases hj : j = i₀
  · subst hj
    rw [proj, Function.update_self]
    have := U.mem_vertices.1 hx j
    omega
  · rw [proj, Function.update_of_ne hj]
    exact U.mem_vertices.1 hx j

theorem toNat_le (i₀ : Fin d) {x : Site d} (hx : x ∈ U.vertices) :
    (x i₀ - U.corner i₀).toNat ≤ U.size i₀ := by
  have := U.mem_vertices.1 hx i₀
  omega

/-- **a sum over the vertices splits along the lines** in a fixed direction. -/
theorem sum_vertices_eq_sum_lowerFace (i₀ : Fin d) (F : Site d → ℝ) :
    ∑ x ∈ U.vertices, F x
      = ∑ y ∈ U.lowerFace i₀, ∑ t ∈ Finset.range (U.size i₀ + 1), F (U.liftAt i₀ y t) := by
  classical
  have himg : U.vertices
      = ((U.lowerFace i₀) ×ˢ Finset.range (U.size i₀ + 1)).image
          (fun p => U.liftAt i₀ p.1 p.2) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · intro hx
      exact ⟨(U.proj i₀ x, (x i₀ - U.corner i₀).toNat),
        ⟨U.proj_mem_lowerFace i₀ hx, Nat.lt_succ_of_le (U.toNat_le i₀ hx)⟩,
        U.liftAt_proj i₀ hx⟩
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      have hyv : y ∈ U.vertices := (Finset.mem_filter.1 hy).1
      have hy0 : y i₀ = U.corner i₀ := (Finset.mem_filter.1 hy).2
      rw [U.mem_vertices]
      intro j
      by_cases hj : j = i₀
      · subst hj
        rw [U.liftAt_self]
        omega
      · rw [U.liftAt_of_ne hj]
        exact U.mem_vertices.1 hyv j
  rw [himg, Finset.sum_image, Finset.sum_product]
  rintro ⟨y, t⟩ hp ⟨y', t'⟩ hp' hEq
  have hy0 : y i₀ = U.corner i₀ := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
  have hy0' : y' i₀ = U.corner i₀ := (Finset.mem_filter.1 (Finset.mem_product.1 hp').1).2
  have ht : (t : ℤ) = t' := by
    have h : U.liftAt i₀ y t i₀ = U.liftAt i₀ y' t' i₀ := congrFun hEq i₀
    rw [U.liftAt_self, U.liftAt_self] at h
    omega
  have htt : t = t' := by exact_mod_cast ht
  subst htt
  have : y = y' := by
    funext j
    by_cases hj : j = i₀
    · subst hj; rw [hy0, hy0']
    · have h : U.liftAt i₀ y t j = U.liftAt i₀ y' t j := congrFun hEq j
      rwa [U.liftAt_of_ne hj, U.liftAt_of_ne hj] at h
  rw [this]

theorem liftAt_zero (i₀ : Fin d) {y : Site d} (hy : y i₀ = U.corner i₀) :
    U.liftAt i₀ y 0 = y := by
  funext j
  by_cases hj : j = i₀
  · subst hj
    rw [U.liftAt_self, hy]
    simp
  · rw [U.liftAt_of_ne hj]

theorem liftAt_succ (i₀ : Fin d) (y : Site d) (t : ℕ) :
    U.liftAt i₀ y t + unit i₀ = U.liftAt i₀ y (t + 1) := by
  funext j
  by_cases hj : j = i₀
  · subst hj
    show U.liftAt j y t j + unit j j = U.liftAt j y (t + 1) j
    rw [U.liftAt_self, U.liftAt_self, unit_self]
    push_cast
    ring
  · show U.liftAt i₀ y t j + unit i₀ j = U.liftAt i₀ y (t + 1) j
    rw [U.liftAt_of_ne hj, U.liftAt_of_ne hj, unit_of_ne hj, add_zero]

theorem notMem_interior_of_lowerFace (i₀ : Fin d) {y : Site d} (hy : y ∈ U.lowerFace i₀) :
    y ∉ U.interior := by
  intro hint
  have h1 := (U.mem_interior.1 hint) i₀
  have h0 : y i₀ = U.corner i₀ := (Finset.mem_filter.1 hy).2
  omega

/-- **the zero-boundary Poincaré inequality on a cell**: a potential vanishing outside the
interior is controlled by its gradient in any single direction, with the square of the side
length of the cell in that direction. -/
theorem sum_sq_le_of_zeroBoundary (i₀ : Fin d) {u : Site d → ℝ} (hu : u ∈ U.zeroBoundary) :
    ∑ x ∈ U.vertices, (u x) ^ 2
      ≤ (U.size i₀ : ℝ) * (U.size i₀ + 1)
        * ∑ y ∈ U.lowerFace i₀, ∑ t ∈ Finset.range (U.size i₀),
            (grad u (U.liftAt i₀ y t) i₀) ^ 2 := by
  rw [U.sum_vertices_eq_sum_lowerFace i₀ (fun x => (u x) ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have hy0 : y i₀ = U.corner i₀ := (Finset.mem_filter.1 hy).2
  have hf0 : u (U.liftAt i₀ y 0) = 0 := by
    rw [U.liftAt_zero i₀ hy0]
    exact hu y (U.notMem_interior_of_lowerFace i₀ hy)
  have hstep : ∀ t : ℕ, u (U.liftAt i₀ y (t + 1)) - u (U.liftAt i₀ y t)
      = grad u (U.liftAt i₀ y t) i₀ := by
    intro t
    rw [grad, U.liftAt_succ i₀ y t]
  have h := sum_sq_le_mul_sum_sq (f := fun t => u (U.liftAt i₀ y t)) hf0 (U.size i₀)
  have hrw : (∑ t ∈ Finset.range (U.size i₀),
        (u (U.liftAt i₀ y (t + 1)) - u (U.liftAt i₀ y t)) ^ 2)
      = ∑ t ∈ Finset.range (U.size i₀), (grad u (U.liftAt i₀ y t) i₀) ^ 2 :=
    Finset.sum_congr rfl fun t _ => by rw [hstep t]
  rw [hrw] at h
  exact h

end Box

end OrientedLines.Discrete
