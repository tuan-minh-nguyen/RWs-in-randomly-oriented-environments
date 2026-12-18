module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring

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

end OrientedLines.Discrete
