module

public import OrientedLines.Discrete.Box
import Mathlib.Algebra.Order.Chebyshev

/-!
# The discrete Poincaré inequality along a coordinate line

Proposition `orig` closes its comparison of the fine and coarse solutions by "taking `f = w` and
applying Poincaré", which turns a bound on `‖∇w‖` into one on `‖w‖` at the cost of `R`. The
inequality behind it is one-dimensional: a sequence starting at zero is the sum of its
increments, so Cauchy-Schwarz bounds each of its values by the length of the interval times the
energy, and summing again costs a second factor.

The core is stated for a sequence and then transported to a coordinate line of the lattice,
where the increments are the gradient in that direction. Summing over the transverse lines of a
box gives the inequality the manuscript uses; the constant is the number of sites along the
line, which is `C R` there.

## Main results

* `OrientedLines.Discrete.sum_sq_le_sq_mul_sum_sq_sub`: the one-dimensional inequality.
* `OrientedLines.Discrete.sum_line_sq_le`: the same along a coordinate line of the lattice,
  with the gradient as the increment.
-/

@[expose] public section

namespace OrientedLines.Discrete

open Finset

/-- **the discrete Poincaré inequality**: a sequence vanishing at the origin is controlled on
`range n` by `n²` times the energy of its increments. -/
theorem sum_sq_le_sq_mul_sum_sq_sub (n : ℕ) (g : ℕ → ℝ) (hg : g 0 = 0) :
    (∑ k ∈ range n, g k ^ 2) ≤ (n : ℝ) ^ 2 * ∑ k ∈ range n, (g (k + 1) - g k) ^ 2 := by
  have hnn : ∀ m : ℕ, (0:ℝ) ≤ ∑ j ∈ range m, (g (j + 1) - g j) ^ 2 := fun m =>
    sum_nonneg fun j _ => sq_nonneg _
  have htel : ∀ k, g k = ∑ j ∈ range k, (g (j + 1) - g j) := by
    intro k
    rw [sum_range_sub (f := g) k, hg, sub_zero]
  have hstep : ∀ k ∈ range n,
      g k ^ 2 ≤ (n : ℝ) * ∑ j ∈ range n, (g (j + 1) - g j) ^ 2 := by
    intro k hk
    have hkn : k ≤ n := le_of_lt (mem_range.1 hk)
    calc g k ^ 2 = (∑ j ∈ range k, (g (j + 1) - g j)) ^ 2 := by rw [← htel k]
      _ ≤ (#(range k) : ℝ) * ∑ j ∈ range k, (g (j + 1) - g j) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (k : ℝ) * ∑ j ∈ range k, (g (j + 1) - g j) ^ 2 := by rw [card_range]
      _ ≤ (n : ℝ) * ∑ j ∈ range n, (g (j + 1) - g j) ^ 2 :=
          mul_le_mul (by exact_mod_cast hkn)
            (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hkn) fun j _ _ => sq_nonneg _)
            (hnn k) (Nat.cast_nonneg n)
  calc (∑ k ∈ range n, g k ^ 2)
      ≤ ∑ _k ∈ range n, (n : ℝ) * ∑ j ∈ range n, (g (j + 1) - g j) ^ 2 := sum_le_sum hstep
    _ = (n : ℝ) * ((n : ℝ) * ∑ j ∈ range n, (g (j + 1) - g j) ^ 2) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ = (n : ℝ) ^ 2 * ∑ j ∈ range n, (g (j + 1) - g j) ^ 2 := by ring

variable {d : ℕ}

theorem add_single_succ (y : Site d) (i : Fin d) (k : ℕ) :
    y + Pi.single i ((k : ℤ) + 1) = y + Pi.single i (k : ℤ) + unit i := by
  rw [Pi.single_add, unit, add_assoc]

/-- the same inequality along a coordinate line of the lattice: the increments of the restriction
are the gradient in that direction. -/
theorem sum_line_sq_le (i : Fin d) (y : Site d) (n : ℕ) (f : Site d → ℝ)
    (hf : f y = 0) :
    (∑ k ∈ range n, f (y + Pi.single i (k : ℤ)) ^ 2)
      ≤ (n : ℝ) ^ 2 * ∑ k ∈ range n, grad f (y + Pi.single i (k : ℤ)) i ^ 2 := by
  have hbase : f (y + Pi.single i ((0 : ℕ) : ℤ)) = 0 := by
    rw [Nat.cast_zero, Pi.single_zero, add_zero, hf]
  have hinc : ∀ k : ℕ,
      f (y + Pi.single i (((k + 1 : ℕ)) : ℤ)) - f (y + Pi.single i (k : ℤ))
        = grad f (y + Pi.single i (k : ℤ)) i := by
    intro k
    rw [grad, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 from by push_cast; ring,
      add_single_succ y i k]
  have := sum_sq_le_sq_mul_sum_sq_sub n (fun k => f (y + Pi.single i (k : ℤ))) hbase
  refine this.trans (le_of_eq ?_)
  exact congrArg _ (sum_congr rfl fun k _ => by rw [hinc k])

end OrientedLines.Discrete
