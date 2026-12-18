module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The fourth moment of a gradient

Proposition `maximum` ends by deducing `(grad4)` from `(maxmom)`:

> `E⟨|∇z|⁴⟩_U ≤ 4‖‖z‖_∞‖²_{L⁴} ‖‖∇z‖_U‖²_{L⁴} ≤ CR²s̄⁶`.

The deterministic half is proved here: a gradient is at most twice the supremum of its
potential, so the fourth power of a weighted average is at most the square of that bound times
the second power. What remains is Cauchy-Schwarz in `L²` of the probability space, which is
`OrientedLines.abs_integral_mul_le`, and the maximum estimate `(maxmom)` itself, which is not
proved here.

## Main results

* `OrientedLines.abs_sub_le_two_mul`: a difference is at most twice a bound on the terms.
* `OrientedLines.sum_mul_pow_four_le`: the weighted fourth power against the second.
-/

@[expose] public section

namespace OrientedLines

open Finset

/-- a difference is at most twice a bound on its terms. -/
theorem abs_sub_le_two_mul {α : Type*} {z : α → ℝ} {M : ℝ} (hz : ∀ x, |z x| ≤ M) (x y : α) :
    |z x - z y| ≤ 2 * M := by
  have h := abs_add_le (z x) (-(z y))
  rw [abs_neg] at h
  rw [sub_eq_add_neg]
  calc |z x + -z y| ≤ |z x| + |z y| := h
    _ ≤ M + M := add_le_add (hz x) (hz y)
    _ = 2 * M := by ring

/-- **the weighted fourth power against the second**: a family bounded by `M` satisfies
`⟨g⁴⟩ ≤ M²⟨g²⟩` for every nonnegative weight. -/
theorem sum_mul_pow_four_le {ι : Type*} (s : Finset ι) (w g : ι → ℝ) {M : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hg : ∀ i ∈ s, |g i| ≤ M) :
    ∑ i ∈ s, w i * g i ^ 4 ≤ M ^ 2 * ∑ i ∈ s, w i * g i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have habs := hg i hi
  have hwi : 0 ≤ w i := hw i hi
  have hsq : g i ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs (g i), abs_nonneg (g i)]
  nlinarith [hsq, hwi, mul_nonneg hwi (sq_nonneg (g i))]

end OrientedLines
