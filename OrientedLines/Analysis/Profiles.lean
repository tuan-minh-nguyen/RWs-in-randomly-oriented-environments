module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The Taylor coefficients of `(profiles)`

Lemma 4.7 compares the coarse coefficients with the fine response at each spatial point by
expanding a coarse multiplier on a cell `Q` of side `R`,

`e^{iξ·(x - x_Q)} = ∑_α ((iRξ)^α/α!)((x - x_Q)/R)^α`,

and then observes: *for `x ∈ Q`, the sum of the absolute Taylor coefficients is at most
`exp(∑_j R|ξ_j|) ≤ e³`.* This file proves that observation. Each coordinate contributes a
one-dimensional series whose partial sums are bounded by `exp(R|ξ_j|)`, because the point lies
in the cell and so `|x_j - x_{Q,j}|/R ≤ 1`; the three multiply to `exp(∑_j R|ξ_j|)`, and on the
range of frequencies the multiplier is cut off to, each `R|ξ_j| ≤ 1`.

## Main results

* `OrientedLines.Analysis.sum_abs_taylor_le`: the one-dimensional bound.
* `OrientedLines.Analysis.prod_exp_le_exp_three`: the three-dimensional bound by `e³`.
-/

@[expose] public section

namespace OrientedLines.Analysis

open Finset

/-- **the absolute Taylor coefficients of one coordinate** sum to at most `exp a`, for a point
of the cell. -/
theorem sum_abs_taylor_le {a t : ℝ} (ha : 0 ≤ a) (ht : |t| ≤ 1) (n : ℕ) :
    ∑ k ∈ range n, a ^ k / (Nat.factorial k) * |t| ^ k ≤ Real.exp a := by
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (Real.sum_le_exp_of_nonneg ha n)
  have hpow : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
  have hnn : (0:ℝ) ≤ a ^ k / (Nat.factorial k) := by positivity
  calc a ^ k / (Nat.factorial k) * |t| ^ k
      ≤ a ^ k / (Nat.factorial k) * 1 := mul_le_mul_of_nonneg_left hpow hnn
    _ = a ^ k / (Nat.factorial k) := mul_one _

/-- **the three coordinates multiply**: on the range of frequencies the multiplier is cut off
to, with `R|ξ_j| ≤ 1`, the product of the three bounds is at most `e³`. -/
theorem prod_exp_le_exp_three {a₁ a₂ a₃ : ℝ} (h₁ : a₁ ≤ 1) (h₂ : a₂ ≤ 1) (h₃ : a₃ ≤ 1) :
    Real.exp a₁ * Real.exp a₂ * Real.exp a₃ ≤ Real.exp 3 := by
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

end OrientedLines.Analysis
