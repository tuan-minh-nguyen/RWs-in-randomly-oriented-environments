module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The change of stream of `(gauge)` and `(gauge2)`

Section 4.1 changes the stream of a divergence-free field and tracks the cost. Two steps of
that accounting are elementary and are proved here.

For `(gauge)`, the oriented transverse multiplier acquires the factor `νb/(s̄a + νb)` and the
free transverse multiplier the factor `-s̄a/(s̄a + νb)`, with `a, b ≥ 0`; the manuscript's
assertion is that **both have magnitude at most one**, which is what lets the band variance of
the changed field be estimated by the band variance of the original.

For `(gauge2)`, the norm triangle inequality bounds the difference of the two square roots
`|√(P·EA'P) - √(P·EAP)|` by a quantity `d`, and the manuscript then squares it: with the
original normalised mean energy bounded by `M`, the change of the expected normalised matrix
is at most `2√M d + d²`, which is the shape of the stated error.

## Main results

* `OrientedLines.Analysis.abs_mul_div_add_le_one`: the first multiplier of `(gauge)`.
* `OrientedLines.Analysis.abs_neg_mul_div_add_le_one`: the second.
* `OrientedLines.Analysis.abs_sub_le_of_abs_sqrt_sub_le`: squaring the bound of `(gauge2)`.
* `OrientedLines.Analysis.abs_norm_sub_norm_le'`: the norm triangle inequality it uses.
-/

@[expose] public section

namespace OrientedLines.Analysis

/-! ### The two multipliers of `(gauge)` -/

/-- **the oriented transverse multiplier has magnitude at most one**. -/
theorem abs_mul_div_add_le_one {a b s n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hn : 0 ≤ n) (hpos : 0 < s * a + n * b) :
    |n * b / (s * a + n * b)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ n * b),
    abs_of_pos hpos, div_le_one hpos]
  nlinarith

/-- **the free transverse multiplier has magnitude at most one**. -/
theorem abs_neg_mul_div_add_le_one {a b s n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hn : 0 ≤ n) (hpos : 0 < s * a + n * b) :
    |(-(s * a)) / (s * a + n * b)| ≤ 1 := by
  rw [abs_div, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ s * a),
    abs_of_pos hpos, div_le_one hpos]
  nlinarith

/-! ### Squaring the bound of `(gauge2)` -/

/-- the norm triangle inequality in the form `(gauge2)` uses: the difference of two norms is at
most the norm of the difference. -/
theorem abs_norm_sub_norm_le' {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y

/-- **squaring the bound of `(gauge2)`**: if the square roots differ by at most `d` and the
original quantity is at most `M`, the quantities themselves differ by at most `2√M d + d²`. -/
theorem abs_sub_le_of_abs_sqrt_sub_le {X Y d M : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hd : 0 ≤ d)
    (hM : Y ≤ M) (h : |Real.sqrt X - Real.sqrt Y| ≤ d) :
    |X - Y| ≤ 2 * Real.sqrt M * d + d ^ 2 := by
  have hu : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX
  have hv : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY
  have hu0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  have hv0 : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg Y
  have hvM : Real.sqrt Y ≤ Real.sqrt M := Real.sqrt_le_sqrt hM
  have hsum : Real.sqrt X + Real.sqrt Y ≤ 2 * Real.sqrt M + d := by
    have hle : Real.sqrt X ≤ Real.sqrt Y + d := by
      have := abs_le.1 h
      linarith [this.2]
    linarith
  have hfac : |X - Y| = |Real.sqrt X - Real.sqrt Y| * (Real.sqrt X + Real.sqrt Y) := by
    have hXY : X - Y = (Real.sqrt X - Real.sqrt Y) * (Real.sqrt X + Real.sqrt Y) := by
      rw [show (Real.sqrt X - Real.sqrt Y) * (Real.sqrt X + Real.sqrt Y)
          = Real.sqrt X ^ 2 - Real.sqrt Y ^ 2 from by ring, hu, hv]
    rw [hXY, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.sqrt X + Real.sqrt Y)]
  rw [hfac]
  have hMnn : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
  calc |Real.sqrt X - Real.sqrt Y| * (Real.sqrt X + Real.sqrt Y)
      ≤ d * (2 * Real.sqrt M + d) :=
        mul_le_mul h hsum (by positivity) hd
    _ = 2 * Real.sqrt M * d + d ^ 2 := by ring

end OrientedLines.Analysis
