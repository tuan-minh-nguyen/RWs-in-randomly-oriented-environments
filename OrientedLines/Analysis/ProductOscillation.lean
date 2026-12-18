module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The oscillation of a product

Lemma `widecomp` estimates the oscillation of a product of two linear fields by the display
`(prodosc)`:

`E|Z(x)W(x) - Z(y)W(y)|² ≤ C{E Z(x)² E|W(x)-W(y)|² + E|Z(x)-Z(y)|² E W(y)²}`,

which the manuscript obtains by applying the fourth-moment bound of `(signmom)` to each product
of two linear sums. The deterministic half of that display is proved here: the increment of a
product splits as `Z(x)[W(x)-W(y)] + [Z(x)-Z(y)]W(y)`, so its square is at most twice the sum of
the squares, and the inequality survives integration. The fourth-moment bound that decouples
each expectation is the hypothesis the caller supplies; it is not proved here.

## Main results

* `OrientedLines.sq_sub_mul_le`: the pointwise splitting.
* `OrientedLines.integral_sq_sub_mul_le`: the same after integration.
-/

@[expose] public section

namespace OrientedLines

open MeasureTheory

/-- **the pointwise splitting** behind `(prodosc)`. -/
theorem sq_sub_mul_le (z z' w w' : ℝ) :
    (z * w - z' * w') ^ 2 ≤ 2 * (z ^ 2 * (w - w') ^ 2) + 2 * ((z - z') ^ 2 * w' ^ 2) := by
  nlinarith [sq_nonneg (z * (w - w') - (z - z') * w'),
    sq_nonneg (z * (w - w') + (z - z') * w')]

/-- **the display `(prodosc)`**, with the decoupling of the two expectations left to the
caller: the square of the increment of a product integrates to at most twice the sum of the two
mixed integrals. -/
theorem integral_sq_sub_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z z' w w' : Ω → ℝ}
    (hint : Integrable (fun ω => (z ω * w ω - z' ω * w' ω) ^ 2) μ)
    (h1 : Integrable (fun ω => z ω ^ 2 * (w ω - w' ω) ^ 2) μ)
    (h2 : Integrable (fun ω => (z ω - z' ω) ^ 2 * w' ω ^ 2) μ) :
    (∫ ω, (z ω * w ω - z' ω * w' ω) ^ 2 ∂μ)
      ≤ 2 * (∫ ω, z ω ^ 2 * (w ω - w' ω) ^ 2 ∂μ)
        + 2 * ∫ ω, (z ω - z' ω) ^ 2 * w' ω ^ 2 ∂μ := by
  have hsum : Integrable
      (fun ω => 2 * (z ω ^ 2 * (w ω - w' ω) ^ 2) + 2 * ((z ω - z' ω) ^ 2 * w' ω ^ 2)) μ :=
    (h1.const_mul 2).add (h2.const_mul 2)
  have hmono := integral_mono hint hsum fun ω => sq_sub_mul_le (z ω) (z' ω) (w ω) (w' ω)
  rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul]
    at hmono
  exact hmono

end OrientedLines
