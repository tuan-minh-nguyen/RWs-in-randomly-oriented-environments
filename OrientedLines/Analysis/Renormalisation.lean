module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The exact identities of the change of normalisation

Lemma `shortcomp` closes the contraction by changing the normalisation of the coefficient
after each step, and records the resulting trace difference exactly. Lemma `reference` records
the sum of the two transverse integrals and the expansion of `(1+b)^{-1}`. Each of those is an
identity, with no estimate in it; the estimates around them are not proved here.

## Main results

* `OrientedLines.renorm_two` and `OrientedLines.renorm_three`: the display `(renorm)`, for two
  and for three oriented directions.
* `OrientedLines.inv_one_add_eq`: the expansion the same proof uses for `(1+b)^{-1}`.
* `OrientedLines.transverse_integral_sum`: the sum of the two transverse integrals of Lemma
  `reference`, as the manuscript writes it.
-/

@[expose] public section

namespace OrientedLines

/-- **the display `(renorm)` for two oriented directions**: if `X` is the sum of the two
gradient entries in the oriented directions, so that `G = X + G₃ + 2b - 4`, the trace difference
after the change of normalisation, `bX + G₃ - 2`, is exactly `bG + (1-b)G₃ - 2(b-1)²`. -/
theorem renorm_two (b X G G₃ : ℝ) (hG : G = X + G₃ + 2 * b - 4) :
    b * X + G₃ - 2 = b * G + (1 - b) * G₃ - 2 * (b - 1) ^ 2 := by
  rw [hG]; ring

/-- **the display `(renorm)` for three oriented directions**, where the free direction is
absent: `G = X + 3b - 6` and the new difference `bX - 3` is exactly `bG - 3(b-1)²`. -/
theorem renorm_three (b X G : ℝ) (hG : G = X + 3 * b - 6) :
    b * X - 3 = b * G - 3 * (b - 1) ^ 2 := by
  rw [hG]; ring

/-- the expansion of `(1+b)^{-1}` that places the renormalised matrix within the stated error:
the quadratic remainder is what the error term absorbs. -/
theorem inv_one_add_eq (b : ℝ) (hb : 1 + b ≠ 0) :
    (1 + b)⁻¹ = 1 - b + b ^ 2 / (1 + b) := by
  field_simp
  ring

/-- **the sum of the two transverse integrals** of Lemma `reference`: with `a = s̄` and `b = ν`,
`π/(a^{3/2}√b) + π/(√a b^{3/2}) = π(a+b)/(ab)^{3/2}`. The integrals themselves are not proved
here; this is the algebraic step the manuscript takes after evaluating them. -/
theorem transverse_integral_sum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.pi / (a * Real.sqrt a * Real.sqrt b)
        + Real.pi / (Real.sqrt a * (b * Real.sqrt b))
      = Real.pi * (a + b) / (a * b * (Real.sqrt a * Real.sqrt b)) := by
  have hA : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hB : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hA2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hB2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  rw [← hA2, ← hB2]
  field_simp
  ring

end OrientedLines
