module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Closing the contraction

Step 4 of Proposition `decay` ends with

> `g_L ≤ C√(g_L)√(g_R - g_L + ε²|p|²) + C(g_R - g_L) + ℛ|p|²`,

and closes it by Young's inequality:

> `g_L ≤ ½g_L + C'(g_R - g_L + ε²|p|²) + ℛ|p|²`,
> `g_L ≤ (2C'/(1+2C'))g_R + Cε²|p|² + Cℛ|p|²`.

Both steps are arithmetic and are proved here, with the constants written out: Young's
inequality absorbs half of `g_L`, and the rearrangement leaves a factor `2C'/(1+2C')`, which is
strictly below one. The estimate that produces the hypothesis is not proved here.

## Main results

* `OrientedLines.mul_sqrt_mul_sqrt_le`: Young's inequality in the form used.
* `OrientedLines.contraction_closing`: the resulting contraction.
* `OrientedLines.contraction_factor_lt_one`: its factor is below one.
-/

@[expose] public section

namespace OrientedLines

/-- **Young's inequality**: a constant times the geometric mean is at most half the first term
and a constant times the second. -/
theorem mul_sqrt_mul_sqrt_le {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    C * Real.sqrt a * Real.sqrt b ≤ a / 2 + C ^ 2 / 2 * b := by
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  nlinarith [sq_nonneg (Real.sqrt a - C * Real.sqrt b), hsa, hsb]

/-- **the contraction**: after Young's inequality the term in `g_L` is absorbed, and the
rearrangement leaves the factor `2C'/(1+2C')` on `g_R`. -/
theorem contraction_closing {gL gR D C : ℝ} (hgL : 0 ≤ gL) (hdiff : 0 ≤ gR - gL) (hD : 0 ≤ D)
    (hC : 0 < C)
    (h : gL ≤ C * Real.sqrt gL * Real.sqrt (gR - gL + D) + C * (gR - gL) + D) :
    gL ≤ 2 * (C ^ 2 / 2 + C) / (1 + 2 * (C ^ 2 / 2 + C)) * gR
      + 2 * (C ^ 2 / 2 + 1) / (1 + 2 * (C ^ 2 / 2 + C)) * D := by
  have hsum : (0:ℝ) ≤ gR - gL + D := by linarith
  have hyoung : C * Real.sqrt gL * Real.sqrt (gR - gL + D)
      ≤ gL / 2 + C ^ 2 / 2 * (gR - gL + D) := mul_sqrt_mul_sqrt_le hgL hsum
  have habs : gL ≤ gL / 2 + (C ^ 2 / 2 + C) * (gR - gL) + (C ^ 2 / 2 + 1) * D := by
    nlinarith [h, hyoung]
  have hden : (0:ℝ) < 1 + 2 * (C ^ 2 / 2 + C) := by positivity
  have hne : (1 + 2 * (C ^ 2 / 2 + C)) ≠ 0 := ne_of_gt hden
  have key : gL
      ≤ (2 * (C ^ 2 / 2 + C) * gR + 2 * (C ^ 2 / 2 + 1) * D) / (1 + 2 * (C ^ 2 / 2 + C)) := by
    rw [le_div_iff₀ hden]
    nlinarith [habs]
  refine key.trans (le_of_eq ?_)
  field_simp

/-- the contraction factor is strictly below one. -/
theorem contraction_factor_lt_one {C : ℝ} (hC : 0 < C) :
    2 * (C ^ 2 / 2 + C) / (1 + 2 * (C ^ 2 / 2 + C)) < 1 := by
  have hpos : 0 < C ^ 2 / 2 + C := by positivity
  rw [div_lt_one (by linarith)]
  linarith

end OrientedLines
