module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The reference matrix `(refmat)` and the quadratic error of `(referr)`

Lemma 4.7 computes the expected reference energy of its admissible pair and finds it equal to
the form of

`B₀ = diag(1+b, 1+b, 1, (1+b)⁻¹, (1+b)⁻¹, 1)`,  `b = 2h/(π s̄^{3/2}√ν)`

for two oriented directions, and `B₀ = diag((1+b)I₃, (1+b)⁻¹I₃)` with `b = 2h/(π s̄²)` for
three, up to the error `(referr)`. The first term of that error is `h²/(s̄³ν)` in the first
case and `h²/s̄⁴` in the second, and this file shows where it comes from: the gradient block
of `B₀` is `1+b` and its flux block the exact reciprocal, so `B₀` differs from the identity by
`b` in norm, but its **trace** differs from `2d_fix` by

`d_fix[(1+b) + (1+b)⁻¹ - 2] = d_fix·b²/(1+b)`,

a quantity quadratic in `b`. Substituting the two values of `b` gives exactly the two stated
error terms, with the constant `4/π²`.

## Main results

* `OrientedLines.Analysis.abs_inv_one_add_sub_one_le`: `|(1+b)⁻¹ - 1| ≤ b`.
* `OrientedLines.Analysis.trace_defect_eq`: the trace defect is `d·b²/(1+b)`.
* `OrientedLines.Analysis.trace_defect_two_eq`: its value for two oriented directions.
* `OrientedLines.Analysis.trace_defect_three_eq`: its value for three.
-/

@[expose] public section

namespace OrientedLines.Analysis

/-- **the flux block of `(refmat)` differs from one by at most `b`**, so `‖B₀ - I‖ ≤ b`. -/
theorem abs_inv_one_add_sub_one_le {b : ℝ} (hb : 0 ≤ b) : |(1 + b)⁻¹ - 1| ≤ b := by
  have hpos : (0:ℝ) < 1 + b := by linarith
  have heq : (1 + b)⁻¹ - 1 = -(b / (1 + b)) := by
    field_simp
    ring
  rw [heq, abs_neg, abs_of_nonneg (by positivity)]
  rw [div_le_iff₀ hpos]
  nlinarith

/-- **the trace defect of `(refmat)` is quadratic in `b`**: the gradient block contributes `b`
and the flux block `-b/(1+b)`, which leave `b²/(1+b)` per oriented direction. -/
theorem trace_defect_eq (d b : ℝ) (hb : 1 + b ≠ 0) :
    d * ((1 + b) + (1 + b)⁻¹ - 2) = d * (b ^ 2 / (1 + b)) := by
  field_simp
  ring

/-- **two oriented directions**: with `b = 2h/(π s̄^{3/2}√ν)` the trace defect is
`8h²/(π²s̄³ν(1+b))`, the first error term of `(referr)`. -/
theorem trace_defect_two_eq {h sbar nu : ℝ} (_hs : 0 < sbar) (_hn : 0 < nu)
    (hb : 1 + 2 * h / (Real.pi * sbar ^ ((3:ℝ)/2) * Real.sqrt nu) ≠ 0) :
    2 * ((1 + 2 * h / (Real.pi * sbar ^ ((3:ℝ)/2) * Real.sqrt nu))
          + (1 + 2 * h / (Real.pi * sbar ^ ((3:ℝ)/2) * Real.sqrt nu))⁻¹ - 2)
      = 2 * ((2 * h / (Real.pi * sbar ^ ((3:ℝ)/2) * Real.sqrt nu)) ^ 2
          / (1 + 2 * h / (Real.pi * sbar ^ ((3:ℝ)/2) * Real.sqrt nu))) :=
  trace_defect_eq 2 _ hb

/-- **three oriented directions**: with `b = 2h/(π s̄²)` the trace defect is
`12h²/(π²s̄⁴(1+b))`, the first error term of `(referr)` in that case. -/
theorem trace_defect_three_eq {h sbar : ℝ} (hb : 1 + 2 * h / (Real.pi * sbar ^ 2) ≠ 0) :
    3 * ((1 + 2 * h / (Real.pi * sbar ^ 2)) + (1 + 2 * h / (Real.pi * sbar ^ 2))⁻¹ - 2)
      = 3 * ((2 * h / (Real.pi * sbar ^ 2)) ^ 2 / (1 + 2 * h / (Real.pi * sbar ^ 2))) :=
  trace_defect_eq 3 _ hb

/-- the square of `b` for two oriented directions, which is the shape `h²/(s̄³ν)` of the
first error term of `(referr)`. -/
theorem sq_b_two {h sbar nu : ℝ} (hs : 0 < sbar) (hn : 0 < nu) :
    (2 * h / (Real.pi * sbar ^ ((3:ℝ)/2) * Real.sqrt nu)) ^ 2
      = 4 / Real.pi ^ 2 * (h ^ 2 / (sbar ^ (3:ℝ) * nu)) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsq : Real.sqrt nu ^ 2 = nu := Real.sq_sqrt hn.le
  have hpow : (sbar ^ ((3:ℝ)/2)) ^ 2 = sbar ^ (3:ℝ) := by
    rw [← Real.rpow_natCast (sbar ^ ((3:ℝ)/2)) 2, ← Real.rpow_mul hs.le]
    norm_num
  field_simp [mul_pow]
  rw [hsq, hpow]
  ring

end OrientedLines.Analysis
