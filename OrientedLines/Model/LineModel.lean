module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import OrientedLines.Model.Environment

/-!
# The three models of Theorem 1.1

Theorem 1.1 of the manuscript concerns one, two or three oriented axes. For each case we
record the number `d_fix` of oriented axes, the exponent `γ` of the logarithm in the
normalisation `√(T (log T)^γ)` of the oriented coordinates, and the standard deviation of
the oriented coordinates of the Brownian limit.

| oriented axes | `γ`   | standard deviation |
| ------------- | ----- | ------------------ |
| one           | `1`   | `π^(-1/2)`         |
| two           | `2/3` | `(3/(2π))^(1/3)`   |
| three         | `1/2` | `(2/π)^(1/4)`      |

Along a free axis the normalisation is `√T` and the standard deviation is `1`.
-/

@[expose] public section

namespace OrientedLines

/-- The three models of Theorem 1.1, according to the number of oriented axes. -/
inductive LineModel
  /-- One oriented axis: the three-dimensional lattice Matheron–de Marsily walk. -/
  | one
  /-- Two oriented axes and one free axis. -/
  | two
  /-- Three oriented axes: the randomly oriented Manhattan walk. -/
  | three

namespace LineModel

/-- The number `d_fix` of oriented axes. -/
def dfix : LineModel → ℕ
  | one => 1
  | two => 2
  | three => 3

/-- The exponent `γ` in the normalisation `√(T (log T)^γ)` of the oriented coordinates. -/
noncomputable def logExponent : LineModel → ℝ
  | one => 1
  | two => 2 / 3
  | three => 1 / 2

/-- The standard deviation of each oriented coordinate of the Brownian limit. -/
noncomputable def limitDeviation : LineModel → ℝ
  | one => Real.pi ^ (-(1 / 2) : ℝ)
  | two => (3 / (2 * Real.pi)) ^ (1 / 3 : ℝ)
  | three => (2 / Real.pi) ^ (1 / 4 : ℝ)

/-- The standard deviation of the coordinate `i` of the Brownian limit: `limitDeviation`
along an oriented axis and `1` along a free axis. -/
noncomputable def limitCoeff (m : LineModel) (i : Axis) : ℝ :=
  if (i : ℕ) < m.dfix then m.limitDeviation else 1

end LineModel

end OrientedLines
