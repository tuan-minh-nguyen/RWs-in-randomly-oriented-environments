module

public import OrientedLines.Model.LineModel
public import OrientedLines.Model.ScaledPath

/-!
# The normalisations and limits of Theorem 1.1, case by case

We evaluate the normalisation `spatialScale` and the standard deviations `limitCoeff` for
one, two and three oriented axes. These are the three displays `(limits)` of the
manuscript.
-/

@[expose] public section

namespace OrientedLines

open LineModel

/-- One oriented axis: `(√(T log T), √T, √T)`. -/
theorem spatialScale_one (T : ℝ) :
    spatialScale one.dfix one.logExponent T =
      ![Real.sqrt (T * Real.log T), Real.sqrt T, Real.sqrt T] := by
  funext i
  fin_cases i <;> simp [spatialScale, dfix, logExponent]

/-- Two oriented axes: `(√(T (log T)^(2/3)), √(T (log T)^(2/3)), √T)`. -/
theorem spatialScale_two (T : ℝ) :
    spatialScale two.dfix two.logExponent T =
      ![Real.sqrt (T * Real.log T ^ (2 / 3 : ℝ)), Real.sqrt (T * Real.log T ^ (2 / 3 : ℝ)),
        Real.sqrt T] := by
  funext i
  fin_cases i <;> simp [spatialScale, dfix, logExponent]

/-- Three oriented axes: `√(T (log T)^(1/2))` in every coordinate. -/
theorem spatialScale_three (T : ℝ) :
    spatialScale three.dfix three.logExponent T =
      ![Real.sqrt (T * Real.log T ^ (1 / 2 : ℝ)), Real.sqrt (T * Real.log T ^ (1 / 2 : ℝ)),
        Real.sqrt (T * Real.log T ^ (1 / 2 : ℝ))] := by
  funext i
  fin_cases i <;> simp [spatialScale, dfix, logExponent]

/-- One oriented axis: the limit is `(π^(-1/2) B₁, B₂, B₃)`. -/
theorem limitCoeff_one : one.limitCoeff = ![Real.pi ^ (-(1 / 2) : ℝ), 1, 1] := by
  funext i
  fin_cases i <;> simp [limitCoeff, dfix, limitDeviation]

/-- Two oriented axes: the limit is `((3/(2π))^(1/3) B₁, (3/(2π))^(1/3) B₂, B₃)`. -/
theorem limitCoeff_two :
    two.limitCoeff =
      ![(3 / (2 * Real.pi)) ^ (1 / 3 : ℝ), (3 / (2 * Real.pi)) ^ (1 / 3 : ℝ), 1] := by
  funext i
  fin_cases i <;> simp [limitCoeff, dfix, limitDeviation]

/-- Three oriented axes: the limit is `(2/π)^(1/4) B`. -/
theorem limitCoeff_three :
    three.limitCoeff =
      ![(2 / Real.pi) ^ (1 / 4 : ℝ), (2 / Real.pi) ^ (1 / 4 : ℝ), (2 / Real.pi) ^ (1 / 4 : ℝ)] := by
  funext i
  fin_cases i <;> simp [limitCoeff, dfix, limitDeviation]

end OrientedLines
