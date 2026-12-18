module

public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The defect `δ_R` of `(delta)` is nonnegative

Proposition 2.4 closes with `B̄_R ≥ ŝ`, and the manuscript then defines

`A₁ = diag(ŝ, ŝ⁻¹)`,  `δ_R = tr(ŝ^{-1/2} B̄_R ŝ^{-1/2} - I) ≥ 0`.

The nonnegativity asserted there is what every later section uses, and it is pure matrix
algebra: the congruence by `ŝ^{-1/2}` carries `B̄_R - ŝ` to `ŝ^{-1/2}B̄_Rŝ^{-1/2} - I`, a
congruence preserves positive semidefiniteness, and the trace of a positive semidefinite
matrix is nonnegative. This file proves exactly that, with the normalisation
`ŝ^{-1/2}ŝŝ^{-1/2} = I` as the hypothesis on the scaling.

## Main results

* `OrientedLines.Analysis.posSemidef_congr`: a congruence preserves positive semidefiniteness.
* `OrientedLines.Analysis.trace_congr_sub_one_nonneg`: the defect `δ_R` is nonnegative.
* `OrientedLines.Analysis.trace_sub_nonneg`: the same for two comparable matrices.
-/

@[expose] public section

namespace OrientedLines.Analysis

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- **a congruence preserves positive semidefiniteness**: `D` Hermitian carries `M` to
`D M D`. -/
theorem posSemidef_congr {M D : Matrix n n ℝ} (hM : M.PosSemidef) (hD : D.IsHermitian) :
    (D * M * D).PosSemidef := by
  have h := hM.conjTranspose_mul_mul_same D
  rwa [hD.eq] at h

/-- **the defect of `(delta)` is nonnegative**: if `B - S` is positive semidefinite and the
Hermitian scaling `D` normalises `S` to the identity, then `tr(DBD - I) ≥ 0`. -/
theorem trace_congr_sub_one_nonneg {B S D : Matrix n n ℝ} (hD : D.IsHermitian)
    (hBS : (B - S).PosSemidef) (hDSD : D * S * D = 1) :
    0 ≤ (D * B * D - 1).trace := by
  have hsplit : D * B * D - 1 = D * (B - S) * D := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hDSD]
  rw [hsplit]
  exact (posSemidef_congr hBS hD).trace_nonneg

omit [DecidableEq n] in
/-- **the trace is monotone** for the positive semidefinite order. -/
theorem trace_sub_nonneg {B S : Matrix n n ℝ} (hBS : (B - S).PosSemidef) :
    S.trace ≤ B.trace := by
  have h := hBS.trace_nonneg
  rw [Matrix.trace_sub] at h
  linarith

end OrientedLines.Analysis
