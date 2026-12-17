module

public import Mathlib.Probability.Independence.InfinitePi

/-!
# Line environments on `ℤ³`

Following Section 1.1 of the manuscript, we fix the number `dfix` of oriented
axes. The lines parallel to each of the first `dfix` coordinate axes receive
independent fair orientations; the lines parallel to the remaining axes are not
oriented. A line parallel to the axis `i` is indexed by its point in the plane
`U_i = {x ∈ ℤ³ : x_i = 0}`.

An orientation is a Boolean: `true` is the positive direction (the value `1` in
the manuscript) and `false` the negative direction (the value `-1`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace OrientedLines

/-- The lattice `ℤ³`. -/
abbrev Lattice := Fin 3 → ℤ

/-- The three coordinate axes. -/
abbrev Axis := Fin 3

/-- The unit vector `e_i`. -/
def unitVec (i : Axis) : Lattice := Pi.single i 1

/-- The sign of a Boolean: `1` for `true` and `-1` for `false`. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- The oriented axes: the first `dfix` coordinate axes. -/
abbrev OrientedAxis (dfix : ℕ) := {i : Axis // (i : ℕ) < dfix}

/-- The plane `U_i = {x ∈ ℤ³ : x_i = 0}`, which indexes the lines parallel to `e_i`. -/
abbrev TransversePlane (i : Axis) := {x : Lattice // x i = 0}

/-- The projection `x ↦ x - x_i e_i` onto the plane `U_i`. -/
def transverse (i : Axis) (x : Lattice) : TransversePlane i :=
  ⟨Function.update x i 0, Function.update_self i 0 x⟩

/-- The sample space `Ω = ∏_{i ≤ dfix} {-1,1}^{U_i}` of line orientations. -/
abbrev Environment (dfix : ℕ) := (i : OrientedAxis dfix) → TransversePlane i.1 → Bool

/-- The fair law `½(δ₋₁ + δ₁)` of one orientation. -/
noncomputable def fairOrientation : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure fairOrientation where
  measure_univ := by
    simp only [fairOrientation, Measure.smul_apply, Measure.add_apply, measure_univ,
      smul_eq_mul]
    rw [one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The law `ℙ` of the environment: all line orientations are independent and fair. -/
noncomputable def environmentLaw (dfix : ℕ) : Measure (Environment dfix) :=
  Measure.infinitePi fun i : OrientedAxis dfix =>
    Measure.infinitePi fun _ : TransversePlane i.1 => fairOrientation

instance (dfix : ℕ) : IsProbabilityMeasure (environmentLaw dfix) := by
  unfold environmentLaw
  infer_instance

/-- The field `ω(x,i)`: the orientation `±1` of the line through `x` parallel to `e_i`
when `i` is an oriented axis, and `0` when `i` is a free axis. -/
def drift {dfix : ℕ} (ω : Environment dfix) (x : Lattice) (i : Axis) : ℤ :=
  if h : (i : ℕ) < dfix then sgn (ω ⟨i, h⟩ (transverse i x)) else 0

end OrientedLines
