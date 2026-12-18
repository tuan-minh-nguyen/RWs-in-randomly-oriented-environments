module

public import OrientedLines.Model.Reversal
public import OrientedLines.Model.Translation

/-!
# Reflecting one axis

Proposition 2.2 argues: *reflection in any axis, together with the corresponding
transformation of the line orientations, preserves their joint distribution*, and from this,
with the reflection `O e_i = -e_i`, that the off-diagonal entries of the expected pure flux
block vanish.

This module proves the distributional half. Reflection in the axis `i` negates the `i`-th
coordinate. It permutes the lines of every oriented axis `j`, by the involution it induces on
the transverse plane `U_j`, and it reverses the orientation of a line exactly when that line
runs along `i`. So it is the composition of two maps of the environment that each preserve
`ℙ`: a reindexing of the lines, and a flip of the orientations on the axis `i` alone.

## Main results

* `OrientedLines.reflectEnv`: the action of the reflection on the environment.
* `OrientedLines.measurePreserving_reflectEnv`: it preserves `ℙ`.
* `OrientedLines.reflectEnv_reflectEnv`: it is an involution.
* `OrientedLines.drift_reflectEnv`: it acts on the drift field as the reflection of the
  lattice, negating the component along the reflected axis.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace OrientedLines

variable {dfix : ℕ}

/-- the reflection of the lattice in the axis `i`, negating the `i`-th coordinate. -/
def reflectLattice (i : Axis) (x : Lattice) : Lattice := Function.update x i (-x i)

@[simp] theorem reflectLattice_self (i : Axis) (x : Lattice) :
    reflectLattice i x i = -x i := by simp [reflectLattice]

theorem reflectLattice_of_ne {i j : Axis} (h : j ≠ i) (x : Lattice) :
    reflectLattice i x j = x j := by simp [reflectLattice, Function.update_of_ne h]

@[simp] theorem reflectLattice_reflectLattice (i : Axis) (x : Lattice) :
    reflectLattice i (reflectLattice i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · rw [reflectLattice_of_ne h, reflectLattice_of_ne h]

/-- the involution the reflection induces on the transverse plane `U_j`. -/
def planeReflect (i j : Axis) : TransversePlane j ≃ TransversePlane j where
  toFun u := ⟨reflectLattice i u.1, by
    by_cases h : j = i
    · subst h; rw [reflectLattice_self, u.2, neg_zero]
    · rw [reflectLattice_of_ne h, u.2]⟩
  invFun u := ⟨reflectLattice i u.1, by
    by_cases h : j = i
    · subst h; rw [reflectLattice_self, u.2, neg_zero]
    · rw [reflectLattice_of_ne h, u.2]⟩
  left_inv u := Subtype.ext (reflectLattice_reflectLattice i u.1)
  right_inv u := Subtype.ext (reflectLattice_reflectLattice i u.1)

/-- the reindexing of the lines by the reflection. -/
def reindexEnv (i : Axis) (ω : Environment dfix) : Environment dfix :=
  fun j u => ω j (planeReflect i j.1 u)

/-- the flip of the orientations on the axis `i` alone. -/
def flipAxis (i : Axis) (ω : Environment dfix) : Environment dfix :=
  fun j u => xor (decide (j.1 = i)) (ω j u)

/-- **the action of the reflection on the environment**: it permutes the lines and reverses
those that run along the reflected axis. -/
def reflectEnv (i : Axis) (ω : Environment dfix) : Environment dfix :=
  flipAxis i (reindexEnv i ω)

@[simp] theorem reindexEnv_reindexEnv (i : Axis) (ω : Environment dfix) :
    reindexEnv i (reindexEnv i ω) = ω := by
  funext j u
  show ω j (planeReflect i j.1 (planeReflect i j.1 u)) = ω j u
  exact congrArg (ω j) (Subtype.ext (reflectLattice_reflectLattice i u.1))

@[simp] theorem flipAxis_flipAxis (i : Axis) (ω : Environment dfix) :
    flipAxis i (flipAxis i ω) = ω := by
  funext j u
  show xor (decide (j.1 = i)) (xor (decide (j.1 = i)) (ω j u)) = ω j u
  cases h : decide ((j : Axis) = i) <;> simp

theorem flipAxis_reindexEnv_comm (i : Axis) (ω : Environment dfix) :
    flipAxis i (reindexEnv i ω) = reindexEnv i (flipAxis i ω) := rfl

@[simp] theorem reflectEnv_reflectEnv (i : Axis) (ω : Environment dfix) :
    reflectEnv i (reflectEnv i ω) = ω := by
  funext j u
  have hu : planeReflect i j.1 (planeReflect i j.1 u) = u :=
    Subtype.ext (reflectLattice_reflectLattice i u.1)
  show xor (decide (j.1 = i))
      (xor (decide (j.1 = i)) (ω j (planeReflect i j.1 (planeReflect i j.1 u)))) = ω j u
  rw [hu]
  cases h : decide ((j : Axis) = i) <;> simp

theorem measurable_reindexEnv (i : Axis) : Measurable (reindexEnv i (dfix := dfix)) :=
  measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun u =>
    (measurable_pi_apply (planeReflect i j.1 u)).comp (measurable_pi_apply j)

theorem measurable_flipAxis (i : Axis) : Measurable (flipAxis i (dfix := dfix)) :=
  measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun u =>
    (measurable_of_countable (fun b : Bool => xor (decide (j.1 = i)) b)).comp
      ((measurable_pi_apply u).comp (measurable_pi_apply j))

/-- the fair law of one orientation is invariant under either flip. -/
theorem map_xor_fairOrientation (c : Bool) :
    fairOrientation.map (fun b => xor c b) = fairOrientation := by
  cases c
  · simp
  · simpa using map_not_fairOrientation

/-- **the reindexing preserves `ℙ`**: it permutes the lines of each oriented axis. -/
theorem measurePreserving_reindexEnv (i : Axis) :
    MeasurePreserving (reindexEnv i (dfix := dfix)) (environmentLaw dfix)
      (environmentLaw dfix) := by
  refine ⟨measurable_reindexEnv i, ?_⟩
  have hinner (j : OrientedAxis dfix) :
      (Measure.infinitePi fun _ : TransversePlane j.1 => fairOrientation).map
          (fun (f : TransversePlane j.1 → Bool) u => f (planeReflect i j.1 u))
        = Measure.infinitePi fun _ : TransversePlane j.1 => fairOrientation := by
    have h := Measure.infinitePi_map_piCongrLeft
      (μ := fun _ : TransversePlane j.1 => fairOrientation) (planeReflect i j.1).symm
    convert h using 2
    funext f u
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hmeas (j : OrientedAxis dfix) :
      Measurable (fun (f : TransversePlane j.1 → Bool) u => f (planeReflect i j.1 u)) :=
    measurable_pi_lambda _ fun u => measurable_pi_apply _
  have hmap := Measure.infinitePi_map_pi
    (μ := fun j : OrientedAxis dfix =>
      Measure.infinitePi fun _ : TransversePlane j.1 => fairOrientation)
    (f := fun (j : OrientedAxis dfix) (f : TransversePlane j.1 → Bool) u =>
      f (planeReflect i j.1 u)) hmeas
  simp only [hinner] at hmap
  exact hmap

/-- **the axis flip preserves `ℙ`**: the fair law on one orientation is invariant under
negation. -/
theorem measurePreserving_flipAxis (i : Axis) :
    MeasurePreserving (flipAxis i (dfix := dfix)) (environmentLaw dfix)
      (environmentLaw dfix) := by
  refine ⟨measurable_flipAxis i, ?_⟩
  have hinner (j : OrientedAxis dfix) :
      (Measure.infinitePi fun _ : TransversePlane j.1 => fairOrientation).map
          (fun (f : TransversePlane j.1 → Bool) u => xor (decide (j.1 = i)) (f u))
        = Measure.infinitePi fun _ : TransversePlane j.1 => fairOrientation := by
    rw [Measure.infinitePi_map_pi (μ := fun _ : TransversePlane j.1 => fairOrientation)
      (f := fun _ : TransversePlane j.1 => fun b : Bool => xor (decide (j.1 = i)) b)
      fun _ => measurable_of_countable _]
    simp only [map_xor_fairOrientation]
  have hmeas (j : OrientedAxis dfix) :
      Measurable (fun (f : TransversePlane j.1 → Bool) u => xor (decide (j.1 = i)) (f u)) :=
    measurable_pi_lambda _ fun u =>
      (measurable_of_countable (fun b : Bool => xor (decide (j.1 = i)) b)).comp
        (measurable_pi_apply u)
  have hmap := Measure.infinitePi_map_pi
    (μ := fun j : OrientedAxis dfix =>
      Measure.infinitePi fun _ : TransversePlane j.1 => fairOrientation)
    (f := fun (j : OrientedAxis dfix) (f : TransversePlane j.1 → Bool) u =>
      xor (decide (j.1 = i)) (f u)) hmeas
  simp only [hinner] at hmap
  exact hmap

/-- **the reflection preserves `ℙ`**: the distributional half of Proposition 2.2's reflection
argument. -/
theorem measurePreserving_reflectEnv (i : Axis) :
    MeasurePreserving (reflectEnv i (dfix := dfix)) (environmentLaw dfix)
      (environmentLaw dfix) :=
  (measurePreserving_flipAxis i).comp (measurePreserving_reindexEnv i)

/-- the reflection commutes with the projection onto a transverse plane. -/
theorem planeReflect_transverse (i j : Axis) (x : Lattice) :
    planeReflect i j (transverse j x) = transverse j (reflectLattice i x) := by
  apply Subtype.ext
  funext m
  show reflectLattice i (Function.update x j 0) m
    = Function.update (reflectLattice i x) j 0 m
  by_cases hmj : m = j
  · subst hmj
    rw [Function.update_self]
    by_cases hmi : m = i
    · subst hmi
      rw [reflectLattice_self, Function.update_self, neg_zero]
    · rw [reflectLattice_of_ne hmi, Function.update_self]
  · rw [Function.update_of_ne hmj]
    by_cases hmi : m = i
    · subst hmi
      rw [reflectLattice_self, reflectLattice_self, Function.update_of_ne hmj]
    · rw [reflectLattice_of_ne hmi, reflectLattice_of_ne hmi, Function.update_of_ne hmj]

/-- **the reflection acts on the drift field as the reflection of the lattice**, negating the
component along the reflected axis and carrying the others over. This is the "corresponding
transformation of the line orientations" of Proposition 2.2. -/
theorem drift_reflectEnv (i : Axis) (ω : Environment dfix) (x : Lattice) (j : Axis) :
    drift (reflectEnv i ω) x j
      = (if j = i then -1 else 1) * drift ω (reflectLattice i x) j := by
  unfold drift
  by_cases h : (j : ℕ) < dfix
  · rw [dif_pos h, dif_pos h]
    show sgn (xor (decide (j = i)) (ω ⟨j, h⟩ (planeReflect i j (transverse j x))))
      = (if j = i then -1 else 1) * sgn (ω ⟨j, h⟩ (transverse j (reflectLattice i x)))
    rw [planeReflect_transverse]
    by_cases hji : j = i
    · rw [if_pos hji, decide_eq_true hji]
      cases ω ⟨j, h⟩ (transverse j (reflectLattice i x)) <;> simp [sgn]
    · rw [if_neg hji, decide_eq_false hji]
      cases ω ⟨j, h⟩ (transverse j (reflectLattice i x)) <;> simp [sgn]
  · rw [dif_neg h, dif_neg h, mul_zero]

end OrientedLines
