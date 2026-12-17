module

public import Mathlib.Probability.ProductMeasure
public import OrientedLines.Model.JumpChain

/-!
# Translations of the line environment

For `x ∈ ℤ³` the translation `τ_x` of the manuscript is `(τ_x ω)(y, i) = ω(x + y, i)`.
It permutes the lines parallel to each oriented axis. Therefore it preserves the law of
the environment, as stated in Section 1.1 and Section 2.4.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace OrientedLines

noncomputable section

variable {dfix : ℕ}

/-- The translation of the plane `U_i` by the transverse part of `x`. -/
def planeShift (i : Axis) (x : Lattice) : TransversePlane i ≃ TransversePlane i where
  toFun u := transverse i (x + u.1)
  invFun u := transverse i (-x + u.1)
  left_inv u := by
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · subst hj; simpa [transverse] using u.2.symm
    · simp [transverse, Function.update_of_ne hj]
  right_inv u := by
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · subst hj; simpa [transverse] using u.2.symm
    · simp [transverse, Function.update_of_ne hj]

/-- The environment seen from `x`: `(τ_x ω)(y, i) = ω(x + y, i)`. -/
def translate (x : Lattice) (ω : Environment dfix) : Environment dfix :=
  fun i u => ω i (planeShift i.1 x u)

lemma transverse_add_transverse (i : Axis) (x y : Lattice) :
    transverse i (x + (transverse i y).1) = transverse i (x + y) := by
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · subst hj; simp [transverse]
  · simp [transverse, Function.update_of_ne hj]

/-- The translation by `0` is the identity. -/
@[simp] theorem translate_zero (ω : Environment dfix) : translate 0 ω = ω := by
  funext i u
  show ω i (transverse i.1 (0 + u.1)) = ω i u
  congr 1
  apply Subtype.ext
  funext j
  by_cases hj : j = i.1
  · subst hj; simpa [transverse] using u.2.symm
  · simp [transverse, Function.update_of_ne hj]

/-- Translations compose: `τ_x ∘ τ_y = τ_{x+y}`. -/
theorem translate_translate (x y : Lattice) (ω : Environment dfix) :
    translate x (translate y ω) = translate (x + y) ω := by
  funext i u
  show ω i (transverse i.1 (y + (transverse i.1 (x + u.1)).1)) = ω i (transverse i.1 (x + y + u.1))
  rw [transverse_add_transverse]
  congr 2
  ring

/-- `τ_{-x}` undoes `τ_x`. -/
theorem translate_neg_translate (x : Lattice) (ω : Environment dfix) :
    translate (-x) (translate x ω) = ω := by
  rw [translate_translate]
  simp

/-- The defining property of the translation: `(τ_x ω)(y, i) = ω(x + y, i)`. -/
@[simp] theorem drift_translate (x : Lattice) (ω : Environment dfix) (y : Lattice) (i : Axis) :
    drift (translate x ω) y i = drift ω (x + y) i := by
  unfold drift
  split_ifs with h
  · simp only [translate, planeShift, Equiv.coe_fn_mk]
    rw [transverse_add_transverse]
  · rfl

@[simp] theorem jumpRate_translate (x : Lattice) (ω : Environment dfix) (y : Lattice)
    (c : Choice) : jumpRate (translate x ω) y c = jumpRate ω (x + y) c := by
  simp [jumpRate]

lemma measurable_translate (x : Lattice) :
    Measurable (translate x : Environment dfix → Environment dfix) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun u => ?_
  exact (measurable_pi_apply (planeShift i.1 x u)).comp (measurable_pi_apply i)

/-- **The law of the environment is invariant under translations.** -/
theorem measurePreserving_translate (x : Lattice) :
    MeasurePreserving (translate x) (environmentLaw dfix) (environmentLaw dfix) := by
  refine ⟨measurable_translate x, ?_⟩
  have hinner (i : OrientedAxis dfix) :
      (Measure.infinitePi fun _ : TransversePlane i.1 => fairOrientation).map
          (fun (f : TransversePlane i.1 → Bool) u => f (planeShift i.1 x u)) =
        Measure.infinitePi fun _ : TransversePlane i.1 => fairOrientation := by
    have h := Measure.infinitePi_map_piCongrLeft
      (μ := fun _ : TransversePlane i.1 => fairOrientation) (planeShift i.1 x).symm
    convert h using 2
    funext f u
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hmeas (i : OrientedAxis dfix) :
      Measurable (fun (f : TransversePlane i.1 → Bool) u => f (planeShift i.1 x u)) :=
    measurable_pi_lambda _ fun u => measurable_pi_apply _
  have hmap := Measure.infinitePi_map_pi
    (μ := fun i : OrientedAxis dfix =>
      Measure.infinitePi fun _ : TransversePlane i.1 => fairOrientation)
    (f := fun (i : OrientedAxis dfix) (f : TransversePlane i.1 → Bool) u =>
      f (planeShift i.1 x u)) hmeas
  simp only [hinner] at hmap
  exact hmap

end

end OrientedLines
