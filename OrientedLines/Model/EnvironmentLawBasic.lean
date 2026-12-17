module

public import Mathlib.Probability.Independence.InfinitePi
public import OrientedLines.Model.Environment

/-!
# The line orientations are fair and independent

These lemmas were written and checked by the independent audit of the statement of
Theorem 1.1 (17 December 2026).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory OrientedLines
open scoped ENNReal NNReal

namespace OrientedLines

/-- each line orientation is a fair coin under the law of the environment -/
theorem map_eval_environmentLaw (dfix : ℕ) (i : OrientedAxis dfix) (u : TransversePlane i.1) :
    (environmentLaw dfix).map (fun ω => ω i u) = fairOrientation := by
  unfold environmentLaw
  have h1 := (measurePreserving_eval_infinitePi
    (fun i : OrientedAxis dfix =>
      Measure.infinitePi fun _ : TransversePlane i.1 => fairOrientation) i).map_eq
  have h2 := (measurePreserving_eval_infinitePi
    (fun _ : TransversePlane i.1 => fairOrientation) u).map_eq
  have hcomp : (fun ω : Environment dfix => ω i u) =
      (fun f : TransversePlane i.1 → Bool => f u) ∘ (fun ω : Environment dfix => ω i) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply u) (measurable_pi_apply i), h1, h2]

/-- `ℙ(ω(x,i) = 1) = 1/2` at the points of the plane `U_i` -/
theorem prob_orientation_pos (dfix : ℕ) (i : OrientedAxis dfix) (u : TransversePlane i.1) :
    environmentLaw dfix {ω | ω i u = true} = 2⁻¹ := by
  have h := map_eval_environmentLaw dfix i u
  have hm : Measurable (fun ω : Environment dfix => ω i u) :=
    (measurable_pi_apply u).comp (measurable_pi_apply i)
  have : environmentLaw dfix {ω | ω i u = true} =
      ((environmentLaw dfix).map (fun ω => ω i u)) {true} := by
    rw [Measure.map_apply hm (measurableSet_singleton true)]
    rfl
  rw [this, h]
  simp [fairOrientation]

/-- the orientations of the lines parallel to different oriented axes are independent -/
theorem iIndep_axes (dfix : ℕ) :
    iIndepFun (fun (i : OrientedAxis dfix) (ω : Environment dfix) => ω i) (environmentLaw dfix) := by
  unfold environmentLaw
  exact iIndepFun_infinitePi
    (P := fun i : OrientedAxis dfix =>
      Measure.infinitePi fun _ : TransversePlane i.1 => fairOrientation)
    (X := fun _ x => x) (fun _ => measurable_id)

/-- the orientations of the lines parallel to a given axis are independent -/
theorem iIndep_lines (i : Axis) :
    iIndepFun (fun (u : TransversePlane i) (f : TransversePlane i → Bool) => f u)
      (Measure.infinitePi fun _ : TransversePlane i => fairOrientation) :=
  iIndepFun_infinitePi (P := fun _ : TransversePlane i => fairOrientation)
    (X := fun _ x => x) (fun _ => measurable_id)

end OrientedLines
