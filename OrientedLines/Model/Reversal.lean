module

public import OrientedLines.Model.LineVariables

/-!
# Reversing every line orientation

The last step of Proposition 2.2 reads: *simultaneous reversal of all line orientations
preserves `ℙ` and changes `κ_R` to `-κ_R`*, from which, after taking expectations and
polarizing, the expected mixed blocks vanish.

This module proves the model half of that sentence. The reversal is the map that negates
every orientation, `ω ↦ (¬ ω)`; it is an involution, it preserves `ℙ` because the fair law
on one orientation is invariant under negation and the orientations are independent, and it
negates every line variable, hence every field built from them.

## Main results

* `OrientedLines.reverse`: the reversal of every line orientation.
* `OrientedLines.measurePreserving_reverse`: it preserves `ℙ`.
* `OrientedLines.lineVar_reverse`: it negates every line variable.
* `OrientedLines.integral_eq_zero_of_reverse_neg`: hence a function the reversal negates has
  expectation zero, which is how the manuscript concludes that the expected mixed blocks
  vanish.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace OrientedLines

variable {dfix : ℕ}

/-- **the reversal of every line orientation** -/
def reverse (ω : Environment dfix) : Environment dfix := fun i u => !(ω i u)

@[simp] theorem reverse_apply (ω : Environment dfix) (i : OrientedAxis dfix)
    (u : TransversePlane i.1) : reverse ω i u = !(ω i u) := rfl

@[simp] theorem reverse_reverse (ω : Environment dfix) : reverse (reverse ω) = ω := by
  funext i u
  simp

theorem measurable_not : Measurable (fun b : Bool => !b) := measurable_of_countable _

theorem measurable_reverse : Measurable (reverse (dfix := dfix)) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun u =>
    measurable_not.comp ((measurable_pi_apply u).comp (measurable_pi_apply i))

/-- the fair law of one orientation is invariant under negation. -/
theorem map_not_fairOrientation : fairOrientation.map (fun b => !b) = fairOrientation := by
  rw [fairOrientation, Measure.map_smul, Measure.map_add _ _ measurable_not]
  simp [Measure.map_dirac' measurable_not, add_comm]

/-- **the law of the environment is invariant under reversing every orientation**: the fair
law on one orientation is, and the orientations are independent. -/
theorem measurePreserving_reverse :
    MeasurePreserving (reverse (dfix := dfix)) (environmentLaw dfix) (environmentLaw dfix) := by
  refine ⟨measurable_reverse, ?_⟩
  have hinner (i : OrientedAxis dfix) :
      (Measure.infinitePi fun _ : TransversePlane i.1 => fairOrientation).map
          (fun (f : TransversePlane i.1 → Bool) u => !(f u))
        = Measure.infinitePi fun _ : TransversePlane i.1 => fairOrientation := by
    rw [Measure.infinitePi_map_pi (μ := fun _ : TransversePlane i.1 => fairOrientation)
      (f := fun _ : TransversePlane i.1 => fun b : Bool => !b) fun _ => measurable_not]
    simp only [map_not_fairOrientation]
  have hmeas (i : OrientedAxis dfix) :
      Measurable (fun (f : TransversePlane i.1 → Bool) u => !(f u)) :=
    measurable_pi_lambda _ fun u => measurable_not.comp (measurable_pi_apply u)
  have hmap := Measure.infinitePi_map_pi
    (μ := fun i : OrientedAxis dfix =>
      Measure.infinitePi fun _ : TransversePlane i.1 => fairOrientation)
    (f := fun (i : OrientedAxis dfix) (f : TransversePlane i.1 → Bool) u => !(f u)) hmeas
  simp only [hinner] at hmap
  exact hmap

/-- **the reversal negates every line variable**. -/
@[simp] theorem lineVar_reverse (k : LineIndex dfix) (ω : Environment dfix) :
    lineVar k (reverse ω) = -lineVar k ω := by
  unfold lineVar sgn
  by_cases h : ω k.1 k.2 <;> simp [h]

/-- **the reversal negates the drift field** `ω(x,i)`. -/
@[simp] theorem drift_reverse (ω : Environment dfix) (x : Lattice) (i : Axis) :
    drift (reverse ω) x i = -drift ω x i := by
  unfold drift sgn
  by_cases h : (i : ℕ) < dfix
  · rw [dif_pos h, dif_pos h]
    by_cases hb : ω ⟨i, h⟩ (transverse i x) <;> simp [hb]
  · rw [dif_neg h, dif_neg h, neg_zero]

/-- the reversal as a measurable equivalence, being its own inverse. -/
def reverseEquiv : Environment dfix ≃ᵐ Environment dfix where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse
  measurable_toFun := measurable_reverse
  measurable_invFun := measurable_reverse

theorem integral_reverse (f : Environment dfix → ℝ) :
    ∫ ω, f (reverse ω) ∂(environmentLaw dfix) = ∫ ω, f ω ∂(environmentLaw dfix) :=
  measurePreserving_reverse.integral_comp
    (reverseEquiv (dfix := dfix)).measurableEmbedding f

/-- **a function the reversal negates has expectation zero**: this is how Proposition 2.2
concludes, after polarizing, that the expected mixed blocks vanish. -/
theorem integral_eq_zero_of_reverse_neg {f : Environment dfix → ℝ}
    (hodd : ∀ ω, f (reverse ω) = -f ω) :
    ∫ ω, f ω ∂(environmentLaw dfix) = 0 := by
  have h := integral_reverse f
  rw [show (fun ω => f (reverse ω)) = fun ω => -f ω from funext hodd, integral_neg] at h
  linarith

end OrientedLines
