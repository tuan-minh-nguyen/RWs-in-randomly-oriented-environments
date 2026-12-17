module

public import Mathlib.Probability.Independence.Integration
public import OrientedLines.Model.EnvironmentLawBasic
public import OrientedLines.Model.JumpChainKernel

/-!
# The covariance of the drifts

The orientations of distinct lines are independent and fair, and each orientation is
constant along its own line. Consequently, for oriented axes `i` and `j`,

`𝔼[φ_i · (φ_j ∘ τ_x)] = 1` if `i = j` and `x - x_i e_i = 0`, and `0` otherwise,

which is the identity at line 487 of the manuscript. We also record the two independence
statements it rests on: the orientations of lines parallel to different axes are
independent, and so are the orientations of distinct lines parallel to the same axis.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OrientedLines

variable {dfix : ℕ}

theorem integral_sgn_fairOrientation : ∫ b, (sgn b : ℝ) ∂fairOrientation = 0 := by
  rw [fairOrientation, integral_smul_measure,
    integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    integral_dirac, integral_dirac]
  simp [sgn]

/-- independence transfers backwards along a measure-preserving map -/
theorem indepFun_comp_measurePreserving {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : α → β} (hT : MeasurePreserving T μ ν) {X : β → γ} {Y : β → δ}
    (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y ν) :
    IndepFun (fun a => X (T a)) (fun a => Y (T a)) μ := by
  refine (indepFun_iff_map_prod_eq_prod_map_map (f := fun a => X (T a)) (g := fun a => Y (T a))
    (Measurable.aemeasurable (hX.comp hT.measurable))
    (Measurable.aemeasurable (hY.comp hT.measurable))).mpr ?_
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable] at h
  have e1 : μ.map (fun a => (X (T a), Y (T a))) = ν.map (fun b => (X b, Y b)) := by
    rw [show (fun a => (X (T a), Y (T a))) = (fun b => (X b, Y b)) ∘ T from rfl,
      ← Measure.map_map (hX.prodMk hY) hT.measurable, hT.map_eq]
  have e2 : μ.map (fun a => X (T a)) = ν.map X := by
    rw [show (fun a => X (T a)) = X ∘ T from rfl, ← Measure.map_map hX hT.measurable, hT.map_eq]
  have e3 : μ.map (fun a => Y (T a)) = ν.map Y := by
    rw [show (fun a => Y (T a)) = Y ∘ T from rfl, ← Measure.map_map hY hT.measurable, hT.map_eq]
  rw [e1, e2, e3, h]

theorem indepFun_coord_of_ne_axis {i j : OrientedAxis dfix} (hij : i ≠ j)
    (u : TransversePlane i.1) (v : TransversePlane j.1) :
    IndepFun (fun ω : Environment dfix => ω i u) (fun ω => ω j v) (environmentLaw dfix) :=
  ((iIndep_axes dfix).indepFun hij).comp (measurable_pi_apply u) (measurable_pi_apply v)

theorem indepFun_coord_of_ne_line (i : OrientedAxis dfix) {u v : TransversePlane i.1}
    (huv : u ≠ v) :
    IndepFun (fun ω : Environment dfix => ω i u) (fun ω => ω i v) (environmentLaw dfix) := by
  have hT : MeasurePreserving (fun ω : Environment dfix => ω i) (environmentLaw dfix)
      (Measure.infinitePi fun _ : TransversePlane i.1 => fairOrientation) :=
    measurePreserving_eval_infinitePi
      (fun i : OrientedAxis dfix => Measure.infinitePi fun _ : TransversePlane i.1 => fairOrientation) i
  exact indepFun_comp_measurePreserving hT (measurable_pi_apply u) (measurable_pi_apply v)
    ((iIndep_lines i.1).indepFun huv)

theorem measurable_sgn_real : Measurable (fun b : Bool => (sgn b : ℝ)) := measurable_of_countable _

theorem integral_sgn_eval (k : OrientedAxis dfix) (u : TransversePlane k.1) :
    ∫ ω, (sgn (ω k u) : ℝ) ∂environmentLaw dfix = 0 := by
  have hm : Measurable (fun ω : Environment dfix => ω k u) :=
    (measurable_pi_apply u).comp (measurable_pi_apply k)
  rw [← integral_map hm.aemeasurable measurable_sgn_real.aestronglyMeasurable,
    map_eval_environmentLaw dfix k u]
  exact integral_sgn_fairOrientation

theorem drift_eq_sgn {i : Axis} (hi : (i : ℕ) < dfix) (ω : Environment dfix) (x : Lattice) :
    (drift ω x i : ℝ) = (sgn (ω ⟨i, hi⟩ (transverse i x)) : ℝ) := by
  simp [drift, hi]

/-- **The covariance of the drifts** (line 487 of the manuscript):
`𝔼[φ_i · φ_j ∘ τ_x] = 1` when `i = j` is an oriented axis and `x` lies on the line through
the origin parallel to `e_i`, and `0` otherwise. -/
theorem integral_drift_mul_drift (i j : Axis) (x : Lattice) :
    ∫ ω, (drift ω 0 i : ℝ) * (drift ω x j : ℝ) ∂environmentLaw dfix =
      if i = j ∧ (i : ℕ) < dfix ∧ transverse i x = transverse i 0 then 1 else 0 := by
  by_cases hi : (i : ℕ) < dfix
  · by_cases hj : (j : ℕ) < dfix
    · by_cases hij : i = j
      · subst hij
        by_cases hx : transverse i x = transverse i 0
        · have hpt : ∀ ω : Environment dfix, (drift ω 0 i : ℝ) * (drift ω x i : ℝ) = 1 := by
            intro ω
            rw [drift_eq_sgn hi, drift_eq_sgn hi, hx]
            rcases sgn_eq_one_or (ω ⟨i, hi⟩ (transverse i 0)) with h | h <;> simp [h]
          simp [hpt, hi, hx]
        · have hind : IndepFun (fun ω : Environment dfix => (drift ω 0 i : ℝ))
              (fun ω => (drift ω x i : ℝ)) (environmentLaw dfix) := by
            have h := (indepFun_coord_of_ne_line (dfix := dfix) ⟨i, hi⟩
              (u := transverse i 0) (v := transverse i x)
              (fun h => hx (by rw [h]))).comp measurable_sgn_real measurable_sgn_real
            refine h.congr ?_ ?_ <;>
              exact Filter.Eventually.of_forall fun ω => by simp [drift_eq_sgn hi]
          rw [hind.integral_fun_mul_eq_mul_integral
            ((Int.cast_continuous.measurable.comp (measurable_drift 0 i)).aestronglyMeasurable)
            ((Int.cast_continuous.measurable.comp (measurable_drift x i)).aestronglyMeasurable)]
          rw [integral_congr_ae (Filter.Eventually.of_forall fun ω => drift_eq_sgn hi ω 0),
            integral_sgn_eval]
          simp [hx]
      · have hind : IndepFun (fun ω : Environment dfix => (drift ω 0 i : ℝ))
            (fun ω => (drift ω x j : ℝ)) (environmentLaw dfix) := by
          have h := (indepFun_coord_of_ne_axis (dfix := dfix)
            (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (by simpa using hij)
            (transverse i 0) (transverse j x)).comp measurable_sgn_real measurable_sgn_real
          refine h.congr ?_ ?_ <;>
            exact Filter.Eventually.of_forall fun ω => by simp [drift_eq_sgn, hi, hj]
        rw [hind.integral_fun_mul_eq_mul_integral
          ((Int.cast_continuous.measurable.comp (measurable_drift 0 i)).aestronglyMeasurable)
          ((Int.cast_continuous.measurable.comp (measurable_drift x j)).aestronglyMeasurable)]
        rw [integral_congr_ae (Filter.Eventually.of_forall fun ω => drift_eq_sgn hi ω 0),
          integral_sgn_eval]
        simp [hij]
    · have hz : ∀ ω : Environment dfix, (drift ω x j : ℝ) = 0 := by intro ω; simp [drift, hj]
      simp only [hz, mul_zero, integral_zero]
      rw [eq_comm, if_neg]
      rintro ⟨rfl, h2, -⟩
      exact hj h2
  · have hz : ∀ ω : Environment dfix, (drift ω 0 i : ℝ) = 0 := by intro ω; simp [drift, hi]
    simp only [hz, zero_mul, integral_zero]
    rw [eq_comm, if_neg]
    rintro ⟨-, h2, -⟩
    exact hi h2

end OrientedLines
