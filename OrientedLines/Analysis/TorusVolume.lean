module

public import OrientedLines.Analysis.TorusFourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Integrals over a fundamental box of the torus

Ordinary volume on a half-open fundamental box pushes forward to its volume
times the product Haar probability measure.
-/

@[expose] public section

open MeasureTheory Set AddCircle
open scoped ENNReal

namespace OrientedLines.Analysis

variable {ι : Type*} [Fintype ι] {P : ℝ} [hP : Fact (0 < P)]

/-- The quotient map on a half-open fundamental box, with its unnormalised volume. -/
theorem measurePreserving_fundamentalBox (a : ι → ℝ) :
    MeasurePreserving (fun x : ι → ℝ => fun i => (x i : AddCircle P))
      (volume.restrict (Set.univ.pi fun i => Ioc (a i) (a i + P)))
      ((ENNReal.ofReal P) ^ Fintype.card ι • torusMeasure ι P) := by
  classical
  have h := measurePreserving_pi
    (fun i : ι => (volume : Measure ℝ).restrict (Ioc (a i) (a i + P)))
    (fun _ : ι => (volume : Measure (AddCircle P)))
    (fun i : ι => AddCircle.measurePreserving_mk P (a i))
  have ht : (Measure.pi fun _ : ι => (volume : Measure (AddCircle P))) =
      (ENNReal.ofReal P) ^ Fintype.card ι • torusMeasure ι P := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.smul_apply, torusMeasure, Measure.pi_pi]
    simp_rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  refine ⟨h.measurable, ?_⟩
  change Measure.map _ ((Measure.pi fun _ : ι => (volume : Measure ℝ)).restrict _) = _
  rw [Measure.restrict_pi_pi, h.map_eq, ht]

/-- Specialisation to the symmetric half-open fundamental box. -/
theorem measurePreserving_symmetricBox :
    MeasurePreserving (fun x : ι → ℝ => fun i => (x i : AddCircle P))
      (volume.restrict (Set.univ.pi fun _ : ι => Ioc (-(P / 2)) (P / 2)))
      ((ENNReal.ofReal P) ^ Fintype.card ι • torusMeasure ι P) := by
  have h : -(P / 2) + P = P / 2 := by ring
  simpa only [h] using measurePreserving_fundamentalBox (P := P) (fun _ : ι => -(P / 2))

/-- The real integral on the fundamental box is the torus integral times the box volume. -/
theorem integral_symmetricBox (f : (ι → AddCircle P) → ℝ) (hf : Measurable f) :
    (∫ x in Set.univ.pi (fun _ : ι => Ioc (-(P / 2)) (P / 2)),
        f (fun i => (x i : AddCircle P))) =
      P ^ Fintype.card ι * ∫ θ, f θ ∂torusMeasure ι P := by
  have h := measurePreserving_symmetricBox (ι := ι) (P := P)
  calc
    _ = ∫ θ, f θ ∂Measure.map
          (fun x : ι → ℝ => fun i => (x i : AddCircle P))
          (volume.restrict (Set.univ.pi fun _ : ι => Ioc (-(P / 2)) (P / 2))) :=
      (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by
      rw [h.map_eq, integral_smul_measure, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hP.out.le, smul_eq_mul]

end OrientedLines.Analysis
