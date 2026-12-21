module

public import OrientedLines.Discrete.ShiftedCell
public import OrientedLines.Model.DoublyStochastic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Independent uniform shifts of the environment -/

@[expose] public section
open MeasureTheory Finset
open scoped ENNReal
namespace OrientedLines
open Discrete

variable (R : ℕ) [NeZero R]

noncomputable def cellShiftLaw : Measure (CellShift R) :=
  ((Fintype.card (CellShift R):ℝ≥0∞)⁻¹) • Measure.count

theorem card_cellShift : Fintype.card (CellShift R)=R^3 := by
  simp [CellShift,ZMod.card]

instance cellShiftLaw_probability : IsProbabilityMeasure (cellShiftLaw R) := by
  constructor
  unfold cellShiftLaw
  rw [Measure.smul_apply,smul_eq_mul,Measure.count_univ,ENat.card_eq_coe_fintype_card]
  change ((Fintype.card (CellShift R):ℝ≥0∞)⁻¹)*(Fintype.card (CellShift R):ℝ≥0∞)=1
  exact ENNReal.inv_mul_cancel (by simp [NeZero.ne R]) (by simp)

theorem integral_cellShift (f : CellShift R→ℝ) :
    (∫ θ,f θ ∂cellShiftLaw R)=(R:ℝ)⁻¹^3*∑ θ,f θ := by
  rw [cellShiftLaw,integral_smul_measure,integral_count,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    card_cellShift,Nat.cast_pow,inv_pow,smul_eq_mul]

theorem measurePreserving_cellShift_add (a : CellShift R) :
    MeasurePreserving (fun θ : CellShift R=>θ+a) (cellShiftLaw R) (cellShiftLaw R) := by
  have hm : Measurable (fun θ : CellShift R=>θ+a) := measurable_of_countable _
  refine ⟨hm,Measure.ext_of_singleton fun θ=>?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton θ)]
  have h : (fun t : CellShift R=>t+a) ⁻¹' {θ} = {θ-a} := by
    ext t
    exact eq_sub_iff_add_eq.symm
  rw [h,cellShiftLaw,Measure.smul_apply,Measure.smul_apply,Measure.count_singleton,Measure.count_singleton]

abbrev ShiftedEnvironment (dfix R : ℕ) := Environment dfix × CellShift R

noncomputable def shiftedEnvironmentLaw (dfix : ℕ) : Measure (ShiftedEnvironment dfix R) :=
  (environmentLaw dfix).prod (cellShiftLaw R)

instance shiftedEnvironmentLaw_probability (dfix : ℕ) :
    IsProbabilityMeasure (shiftedEnvironmentLaw R dfix) := by
  unfold shiftedEnvironmentLaw
  infer_instance

variable {R} {dfix : ℕ}

/-- Joint translation of the orientations and of the independent shift. -/
def shiftedTranslate (x : Site 3) (w : ShiftedEnvironment dfix R) :
    ShiftedEnvironment dfix R :=
  (translate x w.1,w.2+cellResidue R x)

theorem measurePreserving_shiftedTranslate (x : Site 3) :
    MeasurePreserving (shiftedTranslate (R:=R) x)
      (shiftedEnvironmentLaw R dfix) (shiftedEnvironmentLaw R dfix) :=
  (measurePreserving_translate (dfix:=dfix) x).prod (measurePreserving_cellShift_add R (cellResidue R x))

omit [NeZero R] in
@[simp] theorem shiftedTranslate_zero (w : ShiftedEnvironment dfix R) :
    shiftedTranslate (0:Site 3) w=w := by
  have hz : cellResidue R (0:Site 3)=0 := by funext i; exact Int.cast_zero
  simp [shiftedTranslate,hz]

omit [NeZero R] in
theorem shiftedTranslate_comp (x y : Site 3) (w : ShiftedEnvironment dfix R) :
    shiftedTranslate x (shiftedTranslate y w)=shiftedTranslate (x+y) w := by
  simp only [shiftedTranslate,translate_translate,cellResidue_add]
  congr 1
  abel

end OrientedLines
