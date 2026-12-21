module

public import OrientedLines.Model.TrialMeans
public import OrientedLines.Model.MeanStep
public import OrientedLines.Discrete.ContractionGeometry

/-! # The effective coefficient and the defect on dyadic cubes -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

abbrev dyadicBox (l : ℕ) := Box.originCube (2^l)

theorem dyadicBox_pos (l : ℕ) : 0 < (dyadicBox l).volume :=
  (dyadicBox l).volume_pos_iff.mpr fun _ => by change 0 < 2^l; positivity

def lineWeights (dfix : ℕ) (S ν : ℝ) (i : Axis) : ℝ := if i.val < dfix then S else ν

theorem lineWeights_pos (dfix : ℕ) (hS : 0 < S) (hν : 0 < ν) (i : Axis) :
    0 < lineWeights dfix S ν i := by unfold lineWeights; split <;> assumption

noncomputable def dyadicMultipliers (dfix : ℕ) (hS : 0 < S) (hν : 0 < ν) (l : ℕ) :=
  dyadicStreamCutoff (lineStreamDiagonal dfix S ν) (lineStreamDiagonal_pos hS hν) l

/-- The flux coefficient of the cube with side 2^l. -/
noncomputable def dyadicDiffusivity (hd : 0 < dfix) (hν : 0 < ν) (l : ℕ) : ℝ :=
  (exists_cutoff_expected_canonical (dyadicBox l) (fun _ => by change 0 < 2^l; positivity)
    (fun _ _ => rfl) (fun _ _ => rfl) ν hν hd (by positivity : 0 < (2:ℝ)⁻¹^l)).choose

theorem dyadicDiffusivity_ge (hd : 0 < dfix) (hν : 0 < ν) (l : ℕ) :
    ν ≤ dyadicDiffusivity hd hν l :=
  (exists_cutoff_expected_canonical (dyadicBox l) (fun _ => by change 0 < 2^l; positivity)
    (fun _ _ => rfl) (fun _ _ => rfl) ν hν hd (by positivity : 0 < (2:ℝ)⁻¹^l)).choose_spec.1

theorem dyadicDiffusivity_pos (hd : 0 < dfix) (hν : 0 < ν) (l : ℕ) :
    0 < dyadicDiffusivity hd hν l := hν.trans_le (dyadicDiffusivity_ge hd hν l)

/-- The flux coefficient depends on the cutoff but is independent of the
positive parameter in the Fourier representation. -/
theorem dyadic_canonical (hd : 0 < dfix) (hν : 0 < ν) (l : ℕ) (hS : 0 < S) :
    (dyadicBox l).CanonicalMean (dyadicBox_pos l) hν (dyadicMultipliers dfix hS hν l)
      (lineWeights dfix (dyadicDiffusivity hd hν l) ν) :=
  (exists_cutoff_expected_canonical (dyadicBox l) (fun _ => by change 0 < 2^l; positivity)
    (fun _ _ => rfl) (fun _ _ => rfl) ν hν hd (by positivity : 0 < (2:ℝ)⁻¹^l)).choose_spec.2
      (lineStreamDiagonal dfix S ν) (lineStreamDiagonal_pos hS hν)

/-- The trace defect at the scale's own normalization and Fourier parameter. -/
noncomputable def dyadicDefect (hd : 0 < dfix) (hν : 0 < ν) (l : ℕ) : ℝ :=
  (dyadicBox l).meanGradientDefect (dyadicBox_pos l) hν
    (dyadicMultipliers dfix (dyadicDiffusivity_pos hd hν l) hν l)
    (lineWeights dfix (dyadicDiffusivity hd hν l) ν)

/-- The range of admissible initial scales in Section 4. -/
def dyadicRange (dfix : ℕ) (c₀ C₀ S ν : ℝ) (l : ℕ) : Prop :=
  c₀*S^(3/2:ℝ) ≤ 1+Real.log ((2:ℝ)^l) ∧
    if dfix = 2 then 1+Real.log ((2:ℝ)^l) ≤ C₀*Real.sqrt ν*S^(3/2:ℝ)
    else 1+Real.log ((2:ℝ)^l) ≤ C₀*S^2

noncomputable def meanStepB (dfix : ℕ) (S ν : ℝ) (n : ℕ) : ℝ :=
  2*((n:ℝ)*Real.log 2)*ν*meanStepT dfix S ν/(Real.pi*S)

noncomputable def meanStepF (dfix : ℕ) (S ν : ℝ) : ℝ :=
  meanStepT dfix S ν*(1+ν*Real.log S/S)

end OrientedLines
