module

public import OrientedLines.Model.LowLineBounds

/-! # Low-frequency support of the reference corrector and flux -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

private theorem ae_sqRadius_ne (i : OrientedAxis dfix) (v : ℝ) :
    ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} (2*Real.pi), ∑ j, ‖θ j‖^2 ≠ v := by
  have hJ : Fintype.card {j : Axis // j ≠ i.1} = 2 := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    decide
  rw [ae_iff]
  simpa only [not_not] using torus_measure_sqRadius_eq_zero hJ v

namespace LowMultiplier

variable {R r A : ℝ} {i : OrientedAxis dfix}
  {σ : {j : Axis // j ≠ i.1} → ℝ}
  (hσ : ∀ j, 0 < σ j) (hr : 0 < r)

private theorem annulus_notMem (hA : 0 ≤ A) (hAR : A ≤ R⁻¹) (θ : {j : Axis // j ≠ i.1} → AddCircle (2*Real.pi))
    (hθ : ∑ j, ‖θ j‖^2 ≠ (R⁻¹)^2) (h : (R⁻¹)^2 ≤ ∑ j, ‖θ j‖^2) :
    θ ∉ (annulusCutoff hσ hr A).set := by
  rw [annulusCutoff_set]
  intro hm
  change r^2 < ∑ j, ‖θ j‖^2 ∧ ∑ j, ‖θ j‖^2 ≤ A^2 at hm
  exact hθ (le_antisymm (hm.2.trans (pow_le_pow_left₀ hA hAR 2)) h)

theorem inverseCutLp_annulus (hA : 0 ≤ A) (hAR : A ≤ R⁻¹) :
    LowMultiplier R (inverseCutLp (annulusCutoff hσ hr A)) := by
  let K := annulusCutoff hσ hr A
  refine ⟨?_,inverseCutLp_coeff_im_eq_zero _ (fun θ => by simp [annulusCutoff_set,norm_neg])⟩
  filter_upwards [(memLp_inverseCutMul K).coeFn_toLp,ae_sqRadius_ne i ((R⁻¹)^2)] with θ h₁ h₂ hθ
  have hm := annulus_notMem hσ hr hA hAR θ h₂ hθ
  rw [inverseCutLp,h₁]
  unfold inverseCutMul
  exact Set.indicator_of_notMem (show θ ∉ K.set from hm) _

theorem cutLp_annulus (hA : 0 ≤ A) (hAR : A ≤ R⁻¹) (j : {j : Axis // j ≠ i.1}) :
    LowMultiplier R (cutLp (annulusCutoff hσ hr A) j) := by
  let K := annulusCutoff hσ hr A
  refine ⟨?_,cutLp_coeff_real _ (fun θ => by simp [annulusCutoff_set,norm_neg]) j⟩
  filter_upwards [(memLp_cutMul σ K.measurableSet' K.bound_pos K.le_denom j 2).coeFn_toLp,
    ae_sqRadius_ne i ((R⁻¹)^2)] with θ h₁ h₂ hθ
  have hm := annulus_notMem hσ hr hA hAR θ h₂ hθ
  rw [cutLp,h₁]
  unfold cutMul
  exact Set.indicator_of_notMem (show θ ∉ K.set from hm) _

variable (m : StreamMultipliers dfix (2*Real.pi)) (hm : ∀ i j, LowMultiplier R (m i j))
    (a : OrientedAxis dfix) (k l : Axis)

include hm in
theorem familyEntry : LowMultiplier R (familyStreamEntry m a k l) := by
  unfold familyStreamEntry
  split_ifs
  · exact hm _ _
  all_goals exact zero

include hm in
theorem familyCoeff : LowMultiplier R (familyStreamCoeff m a k l) := by
  exact ((familyEntry m hm a l k).sub (familyEntry m hm a k l)).smul 2

include hm in
theorem fullStream (p : Axis → ℝ) : LowMultiplier R (fullStreamMultiplier m p k a) := by
  unfold fullStreamMultiplier
  apply finset_sum
  intro l _
  have h := familyCoeff m hm a k l
  exact (h.add (h.charMul _)).smul (p l/2)

include hm in
theorem referenceFlux (p : Axis → ℝ) :
    LowMultiplier R (referenceFluxMultiplier m p k a) := by
  exact (fullStream m hm a k p).add ((familyEntry m hm a a.1 k).smul (-2*p a.1))

end LowMultiplier

theorem streamEntryLineCoeffs_mem_low {R : ℝ} (m : StreamMultipliers dfix (2*Real.pi))
    (hm : ∀ i j, LowMultiplier R (m i j)) (x : Lattice) (i j : Axis) :
    streamEntryLineCoeffs m x i j ∈ lowLineCoeffs dfix R := by
  unfold streamEntryLineCoeffs
  split_ifs
  · exact multiplierLineCoeffs_mem_low _ _ _ ((hm _ _).charMul _)
  all_goals exact Submodule.zero_mem _

theorem streamLineCoeffs_mem_low {R : ℝ} (m : StreamMultipliers dfix (2*Real.pi))
    (hm : ∀ i j, LowMultiplier R (m i j)) (x : Lattice) (i j : Axis) :
    streamLineCoeffs m x i j ∈ lowLineCoeffs dfix R :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ (streamEntryLineCoeffs_mem_low m hm x j i)
    (streamEntryLineCoeffs_mem_low m hm x i j))

end OrientedLines
