module

public import OrientedLines.Model.ReferenceIncrement

/-! # Increments of the reference gradient and flux on a single band -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (p : Axis → ℝ) (k : ℕ)

private theorem bandGradientMultiplier_eq (j : Axis) :
    let m := lineAnnulusMultipliers (lineStreamDiagonal d S ν) (lineStreamDiagonal_pos hs hν)
      (by positivity : 0 < ((2:ℝ)^k)⁻¹) (2/2^k)
    let P := referenceGradientData d S ν p
    lineWeights d S ν j • gradientLp j (bandCorrector d hs hν p k) =
      realPartLp (∑ i : OrientedAxis d, multiplierField i
        (((-2*P i.1:ℝ):ℂ) • familyStreamEntry m i i.1 j)) := by
  intro m P
  simp only [bandCorrector,referenceCorrector,referencePotential_gradient,
    multiplierField_smul,map_sum,realPartLp_real_smul]
  rfl

theorem bandCorrector_gradient_increment (hk : 1 < (2:ℝ)^k) (j : Axis) (x y : Lattice) :
    let f := gradientLp j (bandCorrector d hs hν p k)
    ‖transLp x f - transLp y f‖ ≤
      Real.sqrt (∑ i,((x-y) i:ℝ)^2) * (2/(2:ℝ)^k) * ‖f‖ := by
  intro f
  let m := lineAnnulusMultipliers (lineStreamDiagonal d S ν) (lineStreamDiagonal_pos hs hν)
    (by positivity : 0 < ((2:ℝ)^k)⁻¹) (2/2^k)
  let P := referenceGradientData d S ν p
  let M := fun i : OrientedAxis d => ((-2*P i.1:ℝ):ℂ) • familyStreamEntry m i i.1 j
  have hm := supportedOnBand_lineAnnulusMultipliers (lineStreamDiagonal d S ν)
    (lineStreamDiagonal_pos hs hν) ((2:ℝ)^k) (by positivity)
  have hi : ∀ᵐ ω ∂environmentLaw d, ((∑ i, multiplierField i (M i)) ω).im = 0 := by
    apply ae_im_sum_eq_zero
    intro i _
    unfold M
    rw [multiplierField_smul]
    exact ae_im_complexLp_smul_real _ _
      (ae_im_familyStreamEntry_field m (ae_im_lineAnnulusMultipliers _ _ _ _) i i.1 j)
  have hh := norm_transLp_band_sub_le M hk
    (fun i => supportedOnBand_smul _ (supportedOnBand_familyStreamEntry m hm i i.1 j))
    hi (lineWeights d S ν j • f) (bandGradientMultiplier_eq d hs hν p k j) x y
  have ha := lineWeights_pos d hs hν j
  rw [map_smul,map_smul,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ha,
    mul_left_comm _ (lineWeights d S ν j)] at hh
  exact (mul_le_mul_iff_right₀ ha).mp hh

theorem bandFlux_increment (hk : 1 < (2:ℝ)^k) (j : Axis) (x y : Lattice) :
    let f := bandFlux d hs hν p k j
    ‖transLp x f - transLp y f‖ ≤
      Real.sqrt (∑ i,((x-y) i:ℝ)^2) * (2/(2:ℝ)^k) * ‖f‖ := by
  let m := lineAnnulusMultipliers (lineStreamDiagonal d S ν) (lineStreamDiagonal_pos hs hν)
    (by positivity : 0 < ((2:ℝ)^k)⁻¹) (2/2^k)
  let P := referenceGradientData d S ν p
  have hm := supportedOnBand_lineAnnulusMultipliers (lineStreamDiagonal d S ν)
    (lineStreamDiagonal_pos hs hν) ((2:ℝ)^k) (by positivity)
  exact norm_transLp_band_sub_le (referenceFluxMultiplier m P j) hk
    (supportedOnBand_referenceFlux m hm P j)
    (ae_im_referenceFluxMultiplier m (ae_im_lineAnnulusMultipliers _ _ _ _) P j)
    (bandFlux d hs hν p k j) (referenceFluxLp_representation _ P j) x y

theorem reference_band_entry_le (hd : d = 2 ∨ d = 3) (hS : ν ≤ S)
    (hp : ∑ j, p j^2 ≤ 1) (hk : 2 ≤ (2:ℝ)^k) (j : Axis) :
    let t := meanStepT d S ν
    ‖gradientLp j (bandCorrector d hs hν p k)‖^2 ≤ (2*ν*t/S) / lineWeights d S ν j ∧
    ‖bandFlux d hs hν p k j‖^2 ≤ 100*t*ν := by
  intro t
  have hv := reference_band_variances hs hν hd hS hk p hp
  rw [← div_eq_mul_inv] at hv
  constructor
  · rw [le_div_iff₀ (lineWeights_pos d hs hν j),mul_comm]
    exact (Finset.single_le_sum (f:=fun i => lineWeights d S ν i *
      ‖gradientLp i (bandCorrector d hs hν p k)‖^2)
      (fun i _ => mul_nonneg (lineWeights_pos d hs hν i).le (sq_nonneg _))
      (mem_univ j)).trans hv.1
  · exact (Finset.single_le_sum (f:=fun i => ‖bandFlux d hs hν p k i‖^2)
      (fun i _ => sq_nonneg _) (mem_univ j)).trans ((div_le_iff₀ hν).mp hv.2.2)

end OrientedLines
