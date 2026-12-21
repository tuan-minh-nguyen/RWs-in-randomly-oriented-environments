module

public import OrientedLines.Model.ReferenceVariance
public import OrientedLines.Model.ReferenceCancellation

/-! # The band variance of the divergence-free reference flux -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

variable {r R : ℝ}

theorem fullStreamLp_variance_le (m : StreamMultipliers dfix (2*Real.pi)) (p : Axis → ℝ) :
    (∑ j, ‖fullStreamLp m p j‖^2) ≤ 3 * streamBandVariance m p := by
  rw [streamBandVariance,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have he : ‖fullStreamLp m p j‖^2 =
      ∫ ω, (streamFull (multiplierPlaquette m ω) (constField p) 0 j)^2 ∂environmentLaw dfix := by
    rw [l2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [ae_streamFull_multiplierPlaquette m p 0 j] with ω h
    rw [h,translate_zero,Real.norm_eq_abs,sq_abs]
  rw [he]
  simpa using Box.integral_sq_streamFull_constField_le (multiplierPlaquette m)
    (memLp_multiplierPlaquette m) (integral_multiplierPlaquette_sq_stationary m) p 0 j

private theorem reference_stream_three (hs : 0 < S) (hν : 0 < ν) (hr : 0 < r) (hR : r ≤ R)
    (p : Axis → ℝ) :
    let m := lineAnnulusMultipliers (lineStreamDiagonal 3 S ν) (lineStreamDiagonal_pos hs hν) hr R
    streamBandVariance m (referenceGradientData 3 S ν p) ≤
      4 * Real.pi * Real.log (R/r) * S⁻¹ * ∑ i, p i^2 := by
  intro m
  let v := referenceGradientData 3 S ν p
  have he (i : Axis) : v i^2 = p i^2/S := by
    simp only [v,referenceGradientData,lineWeights,if_pos i.isLt,div_pow,Real.sq_sqrt hs.le]
  have h (i j : Axis) :
      (∫ ω,(multiplierPlaquette m ω 0 i j)^2 ∂environmentLaw 3) ≤ 2*Real.pi*Real.log (R/r) := by
    have hv := varband_three hs hν hr hR i j
    have hc (ω : Environment 3) : multiplierPlaquette m ω 0 i j = lineAnnulusStream 3 hs hν hr R i j ω := by
      simp [m,multiplierPlaquette,stationaryPlaquette,translate_zero,lineAnnulusStream,lineAnnulusMultipliers]
      rfl
    simp_rw [hc]
    exact hv
  have hx (i j : Axis) := mul_le_mul_of_nonneg_left (h i j) (by positivity : 0 ≤ v i^2 + v j^2)
  rw [streamBandVariance_eq_three]
  refine (add_le_add (add_le_add (hx 0 1) (hx 0 2)) (hx 1 2)).trans_eq ?_
  simp only [he,Fin.sum_univ_three]
  ring

variable (hs : 0 < S) (hν : 0 < ν) (hr : 0 < r)
  (hdim : dfix = 2 ∨ dfix = 3) (hR : r ≤ R) (hR' : R ≤ 1) (h₂ : R ≤ 2*r) (hsν : ν ≤ S)

include hdim hR h₂ hsν in
theorem reference_stream_variance_le (p : Axis → ℝ) (hp : ∑ j, p j^2 ≤ 1) :
    let m := lineAnnulusMultipliers (lineStreamDiagonal dfix S ν) (lineStreamDiagonal_pos hs hν) hr R
    streamBandVariance m (referenceGradientData dfix S ν p) ≤ 16*ν*meanStepT dfix S ν := by
  intro m
  have ht : 0 < meanStepT dfix S ν := by unfold meanStepT; split <;> positivity
  have h : streamBandVariance m (referenceGradientData dfix S ν p) ≤
      4 * Real.pi * Real.log (R/r) * (ν*meanStepT dfix S ν) * ∑ j, p j^2 := by
    rcases hdim with rfl|rfl
    · rw [show ν*meanStepT 2 S ν = (Real.sqrt (S*ν))⁻¹ by simp [meanStepT]; field_simp]
      exact streamBandVariance_two_le hs hν hsν hr hR p
    · rw [show ν*meanStepT 3 S ν = S⁻¹ by simp [meanStepT]; field_simp]
      exact reference_stream_three hs hν hr hR p
  refine h.trans ?_
  have hlog := log_band_ratio_le hr hR h₂
  have hl : 0 ≤ Real.log (R/r) := Real.log_nonneg ((one_le_div₀ hr).mpr hR)
  calc
    _ ≤ 4 * 4 * 1 * (ν*meanStepT dfix S ν) * 1 := by gcongr; exact Real.pi_lt_four.le
    _ = _ := by ring

include hdim hR hR' h₂ hsν in
theorem band_reference_flux_le (p : Axis → ℝ) (hp : ∑ j, p j^2 ≤ 1) :
    let K := referenceCutoffs dfix hs hν hr R
    let P := referenceGradientData dfix S ν p
    (∑ j, ‖referenceFluxLp K P j‖^2) ≤ 100 * ν * meanStepT dfix S ν := by
  intro K P
  let a := lineWeights dfix S ν
  let m := lineAnnulusMultipliers (lineStreamDiagonal dfix S ν) (lineStreamDiagonal_pos hs hν) hr R
  let f := referenceCorrector dfix hs hν hr R p
  have h (j : Axis) : ‖referenceFluxLp K P j‖^2 ≤ 2*‖fullStreamLp m P j‖^2 +
      2*S*(a j * ‖gradientLp j f‖^2) := by
    have ha : 0 < a j := lineWeights_pos dfix hs hν j
    have ha' : a j ≤ S := by unfold a lineWeights; split <;> first | exact hsν | exact le_rfl
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (fullStreamLp m P j)
      (a j • gradientLp j f)) 2).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    nlinarith only [sq_nonneg (‖fullStreamLp m P j‖ - a j*‖gradientLp j f‖),
      mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ a j * ‖gradientLp j f‖^2)]
  have h₁ : (∑ j, ‖fullStreamLp m P j‖^2) ≤ 3*(16*ν*meanStepT dfix S ν) :=
    (fullStreamLp_variance_le m P).trans (mul_le_mul_of_nonneg_left
      (reference_stream_variance_le hs hν hr hdim hR h₂ hsν p hp) (by norm_num))
  have h₂' : (∑ j, a j * ‖gradientLp j f‖^2) * S ≤ 2*ν*meanStepT dfix S ν :=
    (le_div_iff₀ hs).mp (band_reference_gradient_le hs hν hr hdim hR hR' h₂ p hp)
  refine (Finset.sum_le_sum (fun j _ => h j)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith only [h₁,h₂']

/-- The three estimates (refvar), for every real ρ ≥ 2 and hence on
every dyadic band used between R and L. -/
theorem reference_band_variances (hd : dfix = 2 ∨ dfix = 3) (hSν : ν ≤ S)
    {ρ : ℝ} (hρ : 2 ≤ ρ) (p : Axis → ℝ) (hp : ∑ j, p j^2 ≤ 1) :
    let hr₀ : 0 < ρ⁻¹ := inv_pos.mpr (by linarith)
    let f := referenceCorrector dfix hs hν hr₀ (2*ρ⁻¹) p
    let K := referenceCutoffs dfix hs hν hr₀ (2*ρ⁻¹)
    let v := referenceFluxLp K (referenceGradientData dfix S ν p)
    let t := meanStepT dfix S ν
    (∑ j, lineWeights dfix S ν j * ‖gradientLp j f‖^2) ≤ 2*ν*t/S ∧
      S*ρ⁻¹^2*‖f‖^2 ≤ 8*t ∧ (∑ j, ‖v j‖^2)/ν ≤ 100*t := by
  intro hr₀ f K v t
  have h₁ : ρ⁻¹ ≤ 2*ρ⁻¹ := by linarith
  have h₂' : 2*ρ⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < ρ)]
    linarith
  refine ⟨band_reference_gradient_le hs hν hr₀ hd h₁ h₂' le_rfl p hp,
    band_reference_corrector_le hs hν hr₀ hd h₁ h₂' le_rfl hSν p hp, (div_le_iff₀ hν).mpr ?_⟩
  exact (band_reference_flux_le hs hν hr₀ hd h₁ h₂' le_rfl hSν p hp).trans_eq (by unfold t; ring)

end OrientedLines
