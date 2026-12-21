module

public import OrientedLines.Analysis.ReferenceIntegral
public import OrientedLines.Model.StreamBand

/-! # The stationary Poisson equation for the reference fields of Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

/-- The operator H with positive diagonal coefficients in (refpair). -/
noncomputable def weightedLaplacianLp (a : Axis → ℝ) : EnvL2 dfix →ₗ[ℝ] EnvL2 dfix where
  toFun f := (1/2:ℝ) • ∑ j, adjGradientLp j (a j • gradientLp j f)
  map_add' f g := by
    simp only [adjGradientLp,gradientLp,map_add,add_sub_add_comm,smul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [RingHom.id_apply,adjGradientLp,gradientLp,map_smul,← smul_sub,smul_comm _ c,
      ← Finset.smul_sum]

theorem inner_weightedLaplacianLp (a : Axis → ℝ) (f : EnvL2 dfix) :
    (∑ j, a j*‖gradientLp j f‖^2) = 2*inner ℝ f (weightedLaplacianLp a f) := by
  have h (j : Axis) (g : EnvL2 dfix) :
      inner ℝ f (adjGradientLp j g) = inner ℝ (gradientLp j f) g := by
    rw [adjGradientLp,gradientLp,inner_sub_left,inner_sub_right,inner_transLp]
  simp only [weightedLaplacianLp,LinearMap.coe_mk,AddHom.coe_mk,real_inner_smul_right,
    inner_sum,h,real_inner_self_eq_norm_sq]
  ring

variable {a : Axis → ℝ} (i : OrientedAxis dfix)
  (K : Cutoff (fun j : {j : Axis // j ≠ i.1} => a j.1) (2*Real.pi))

/-- The inverse of H on the part of the drift in one transverse band. -/
noncomputable def referenceAxisPotential : EnvL2 dfix :=
  (2:ℝ) • realPartLp (multiplierField i (inverseCutLp K))

noncomputable def referenceAxisDrift : EnvL2 dfix :=
  realPartLp (multiplierField i (indicatorLp K))

private theorem weighted_inverse_grad (j : {j : Axis // j ≠ i.1}) :
    a j.1 • gradientLp j.1 (realPartLp (multiplierField i (inverseCutLp K))) =
      -realPartLp (multiplierField i (cutLp K j)) := by
  rw [← realPartLp_fieldGrad_eq,fieldGrad_multiplierField,transversePart_unitVec_of_ne j.2,
    ← map_smul,← map_neg]
  congr 1
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),← multiplierField_smul,
    cutLp_eq_gradient_inverseCutLp,neg_smul]
  rw [show multiplierField i _ = _ from
    (map_neg (multiplierFieldHom i (2*Real.pi)) ((a j.1 : ℂ) •
      (charMul (Pi.single j 1) (inverseCutLp K)-inverseCutLp K))),neg_neg]
  rfl

/-- The equation on each transverse torus, with the actual drift multiplier. -/
theorem referenceAxisPotential_poisson :
    weightedLaplacianLp a (referenceAxisPotential i K) = referenceAxisDrift i K := by
  let f := realPartLp (multiplierField i (inverseCutLp K))
  have hf : gradientLp i.1 f = 0 := by
    unfold f
    rw [← realPartLp_fieldGrad_eq,fieldGrad_self_multiplierField,map_zero]
  have he (j : {j : Axis // j ≠ i.1}) :
      adjGradientLp j.1 (a j.1 • gradientLp j.1 f) =
        -realPartLp (fieldGradStar j.1 (multiplierField i (cutLp K j))) := by
    rw [show a j.1 • gradientLp j.1 f = _ from weighted_inverse_grad i K j,realPartLp_fieldGradStar_eq]
    simp only [adjGradientLp,map_neg]
    abel
  rw [referenceAxisPotential,map_smul]
  change (2:ℝ) • (1/2:ℝ) • (∑ j, adjGradientLp j (a j • gradientLp j f)) = _
  rw [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,
    sum_axis_eq_transverse_of_zero i.1 _ (by simp [hf,adjGradientLp])]
  simp_rw [he]
  rw [Finset.sum_neg_distrib,← map_sum,sum_fieldGradStar_cutLp,map_neg,neg_neg]
  rfl

theorem referenceAxis_inner_other (hK : ∀ θ, -θ ∈ K.set ↔ θ ∈ K.set)
    (i' : OrientedAxis dfix) (hi : i ≠ i')
    (K' : Cutoff (fun j : {j : Axis // j ≠ i'.1} => a j.1) (2*Real.pi))
    (hK' : ∀ θ, -θ ∈ K'.set ↔ θ ∈ K'.set) :
    inner ℝ (referenceAxisPotential i K) (referenceAxisDrift i' K') = 0 := by
  have h₁ : ∀ᵐ ω ∂environmentLaw dfix, (multiplierField i (inverseCutLp K) ω).im = 0 :=
    ae_im_sliceField_eq_zero _ (inverseCutLp_coeff_im_eq_zero K hK)
  have h₂ : ∀ᵐ ω ∂environmentLaw dfix, (multiplierField i' (indicatorLp K') ω).im = 0 :=
    ae_im_sliceField_eq_zero _ (indicatorLp_coeff_im_eq_zero K' hK')
  rw [referenceAxisPotential,referenceAxisDrift,real_inner_smul_left,inner_complex_realPart _ _ h₁ h₂,
    inner_multiplierField_of_ne i i' hi]
  simp

theorem referenceAxis_inner (hK : ∀ θ, -θ ∈ K.set ↔ θ ∈ K.set) :
    inner ℝ (referenceAxisPotential i K) (referenceAxisDrift i K) =
      ∫ θ in K.set, 2/denom (fun j => a j.1) θ ∂torusMeasure {j : Axis // j ≠ i.1} (2*Real.pi) := by
  have h₁ : ∀ᵐ ω ∂environmentLaw dfix, (multiplierField i (inverseCutLp K) ω).im = 0 :=
    ae_im_sliceField_eq_zero _ (inverseCutLp_coeff_im_eq_zero K hK)
  have h₂ : ∀ᵐ ω ∂environmentLaw dfix, (multiplierField i (indicatorLp K) ω).im = 0 :=
    ae_im_sliceField_eq_zero _ (indicatorLp_coeff_im_eq_zero K hK)
  rw [referenceAxisPotential,referenceAxisDrift,real_inner_smul_left,inner_complex_realPart _ _ h₁ h₂,
    inner_multiplierField,inner_torusCoeff_eq]
  let σ := fun j : {j : Axis // j ≠ i.1} => a j.1
  have h : inner ℂ (inverseCutLp K) (indicatorLp K) =
      ((∫ θ in K.set, (denom σ θ)⁻¹ ∂torusMeasure {j : Axis // j ≠ i.1} (2*Real.pi) : ℝ) : ℂ) := by
    rw [L2.inner_def,← integral_indicator K.measurableSet',← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_inverseCutMul K).coeFn_toLp,(memLp_indicator_cutoff K).coeFn_toLp]
      with θ h₃ h₄
    rw [inverseCutLp,indicatorLp,h₃,h₄]
    by_cases hθ : θ ∈ K.set
    · simp [σ,RCLike.inner_apply,inverseCutMul,Set.indicator_of_mem hθ]
    · simp [inverseCutMul,Set.indicator_of_notMem hθ]
  rw [h,Complex.ofReal_re,← integral_const_mul]
  simp only [div_eq_mul_inv,σ]

/-- The stationary field χ(p) is the sum of the independent transverse
potentials with the physical gradient coefficients. -/
noncomputable def referencePotential
    (Ks : ∀ i : OrientedAxis dfix, Cutoff (fun j : {j : Axis // j ≠ i.1} => a j.1) (2*Real.pi))
    (p : Axis → ℝ) : EnvL2 dfix :=
  ∑ i : OrientedAxis dfix, p i.1 • referenceAxisPotential i (Ks i)

theorem referencePotential_poisson
    (Ks : ∀ i : OrientedAxis dfix, Cutoff (fun j : {j : Axis // j ≠ i.1} => a j.1) (2*Real.pi))
    (p : Axis → ℝ) :
    weightedLaplacianLp a (referencePotential Ks p) =
      ∑ i : OrientedAxis dfix, p i.1 • referenceAxisDrift i (Ks i) := by
  simp only [referencePotential,map_sum,map_smul,referenceAxisPotential_poisson]

theorem referencePotential_energy
    (Ks : ∀ i : OrientedAxis dfix, Cutoff (fun j : {j : Axis // j ≠ i.1} => a j.1) (2*Real.pi))
    (hKs : ∀ i θ, -θ ∈ (Ks i).set ↔ θ ∈ (Ks i).set) (p : Axis → ℝ) :
    (∑ j, a j*‖gradientLp j (referencePotential Ks p)‖^2) =
      2 * ∑ i : OrientedAxis dfix, (p i.1)^2 *
        ∫ θ in (Ks i).set, 2/denom (fun j => a j.1) θ ∂torusMeasure {j : Axis // j ≠ i.1} (2*Real.pi) := by
  classical
  rw [inner_weightedLaplacianLp,referencePotential_poisson,referencePotential,sum_inner]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_sum,Finset.sum_eq_single k]
  · rw [real_inner_smul_left,real_inner_smul_right,referenceAxis_inner k (Ks k) (hKs k)]
    ring
  · intro j _ hj
    rw [real_inner_smul_left,real_inner_smul_right,
      referenceAxis_inner_other k (Ks k) (hKs k) j (Ne.symm hj) (Ks j) (hKs j),mul_zero,mul_zero]
  · simp

/-- The weighted gradient is a linear combination of the same band
multipliers as the stream, with the longitudinal entry set to zero. -/
theorem referencePotential_gradient
    (Ks : ∀ i : OrientedAxis dfix, Cutoff (fun j : {j : Axis // j ≠ i.1} => a j.1) (2*Real.pi))
    (p : Axis → ℝ) (j : Axis) :
    a j • gradientLp j (referencePotential Ks p) =
      ∑ i : OrientedAxis dfix, (-2*p i.1) • realPartLp
        (multiplierField i (familyStreamEntry (fun i k => cutLp (Ks i) k) i i.1 j)) := by
  have hs (c : ℝ) (f : EnvL2 dfix) : gradientLp j (c • f) = c • gradientLp j f := by
    rw [gradientLp,map_smul,← smul_sub]
    rfl
  rw [referencePotential,gradientLp_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [referenceAxisPotential,hs,hs,smul_smul (p i.1) (2:ℝ),smul_comm (a j),familyStreamEntry,if_pos rfl]
  by_cases h : j ≠ i.1
  · rw [dif_pos h,weighted_inverse_grad i (Ks i) ⟨j,h⟩,smul_neg,← neg_smul]
    rw [show -(p i.1 * 2) = -2*p i.1 by ring]
  · rw [dif_neg h,not_ne_iff.mp h,← realPartLp_fieldGrad_eq,fieldGrad_self_multiplierField,
      multiplierField_zero_fixed,map_zero,smul_zero,smul_zero,smul_zero]

end OrientedLines
