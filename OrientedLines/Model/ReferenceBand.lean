module

public import OrientedLines.Model.ReferenceFluxVariance

/-! # Transverse Fourier representation of the reference flux on a band -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix

/-- The stream and the weighted corrector gradient have the same support. -/
noncomputable def referenceFluxMultiplier (m : StreamMultipliers dfix (2*Real.pi))
    (p : Axis → ℝ) (j : Axis) (i : OrientedAxis dfix) : TransverseLp i :=
  fullStreamMultiplier m p j i + ((-2 * p i.1 : ℝ) : ℂ) • familyStreamEntry m i i.1 j

theorem referenceFluxLp_representation {a : Axis → ℝ}
    (Ks : ∀ i : OrientedAxis dfix, Cutoff (fun j : {j : Axis // j ≠ i.1} => a j.1) (2*Real.pi))
    (p : Axis → ℝ) (j : Axis) :
    referenceFluxLp Ks p j = realPartLp (∑ i, multiplierField i
      (referenceFluxMultiplier (fun i k => cutLp (Ks i) k) p j i)) := by
  simp only [referenceFluxLp,referencePotential_gradient,referenceFluxMultiplier,
    multiplierField_add,multiplierField_smul,Finset.sum_add_distrib,map_add,map_sum,
    realPartLp_real_smul,fullStreamLp]

theorem supportedOnBand_referenceFlux {ρ : ℝ} (m : StreamMultipliers dfix (2*Real.pi))
    (hm : ∀ i j, supportedOnBand ρ (m i j)) (p : Axis → ℝ) (j : Axis) (i : OrientedAxis dfix) :
    supportedOnBand ρ (referenceFluxMultiplier m p j i) :=
  supportedOnBand_add (supportedOnBand_fullStreamMultiplier m hm p j i)
    (supportedOnBand_smul _ (supportedOnBand_familyStreamEntry m hm i i.1 j))

theorem ae_im_referenceFluxMultiplier (m : StreamMultipliers dfix (2*Real.pi))
    (hm : ∀ i j, ∀ᵐ ω ∂μ, (multiplierField i (m i j) ω).im = 0) (p : Axis → ℝ) (j : Axis) :
    ∀ᵐ ω ∂μ, ((∑ i, multiplierField i (referenceFluxMultiplier m p j i)) ω).im = 0 := by
  simp only [referenceFluxMultiplier,multiplierField_add,Finset.sum_add_distrib]
  apply ae_im_complexLp_add _ _ (ae_im_sum_fullStreamMultiplier m hm p j)
  apply ae_im_sum_eq_zero
  intro i _
  rw [multiplierField_smul]
  exact ae_im_complexLp_smul_real _ _ (ae_im_familyStreamEntry_field m hm i i.1 j)

/-- Projection of Vρ onto gradients on a cube of side n, in the
normalization of (reference.boundary). -/
theorem exists_reference_band_projection_constant (dfix : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Box 3) (n ρ : ℕ), (∀ i, U.size i = n) → 0 < n →
      ∀ (hρ : 2 ≤ ρ) {S ν : ℝ} (hs : 0 < S) (hν : 0 < ν), ν ≤ S →
      (dfix = 2 ∨ dfix = 3) → ∀ p : Axis → ℝ, (∑ i, p i^2) ≤ 1 →
      let hr : 0 < (ρ:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < ρ by omega))
      let v := referenceFluxLp (referenceCutoffs dfix hs hν hr (2/(ρ:ℝ)))
        (referenceGradientData dfix S ν p)
      (∫ ω, ‖U.gradientProjection (U.weightedEdgeRestrict
        (fun x j => v j (translate x ω)))‖^2 ∂environmentLaw dfix) / ν ≤ C * (ρ:ℝ) / n * meanStepT dfix S ν := by
  obtain ⟨C,hC,h⟩ := exists_stationary_band_projection_constant (dfix:=dfix)
  refine ⟨100*C,by positivity,?_⟩
  intro U n ρ hn hn₀ hρ S ν hs hν hS hd p hp hr v
  let m := lineAnnulusMultipliers (lineStreamDiagonal dfix S ν) (lineStreamDiagonal_pos hs hν) hr (2/(ρ:ℝ))
  let P := referenceGradientData dfix S ν p
  have hρ₀ : 0 < ρ := by omega
  have hρ' : 2 ≤ (ρ:ℝ) := by exact_mod_cast hρ
  have hm := supportedOnBand_lineAnnulusMultipliers (lineStreamDiagonal dfix S ν)
    (lineStreamDiagonal_pos hs hν) (ρ:ℝ) (by positivity)
  have ht : 0 < meanStepT dfix S ν := by unfold meanStepT; split <;> positivity
  have hV : (∑ j, ‖v j‖^2) ≤ 100 * meanStepT dfix S ν * ν := by
    have hh := (reference_band_variances hs hν hd hS hρ' p hp).2.2
    rw [← div_eq_mul_inv] at hh
    exact (div_le_iff₀ hν).mp hh
  let σ := Real.sqrt (100 * meanStepT dfix S ν * ν)
  have hσ : σ^2 = 100 * meanStepT dfix S ν * ν := Real.sq_sqrt (by positivity)
  have hproj := h U n ρ hn hn₀ hρ₀ σ (Real.sqrt_nonneg _) (referenceFluxMultiplier m P)
    (fun j i => (supportedOnBand_referenceFlux m hm P j i).mono fun θ hθ hx => by
      obtain ⟨h₁,h₂⟩ := hθ hx
      exact ⟨h₁,h₂.imp (fun h' => by exact_mod_cast h') id⟩)
    (ae_im_referenceFluxMultiplier m (ae_im_lineAnnulusMultipliers _ _ _ _) P) v
    (referenceFluxLp_representation _ P) (sum_adjGradientLp_referenceFlux _ P)
    (hV.trans_eq hσ.symm)
  rw [hσ] at hproj
  exact (div_le_iff₀ hν).mpr (hproj.trans_eq (by ring))

end OrientedLines
