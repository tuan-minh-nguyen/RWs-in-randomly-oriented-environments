module

public import OrientedLines.Model.ReferenceFlux
public import OrientedLines.Model.LineReferenceIntegral

/-! # Normalized stationary fields and the exact gradient energy in Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

variable (dfix : ℕ) (hs : 0 < S) (hν : 0 < ν) {r : ℝ} (hr : 0 < r) (R : ℝ)

/-- The same annulus on each of the transverse planes, with the diagonal
coefficients of the reference matrix. -/
noncomputable def referenceCutoffs (i : OrientedAxis dfix) :
    Cutoff (fun j : {j : Axis // j ≠ i.1} => lineWeights dfix S ν j.1) (2*Real.pi) :=
  annulusCutoff (lineStreamDiagonal_pos hs hν i) hr R

noncomputable def referenceGradientData (S ν : ℝ) (p : Axis → ℝ) (j : Axis) : ℝ :=
  p j / Real.sqrt (lineWeights dfix S ν j)

noncomputable def referenceCorrector (p : Axis → ℝ) : EnvL2 dfix :=
  referencePotential (referenceCutoffs dfix hs hν hr R) (referenceGradientData dfix S ν p)

/-- The pair (F⁰, g⁰) of (refpair) for normalized data (p,q). -/
noncomputable def referencePair (p q : Axis → ℝ) (ω : Environment dfix) : EdgePair 3 :=
  (fun x j => referenceGradientData dfix S ν p j +
    grad (stationaryField (referenceCorrector dfix hs hν hr R q) ω) x j,
   fun x j => Real.sqrt (lineWeights dfix S ν j)*q j +
    referenceFlux (referenceCutoffs dfix hs hν hr R) (referenceGradientData dfix S ν p) ω x j)

theorem ae_referencePair_div (p q : Axis → ℝ) :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ x, adjDivFull (referencePair dfix hs hν hr R p q ω).2 x = 0 := by
  filter_upwards [ae_adjDivFull_referenceFlux (referenceCutoffs dfix hs hν hr R)
    (referenceGradientData dfix S ν p)] with ω hω x
  simpa only [referencePair,adjDivFull,add_sub_add_left_eq_sub] using hω x

variable {dfix R}

theorem referenceGradientData_oriented (p : Axis → ℝ) (i : OrientedAxis dfix) :
    referenceGradientData dfix S ν p i.1 = p i.1 / Real.sqrt S := by
  simp [referenceGradientData,lineWeights,i.2]

/-- Equation (stationary.gradient), including the common value of the
transverse integrals and the normalization of the data. -/
theorem stationary_gradient (hdim : dfix = 2 ∨ dfix = 3) (hR : r ≤ R) (hR' : R ≤ 1)
    (p : Axis → ℝ) (i₀ : OrientedAxis dfix) :
    (∑ j, lineWeights dfix S ν j * ‖gradientLp j (referenceCorrector dfix hs hν hr R p)‖^2) =
      2 * referenceIntegral (lineStreamDiagonal_pos hs hν i₀) hr R / S *
        ∑ i : OrientedAxis dfix, (p i.1)^2 := by
  let K := referenceCutoffs dfix hs hν hr R
  have hK (i : OrientedAxis dfix) (θ) : -θ ∈ (K i).set ↔ θ ∈ (K i).set := by
    change -θ ∈ (annulusCutoff (lineStreamDiagonal_pos hs hν i) hr R).set ↔
      θ ∈ (annulusCutoff (lineStreamDiagonal_pos hs hν i) hr R).set
    simp [annulusCutoff_set]
  rw [referenceCorrector,referencePotential_energy K hK,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change 2 * (referenceGradientData dfix S ν p i.1 ^ 2 *
    referenceIntegral (lineStreamDiagonal_pos hs hν i) hr R) = _
  rw [referenceGradientData_oriented,div_pow,Real.sq_sqrt hs.le,
    line_referenceIntegral_eq hdim hs hν hr hR hR' i i₀]
  ring

/-- In dyadic variables the coefficient of the oriented energy differs
from b by at most the inverse square of the smaller length. -/
theorem dyadic_stationary_gradient (hdim : dfix = 2 ∨ dfix = 3)
    (hν₃ : 3 ≤ ν) (hsν : ν ≤ S) (l n : ℕ) (p : Axis → ℝ) :
    let χ := referenceCorrector dfix hs hν (by positivity : 0 < (2:ℝ)⁻¹^(l+n)) (2⁻¹^l) p
    let E := ∑ j, lineWeights dfix S ν j * ‖gradientLp j χ‖^2
    let P := ∑ i : OrientedAxis dfix, (p i.1)^2
    0 ≤ E - meanStepB dfix S ν n * P ∧
      E - meanStepB dfix S ν n * P ≤ ((2:ℝ)^l)⁻¹^2 * P := by
  let i : OrientedAxis dfix := ⟨0,by change 0 < dfix; omega⟩
  have hr' := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num) (Nat.le_add_right l n)
  have h := stationary_gradient hs hν (by positivity : 0 < (2:ℝ)⁻¹^(l+n))
    hdim hr' (pow_le_one₀ (by positivity) (by norm_num)) p i
  obtain ⟨h₁,h₂⟩ := dyadic_referenceIntegral_error hdim hν₃ hsν l n i
  dsimp only
  rw [h,← sub_mul]
  exact ⟨mul_nonneg h₁ (by positivity),mul_le_mul_of_nonneg_right h₂ (by positivity)⟩

end OrientedLines
