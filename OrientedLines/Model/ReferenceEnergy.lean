module

public import OrientedLines.Model.ReferenceExpansion
public import OrientedLines.Model.ShortEstimates

/-! # Expected energy of the stationary fields in Step 2 of Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (p q : Axis → ℝ)

noncomputable def referenceGradEnergy : ℝ :=
  ∑ j, lineWeights d S ν j * ‖gradientLp j (dyadicReferenceCorrector d hs hν l n p)‖^2

noncomputable def referenceStreamEnergy : ℝ :=
  ∑ j, (∫ ω, (referenceStreamGradient d hs hν l n q ω 0 j)^2 ∂environmentLaw d) / lineWeights d S ν j

/-- The two expected squares on the left of (referr), evaluated at the origin. -/
noncomputable def stationaryReferenceEnergy : ℝ :=
  let z := dyadicReferencePair d l (l+n) hs hν p q
  let a := lineWeights d S ν
  let κ := multiplierPlaquette (referenceStream d hs hν l n)
  (∑ j, a j * ∫ ω, ((z ω).1 0 j)^2 ∂environmentLaw d) +
    ∑ j, (∫ ω, ((z ω).2 0 j - streamFull (κ ω) (z ω).1 0 j)^2 ∂environmentLaw d) / a j

theorem referenceGradEnergy_error (hd : d = 2 ∨ d = 3) (hv : 3 ≤ ν) (hS : ν ≤ S)
    (hp : (∑ j, p j^2) ≤ 1) :
    let E := referenceGradEnergy d hs hν l n p
    let P := ∑ i : OrientedAxis d, p i.1^2
    0 ≤ E - meanStepB d S ν n * P ∧ E - meanStepB d S ν n * P ≤ ((2:ℝ)^l)⁻¹^2 := by
  have he : dyadicReferenceCorrector d hs hν l n p =
      referenceCorrector d hs hν (by positivity : 0 < (2:ℝ)⁻¹^(l+n)) (2⁻¹^l) p := by
    unfold dyadicReferenceCorrector
    congr 1 <;> rw [inv_pow]
  obtain ⟨h₁,h₂⟩ := dyadic_stationary_gradient hs hν hd hv hS l n p
  dsimp only [referenceGradEnergy]
  rw [he]
  exact ⟨h₁,h₂.trans (mul_le_of_le_one_right (sq_nonneg _) ((oriented_sum_sq_le d p).trans hp))⟩

theorem referenceStreamGradient_variance (hd : d = 2 ∨ d = 3) (x : Lattice) (j : Axis) :
    let W := fun ω => referenceStreamGradient d hs hν l n q ω x j
    MemLp W 2 (environmentLaw d) ∧
      (∫ ω, (W ω)^2 ∂environmentLaw d) / lineWeights d S ν j ≤
        9*(Real.pi^2 * meanStepB d S ν n)*referenceGradEnergy d hs hν l n q :=
  streamFull_gradient_le (lineWeights_pos d hs hν) (referenceStream d hs hν l n)
    (reference_stream_coefficient_le d hs hν l n hd) (dyadicReferenceCorrector d hs hν l n q)
    (isLineForm_referenceGrad d hs hν q _ _) x j

theorem referenceStreamEnergy_bounds (hd : d = 2 ∨ d = 3) :
    0 ≤ referenceStreamEnergy d hs hν l n q ∧
    referenceStreamEnergy d hs hν l n q ≤ 27*(Real.pi^2*meanStepB d S ν n) *
      referenceGradEnergy d hs hν l n q := by
  constructor
  · exact Finset.sum_nonneg fun j _ => div_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (lineWeights_pos d hs hν j).le
  · refine (Finset.sum_le_sum (s:=univ) (fun j _ =>
      (referenceStreamGradient_variance d hs hν l n q hd 0 j).2)).trans_eq ?_
    rw [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    ring

theorem referenceStreamGradient_mixed :
    (∑ j, referenceGradientData d S ν q j *
      ∫ ω, referenceStreamGradient d hs hν l n q ω 0 j ∂environmentLaw d) =
        referenceGradEnergy d hs hν l n q :=
  stationary_reference_mixed_energy
    (referenceCutoffs d hs hν (by positivity : 0 < ((2:ℝ)^(l+n))⁻¹) ((2^l)⁻¹))
    (referenceGradientData d S ν q)

private theorem gradient_energy_entry (j : Axis) :
    let z := dyadicReferencePair d l (l+n) hs hν p q
    let a := lineWeights d S ν
    a j * (∫ ω, ((z ω).1 0 j)^2 ∂environmentLaw d) =
      p j^2 + a j * ‖gradientLp j (dyadicReferenceCorrector d hs hν l n q)‖^2 := by
  intro z a
  let f := dyadicReferenceCorrector d hs hν l n q
  have hf : IsLineForm (fun ω => grad (stationaryField f ω) 0 j) :=
    isLineForm_referenceGrad d hs hν q _ _ 0 j
  rw [← stationary_gradient_sq f 0 j]
  exact reference_gradient_square (lineWeights_pos d hs hν j) (p j) hf

private theorem flux_energy_entry (hd : d = 2 ∨ d = 3) (j : Axis) :
    let z := dyadicReferencePair d l (l+n) hs hν p q
    let a := lineWeights d S ν
    let κ := multiplierPlaquette (referenceStream d hs hν l n)
    let W := fun ω => referenceStreamGradient d hs hν l n q ω 0 j
    (∫ ω, ((z ω).2 0 j - streamFull (κ ω) (z ω).1 0 j)^2 ∂environmentLaw d) / a j =
      q j^2 + a j * ‖gradientLp j (dyadicReferenceCorrector d hs hν l n p)‖^2 -
      2 * (referenceGradientData d S ν q j * ∫ ω, W ω ∂environmentLaw d) +
      (∫ ω, (W ω)^2 ∂environmentLaw d) / a j := by
  intro z a κ W
  let f := dyadicReferenceCorrector d hs hν l n p
  have hf : IsLineForm (fun ω => grad (stationaryField f ω) 0 j) :=
    isLineForm_referenceGrad d hs hν p _ _ 0 j
  have he : ∀ᵐ ω ∂environmentLaw d, W (reverse ω) = W ω :=
    ae_streamFull_even (referenceStream d hs hν l n)
      (fun ω => grad (stationaryField (dyadicReferenceCorrector d hs hν l n q) ω))
      (isLineForm_referenceGrad d hs hν q _ _) 0 j
  unfold z κ
  simp_rw [reference_residual_eq d hs hν l n p q]
  rw [← stationary_gradient_sq f 0 j]
  exact reference_flux_square (lineWeights_pos d hs hν j) (q j) hf
    (referenceStreamGradient_variance d hs hν l n q hd 0 j).1 he

theorem stationaryReferenceEnergy_eq (hd : d = 2 ∨ d = 3) :
    stationaryReferenceEnergy d hs hν l n p q =
      (∑ j, p j^2) + (∑ j, q j^2) + referenceGradEnergy d hs hν l n p -
      referenceGradEnergy d hs hν l n q + referenceStreamEnergy d hs hν l n q := by
  unfold stationaryReferenceEnergy
  simp only [gradient_energy_entry d hs hν l n p q,flux_energy_entry d hs hν l n p q hd,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    referenceStreamGradient_mixed d hs hν l n q]
  unfold referenceGradEnergy referenceStreamEnergy
  ring

end OrientedLines
