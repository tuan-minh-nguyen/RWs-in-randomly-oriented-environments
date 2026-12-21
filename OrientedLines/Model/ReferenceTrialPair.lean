module

public import OrientedLines.Model.ReferenceBoundarySum

/-! # The admissible reference pair and the estimate (reference.boundary) -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix

theorem ae_stationaryField_sum (s : Finset ℕ) (f : ℕ → EnvL2 dfix) :
    ∀ᵐ ω ∂μ, stationaryField ((∑ k ∈ s, f k) : EnvL2 dfix) ω = ∑ k ∈ s, stationaryField (f k) ω := by
  filter_upwards [ae_all_iff.2 fun x => (measurePreserving_translate (dfix:=dfix) x).quasiMeasurePreserving.ae
    (ae_coeFn_sum s f)] with ω hω
  funext x
  simp only [Finset.sum_apply,stationaryField_apply]
  exact hω x

variable (d : ℕ) (U : Box 3) (l N : ℕ) (hs : 0 < S) (hν : 0 < ν) (p q : Axis → ℝ)

/-- Here R = 2^l and L = 2^N. -/
noncomputable def dyadicReferencePair (ω : Environment d) : EdgePair 3 :=
  referencePair d hs hν (by positivity : 0 < ((2:ℝ)^N)⁻¹) ((2^l)⁻¹) p q ω

noncomputable def referenceTrialPair (ω : Environment d) : EdgePair 3 :=
  referenceBoundaryPair U (Finset.Ioc l N) (referenceGradientData d S ν p)
    (fun j => Real.sqrt (lineWeights d S ν j)*q j) (bandCorrector d hs hν q) (bandFluxField hs hν p) ω

theorem referenceTrialPair_admissible (hU : 0 < U.volume) (ω : Environment d) :
    U.IsAdmissible (referenceGradientData d S ν p) (fun j => Real.sqrt (lineWeights d S ν j)*q j)
      (referenceTrialPair d U l N hs hν p q ω) :=
  referenceBoundaryPair_admissible U hU _ _ _ _ _ _

theorem ae_reference_gradient_field_sum (hl : l ≤ N) :
    ∀ᵐ ω ∂environmentLaw d,
      Box.mulHom (fun _ j => Real.sqrt (lineWeights d S ν j))
        ((referenceTrialPair d U l N hs hν p q ω).1 - (dyadicReferencePair d l N hs hν p q ω).1) =
        ∑ k ∈ Finset.Ioc l N, referenceGradientError U (2^k) (lineWeights d S ν)
          (bandCorrector d hs hν q k) ω := by
  filter_upwards [ae_stationaryField_sum (Finset.Ioc l N) (bandCorrector d hs hν q)] with ω hω
  funext x j
  simp only [referenceTrialPair,referenceBoundaryPair,dyadicReferencePair,referencePair,
    referenceCorrector_sum d hs hν q hl,hω,Box.mulHom_apply,Pi.sub_apply,Pi.add_apply,
    constField,Finset.sum_apply,referenceGradientError,grad,← Finset.mul_sum,
    Finset.sum_sub_distrib]
  ring

theorem ae_reference_gradient_error_sum (hl : l ≤ N) :
    ∀ᵐ ω ∂environmentLaw d,
      U.weightedEdgeRestrict (Box.mulHom (fun _ j => Real.sqrt (lineWeights d S ν j))
        ((referenceTrialPair d U l N hs hν p q ω).1 - (dyadicReferencePair d l N hs hν p q ω).1)) =
        ∑ k ∈ Finset.Ioc l N, bandGradientError U hs hν q k ω := by
  filter_upwards [ae_reference_gradient_field_sum d U l N hs hν p q hl] with ω hω
  rw [hω,map_sum]
  rfl

theorem ae_reference_flux_sum (hl : l ≤ N) :
    ∀ᵐ ω ∂environmentLaw d,
      (dyadicReferencePair d l N hs hν p q ω).2 =
        constField (fun j => Real.sqrt (lineWeights d S ν j)*q j) +
        ∑ k ∈ Finset.Ioc l N, bandFluxField hs hν p k ω := by
  let K := referenceCutoffs d hs hν (by positivity : 0 < ((2:ℝ)^N)⁻¹) ((2^l)⁻¹)
  let P := referenceGradientData d S ν p
  have h (x : Lattice) (j : Axis) :
      ∀ᵐ ω ∂environmentLaw d, referenceFlux K P ω x j =
        ∑ k ∈ Finset.Ioc l N, bandFluxField hs hν p k ω x j := by
    filter_upwards [ae_referenceFluxLp K P x j,coeFn_transLp x (referenceFluxLp K P j),
      (measurePreserving_translate (dfix:=d) x).quasiMeasurePreserving.ae
        (ae_coeFn_sum (Finset.Ioc l N) (fun k => bandFlux d hs hν p k j))] with ω h₁ h₂ h₃
    rw [h₁,h₂,show referenceFluxLp K P j = _ from referenceFluxLp_sum d hs hν p hl j]
    exact h₃
  filter_upwards [ae_all_iff.2 fun x => ae_all_iff.2 (h x)] with ω hω
  funext x j
  simp only [dyadicReferencePair,referencePair,Pi.add_apply,constField,Finset.sum_apply]
  exact congrArg (_ + ·) (hω x j)

theorem ae_reference_flux_error_sum (hl : l ≤ N) (hU : 0 < U.volume) :
    ∀ᵐ ω ∂environmentLaw d,
      U.weightedEdgeRestrict
        ((referenceTrialPair d U l N hs hν p q ω).2 - (dyadicReferencePair d l N hs hν p q ω).2) =
        ∑ k ∈ Finset.Ioc l N, bandFluxError U hs hν p k ω := by
  filter_upwards [ae_reference_flux_sum d l N hs hν p q hl] with ω hω
  rw [hω]
  simp only [referenceTrialPair,referenceBoundaryPair,add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib,map_sum,referenceCutFlux_error U hU]
  rfl


/-- Equation (reference.boundary) for the actual stationary pair and the
admissible trial pair on D_L, uniformly over all dyadic gaps. -/
theorem reference_boundary (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Box 3) (l N : ℕ), l ≤ N → (∀ i, U.size i = 2^N) →
      ∀ {S ν : ℝ} (hs : 0 < S) (hν : 0 < ν), ν ≤ S → (d = 2 ∨ d = 3) →
      ∀ p q : Axis → ℝ, (∑ j, p j^2) ≤ 1 → (∑ j, q j^2) ≤ 1 →
      let z := referenceTrialPair d U l N hs hν p q
      let z₀ := dyadicReferencePair d l N hs hν p q
      let a := fun (_ : Lattice) j => Real.sqrt (lineWeights d S ν j)
      (∫ ω, ‖U.weightedEdgeRestrict (Box.mulHom a ((z ω).1 - (z₀ ω).1))‖^2 ∂environmentLaw d) +
      (∫ ω, ‖U.weightedEdgeRestrict ((z ω).2 - (z₀ ω).2)‖^2 ∂environmentLaw d) / ν ≤
        C * meanStepT d S ν := by
  obtain ⟨C,hC,h⟩ := exists_reference_boundary_sum_constant d
  refine ⟨C,hC,?_⟩
  intro Q L M hl hn s v h₁ h₂ hsν hd P W hp hq z z₀ a
  have hU : 0 < Q.volume := Q.volume_pos_iff.mpr fun j => by rw [hn]; positivity
  refine le_trans (le_of_eq ?_) (h Q L M hn h₁ h₂ hsν hd P W hp hq)
  apply congrArg₂ (· + ·)
  · apply integral_congr_ae
    exact (ae_reference_gradient_error_sum d Q L M h₁ h₂ P W hl).mono
      fun _ hω => congrArg (fun b : Q.EdgeSpace => ‖b‖^2) hω
  · apply congrArg (· / v)
    apply integral_congr_ae
    exact (ae_reference_flux_error_sum d Q L M h₁ h₂ P W hl hU).mono
      fun _ hω => congrArg (fun b : Q.EdgeSpace => ‖b‖^2) hω

end OrientedLines
