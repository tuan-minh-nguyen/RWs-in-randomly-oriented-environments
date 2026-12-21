module

public import OrientedLines.Model.ReferenceCorrector
public import OrientedLines.Model.StreamBandDivergence

/-! # The divergence-free reference flux of Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix

/-- The stationary Poisson equation in the full lattice, simultaneously at all sites. -/
theorem ae_weightedLaplacianLp (a : Axis → ℝ) (f : EnvL2 dfix) :
    ∀ᵐ ω ∂μ, ∀ x : Lattice,
      adjDivFull (fun y j => a j * grad (stationaryField f ω) y j) x =
        2 * weightedLaplacianLp a f (translate x ω) := by
  let v := fun j => a j • gradientLp j f
  have hv (j : Axis) : v j =ᵐ[μ] fun ω => a j * gradient j f ω := by
    filter_upwards [Lp.coeFn_smul (a j) (gradientLp j f),coeFn_gradientLp j f] with ω h g
    unfold v
    rw [h,Pi.smul_apply,smul_eq_mul,g]
  have hw : ∀ᵐ ω ∂μ, (∑ j,adjGradient j (v j) ω) = 2 * weightedLaplacianLp a f ω := by
    filter_upwards [Lp.coeFn_smul (1/2:ℝ) (∑ j,adjGradientLp j (v j)),
      ae_coeFn_sum univ (fun j => adjGradientLp j (v j)),
      ae_all_iff.2 fun j => coeFn_adjGradientLp j (v j)] with ω h₁ h₂ h₃
    change _ = 2 * ((1/2:ℝ) • (∑ j,adjGradientLp j (v j))) ω
    rw [h₁,Pi.smul_apply,smul_eq_mul,h₂,Finset.sum_congr rfl (fun j _ => h₃ j)]
    ring
  filter_upwards [ae_all_iff.2 fun x => (measurePreserving_translate (dfix:=dfix) x).quasiMeasurePreserving.ae hw,
    ae_all_iff.2 fun x => (measurePreserving_translate (dfix:=dfix) x).quasiMeasurePreserving.ae
      (ae_all_iff.2 hv)] with ω h₁ h₂ x
  rw [← h₁ x,adjDivFull]
  apply Finset.sum_congr rfl
  intro j _
  rw [adjGradient,translate_neg_unitVec,h₂ (x-unit j) j,h₂ x j,
    grad_stationaryField,grad_stationaryField]
  rfl

variable {a : Axis → ℝ}
  (Ks : ∀ i : OrientedAxis dfix, Cutoff (fun j : {j : Axis // j ≠ i.1} => a j.1) (2*Real.pi))
  (p : Axis → ℝ)

private theorem ae_reference_drift (i : OrientedAxis dfix) :
    referenceAxisDrift i (Ks i) =ᵐ[μ] fun ω =>
      2 * cutoffFineDrift (fun _ j => a j.1) Ks i.1 ω := by
  have h := sum_fieldGradStar_cutLp_sub (i:=i) _ (Ks i)
  rw [sum_fieldGradStar_cutLp] at h
  rw [referenceAxisDrift,neg_injective h]
  filter_upwards [coeFn_realPartLp (lineDrift i - lowFreqDrift i (Ks i))] with ω hω
  rw [hω,cutoffFineDrift,dif_pos i.2]
  ring

theorem ae_referencePotential_poisson :
    ∀ᵐ ω ∂μ, weightedLaplacianLp a (referencePotential Ks p) ω =
      2 * ∑ j, cutoffFineDrift (fun _ j => a j.1) Ks j ω * p j := by
  rw [referencePotential_poisson]
  filter_upwards [ae_coeFn_sum univ (fun i : OrientedAxis dfix => p i.1 • referenceAxisDrift i (Ks i)),
    ae_all_iff.2 (fun i : OrientedAxis dfix => Lp.coeFn_smul (p i.1) (referenceAxisDrift i (Ks i))),
    ae_all_iff.2 (ae_reference_drift Ks)] with ω h₁ h₂ h₃
  let F := fun j => cutoffFineDrift (fun _ j => a j.1) Ks j ω * p j
  have he : ∑ j, F j = ∑ i : OrientedAxis dfix, F i.1 := by
    rw [← Finset.sum_subtype (univ.filter fun j : Axis => (j:ℕ)<dfix) (by simp) F,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (j:ℕ)<dfix <;> simp [F,cutoffFineDrift,hj]
  rw [h₁,he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h₂ i,Pi.smul_apply,smul_eq_mul,h₃ i]
  unfold F
  ring

/-- The fluctuating part of the flux in (refpair), also on a single band. -/
noncomputable def referenceFlux (ω : Environment dfix) (x : Lattice) (j : Axis) : ℝ :=
  streamFull (multiplierPlaquette (fun i k => cutLp (Ks i) k) ω) (constField p) x j +
    a j * grad (stationaryField (referencePotential Ks p) ω) x j

theorem ae_adjDivFull_referenceFlux :
    ∀ᵐ ω ∂μ, ∀ x : Lattice, adjDivFull (referenceFlux Ks p ω) x = 0 := by
  filter_upwards [ae_div_multiplierPlaquette_cutoff_constField (fun _ j => a j.1) Ks p,
    ae_weightedLaplacianLp a (referencePotential Ks p),
    ae_all_iff.2 fun x => (measurePreserving_translate (dfix:=dfix) x).quasiMeasurePreserving.ae
      (ae_referencePotential_poisson Ks p)] with ω h₁ h₂ h₃ x
  unfold referenceFlux
  rw [adjDivFull_add,h₁ x,h₂ x,h₃ x]
  ring

end OrientedLines
