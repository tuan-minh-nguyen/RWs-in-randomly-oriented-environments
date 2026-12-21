module

public import OrientedLines.Model.ReferenceFlux

/-! # Stationary flux and the mixed term in the energy of the reference pair -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix
variable {a : Axis → ℝ}
  (Ks : ∀ i : OrientedAxis dfix, Cutoff (fun j : {j : Axis // j ≠ i.1} => a j.1) (2*Real.pi))
  (p : Axis → ℝ)

noncomputable def referenceFluxLp (j : Axis) : EnvL2 dfix :=
  fullStreamLp (fun i k => cutLp (Ks i) k) p j + a j • gradientLp j (referencePotential Ks p)

theorem ae_referenceFluxLp (x : Lattice) (j : Axis) :
    (fun ω => referenceFlux Ks p ω x j) =ᵐ[μ] transLp x (referenceFluxLp Ks p j) := by
  let m := fun i k => cutLp (Ks i) k
  let f := referencePotential Ks p
  have h : (referenceFluxLp Ks p j) =ᵐ[μ] fun ω =>
      fullStreamLp m p j ω + a j * gradient j f ω := by
    filter_upwards [Lp.coeFn_add (fullStreamLp m p j) (a j • gradientLp j f),
      Lp.coeFn_smul (a j) (gradientLp j f),coeFn_gradientLp j f] with ω h₁ h₂ h₃
    change (fullStreamLp m p j + a j • gradientLp j f) ω = _
    rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,smul_eq_mul,h₃]
  filter_upwards [(measurePreserving_translate (dfix:=dfix) x).quasiMeasurePreserving.ae h,
    ae_streamFull_multiplierPlaquette m p x j,coeFn_transLp x (referenceFluxLp Ks p j)]
    with ω h₁ h₂ h₃
  rw [referenceFlux,h₃,h₁,h₂,grad_stationaryField]
  rfl

theorem sum_adjGradientLp_referenceFlux :
    ∑ j, adjGradientLp j (referenceFluxLp Ks p j) = 0 := by
  let v := referenceFluxLp Ks p
  have he (j : Axis) : adjGradientLp j (v j) =ᵐ[μ] fun ω =>
      referenceFlux Ks p ω (0-unit j) j - referenceFlux Ks p ω 0 j := by
    have h₀ := ae_referenceFluxLp Ks p 0 j
    rw [transLp_zero] at h₀
    filter_upwards [Lp.coeFn_sub (transLp (-unitVec j) (v j)) (v j),h₀,
      ae_referenceFluxLp Ks p (-unitVec j) j] with ω h h₁ h₂
    rw [adjGradientLp,h,Pi.sub_apply,zero_sub,h₁]
    exact congrArg (fun t => t - v j ω) h₂.symm
  apply Lp.ext
  filter_upwards [ae_coeFn_sum univ (fun j => adjGradientLp j (v j)),
    ae_all_iff.2 he,ae_adjDivFull_referenceFlux Ks p,Lp.coeFn_zero ℝ 2 μ] with ω h h₁ h₂ h₃
  rw [h,h₃,Finset.sum_congr rfl (fun j _ => h₁ j)]
  exact h₂ 0

/-- Summation by parts for every square-integrable test potential. -/
theorem referenceFlux_orthogonal (f : EnvL2 dfix) :
    ∑ j, inner ℝ (gradientLp j f) (referenceFluxLp Ks p j) = 0 := by
  have he (j : Axis) (g : EnvL2 dfix) :
      inner ℝ (gradientLp j f) g = inner ℝ f (adjGradientLp j g) := by
    rw [adjGradientLp,gradientLp,inner_sub_left,inner_sub_right,inner_transLp]
  simp only [he,← inner_sum,sum_adjGradientLp_referenceFlux,inner_zero_right]

/-- The mixed term for the stream on a constant field, before interchanging
the two arguments of the stream in Step 2 of Lemma 4.6. -/
theorem reference_mixed_energy :
    -(∑ j, inner ℝ (gradientLp j (referencePotential Ks p))
       (fullStreamLp (fun i k => cutLp (Ks i) k) p j)) =
      ∑ j, a j * ‖gradientLp j (referencePotential Ks p)‖^2 := by
  have h := referenceFlux_orthogonal Ks p (referencePotential Ks p)
  simp only [referenceFluxLp,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,Finset.sum_add_distrib] at h
  linarith only [h]

end OrientedLines
