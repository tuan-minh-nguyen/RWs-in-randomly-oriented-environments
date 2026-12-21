module

public import OrientedLines.Model.ReferenceBandIncrement

/-! # Expected squared increments of the stationary reference pair -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix

private theorem affine_increment_eq (u v : EnvL2 dfix) (f g : Environment dfix → ℝ)
    (hf : f =ᵐ[μ] u) (hg : g =ᵐ[μ] v) (r c : ℝ) :
    (∫ ω, (r*(c+f ω) - r*(c+g ω))^2 ∂μ) = r^2 * ‖u-v‖^2 := by
  rw [l2_norm_sq_eq_integral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf,hg,Lp.coeFn_sub u v] with ω h₁ h₂ h₃
  rw [h₁,h₂,h₃,Pi.sub_apply,Real.norm_eq_abs,sq_abs]
  ring

private theorem ae_gradient_transLp (f : EnvL2 dfix) (x : Lattice) (j : Axis) :
    (fun ω => grad (stationaryField f ω) x j) =ᵐ[μ] transLp x (gradientLp j f) := by
  filter_upwards [coeFn_transLp x (gradientLp j f),
    (measurePreserving_translate x).quasiMeasurePreserving.ae (coeFn_gradientLp j f)] with ω h₁ h₂
  rw [grad_stationaryField,stationaryField_apply,h₁]
  exact h₂.symm

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (p q : Axis → ℝ)
  (hd : d = 2 ∨ d = 3) (hS : ν ≤ S) (Q : Box 3) (hQ : ∀ j, Q.size j = 2^l)
  {x y : Lattice} (hx : x ∈ Q.vertices) (hy : y ∈ Q.vertices)

private theorem band_length {k N : ℕ} (hk : k ∈ Finset.Ioc l N) :
    2 ≤ (2:ℝ)^k := by
  have h := (Finset.mem_Ioc.mp hk).1
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ k by omega)

include hd hS hQ hx hy in
theorem stationary_gradient_increment_le (hq : ∑ j, q j^2 ≤ 1) (j : Axis) :
    let F := normalizedStationaryGradient d hs hν l n p q
    (∫ ω, (F ω x j - F ω y j)^2 ∂environmentLaw d) ≤ 24 * ν * meanStepT d S ν / S := by
  intro F
  let a := lineWeights d S ν j
  let f := dyadicReferenceCorrector d hs hν l n q
  let r := referenceGradientData d S ν p j
  have ha : 0 < a := lineWeights_pos d hs hν j
  have ht : 0 < meanStepT d S ν := by unfold meanStepT; split <;> positivity
  have hl := Nat.le_add_right l n
  have he : gradientLp j f =
      ∑ k ∈ Finset.Ioc l (l+n), gradientLp j (bandCorrector d hs hν q k) := by
    rw [← gradientLp_sum,← referenceCorrector_sum d hs hν q hl]
    rfl
  have h := transLp_dyadic_cell_increment Q l (l+n) hl hQ
    (fun k => gradientLp j (bandCorrector d hs hν q k))
    (by positivity : 0 ≤ (2*ν*meanStepT d S ν / S)/a)
    (fun k hk => (reference_band_entry_le d hs hν q k hd hS hq (band_length l hk) j).1)
    (fun k hk => bandCorrector_gradient_increment d hs hν q k
      (lt_of_lt_of_le (by norm_num) (band_length l hk)) j) hx hy
  dsimp only at h
  rw [← he] at h
  refine (affine_increment_eq _ _ _ _ (ae_gradient_transLp f x j)
    (ae_gradient_transLp f y j) (Real.sqrt a) r).trans_le ?_
  rw [Real.sq_sqrt ha.le]
  refine (mul_le_mul_of_nonneg_left h ha.le).trans_eq ?_
  field_simp
  ring

include hd hS hQ hx hy in
theorem stationary_flux_increment_le (hp : ∑ j, p j^2 ≤ 1) (j : Axis) :
    let G := fun ω => (dyadicReferencePair d l (l+n) hs hν p q ω).2
    (∫ ω, (G ω x j - G ω y j)^2 ∂environmentLaw d) ≤ 1200 * meanStepT d S ν * ν := by
  intro G
  let K := referenceCutoffs d hs hν (by positivity : 0 < ((2:ℝ)^(l+n))⁻¹) ((2^l)⁻¹)
  let P := referenceGradientData d S ν p
  let c := Real.sqrt (lineWeights d S ν j)*q j
  have ht : 0 < meanStepT d S ν := by unfold meanStepT; split <;> positivity
  have hl := Nat.le_add_right l n
  have h := transLp_dyadic_cell_increment Q l (l+n) hl hQ
    (fun k => bandFlux d hs hν p k j) (by positivity : 0 ≤ 100*meanStepT d S ν*ν)
    (fun k hk => (reference_band_entry_le d hs hν p k hd hS hp (band_length l hk) j).2)
    (fun k hk => bandFlux_increment d hs hν p k
      (lt_of_lt_of_le (by norm_num) (band_length l hk)) j) hx hy
  have he := affine_increment_eq _ _ _ _ (ae_referenceFluxLp K P x j)
    (ae_referenceFluxLp K P y j) 1 c
  simp only [one_mul,one_pow] at he
  refine he.trans_le ?_
  unfold K P
  rw [referenceFluxLp_sum d hs hν p hl]
  exact h.trans_eq (by ring)

end OrientedLines
