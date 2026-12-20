module

public import OrientedLines.Analysis.GaussianPolynomial
public import OrientedLines.Analysis.SignReplacement

/-! # Joint moment interpolation for a finite family of independent signs -/

@[expose] public section


namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial
open scoped BigOperators
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

/-- A realization of the finite family of fine signs. -/
def signArray (e : B → Bool) : B → ℝ := fun b => signValue (e b)

/-- The coarse linear forms in Proposition 3.1. -/
noncomputable def coarseForms (A : K → B → ℝ) (ξ : B → ℝ) : K → ℝ :=
  fun j => ∑ b, A j b*ξ b

/-- Given the fine variables, the expectation of the interpolated polynomial over
the independent Gaussian variables, whose covariance is the row Gram matrix of A. -/
noncomputable def interpolatedMoment (A : K → B → ℝ) (ξ : B → ℝ)
    (p : MvPolynomial K ℝ) (t : ℝ) : ℝ :=
  ∫ x, eval (fun j => Real.sqrt t*coarseForms A ξ j + Real.sqrt (1-t)*∑ b, A j b*x b) p
    ∂standardGaussianLaw B

omit [DecidableEq B] [Fintype K] [DecidableEq K] in
private theorem integrable_interpolatedMoment (A : K → B → ℝ) (ξ : B → ℝ)
    (p : MvPolynomial K ℝ) (t : ℝ) :
    Integrable (fun x => eval (fun j => Real.sqrt t*coarseForms A ξ j+
      Real.sqrt (1-t)*∑ b, A j b*x b) p) (standardGaussianLaw B) := by
  let D : K → B → ℝ := fun j b => Real.sqrt (1-t)*A j b
  have he (x : B → ℝ) (j : K) :
      Real.sqrt (1-t)*∑ b, A j b*x b = ∑ b, D j b*x b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by dsimp [D]; ring
  simp_rw [he]
  exact integrable_gaussian_affine_poly D _ p

omit [DecidableEq B] [Fintype K] [DecidableEq K] in
theorem interpolatedMoment_add (A : K → B → ℝ) (ξ : B → ℝ)
    (p q : MvPolynomial K ℝ) (t : ℝ) :
    interpolatedMoment A ξ (p+q) t = interpolatedMoment A ξ p t+interpolatedMoment A ξ q t := by
  simp only [interpolatedMoment,map_add]
  exact integral_add (integrable_interpolatedMoment A ξ p t) (integrable_interpolatedMoment A ξ q t)

omit [DecidableEq B] [Fintype K] [DecidableEq K] in
theorem interpolatedMoment_C_mul (A : K → B → ℝ) (ξ : B → ℝ)
    (c : ℝ) (p : MvPolynomial K ℝ) (t : ℝ) :
    interpolatedMoment A ξ (C c*p) t = c*interpolatedMoment A ξ p t := by
  simp only [interpolatedMoment,map_mul,eval_C,integral_const_mul]

omit [DecidableEq B] [Fintype K] [DecidableEq K] in
theorem interpolatedMoment_sum (A : K → B → ℝ) (ξ : B → ℝ)
    {J : Type*} (S : Finset J) (p : J → MvPolynomial K ℝ) (t : ℝ) :
    interpolatedMoment A ξ (∑ j ∈ S, p j) t = ∑ j ∈ S, interpolatedMoment A ξ (p j) t := by
  simp only [interpolatedMoment,map_sum]
  rw [integral_finsetSum _ (fun j _ => integrable_interpolatedMoment A ξ (p j) t)]

omit [DecidableEq B] [Fintype K] [DecidableEq K] in
theorem continuous_interpolatedMoment (A : K → B → ℝ) (ξ : B → ℝ) (p : MvPolynomial K ℝ) :
    Continuous (interpolatedMoment A ξ p) :=
  continuous_gaussianInterpolation A (coarseForms A ξ) p Real.sqrt (fun t => Real.sqrt (1-t))
    Real.continuous_sqrt (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))

theorem hasDerivAt_interpolatedMoment (A : K → B → ℝ) (ξ : B → ℝ)
    (p : MvPolynomial K ℝ) (t : ℝ) (ht : 0<t) (ht' : t<1) :
    HasDerivAt (interpolatedMoment A ξ p)
      ((1/(2*Real.sqrt t))*(∑ j, coarseForms A ξ j*interpolatedMoment A ξ (pderiv j p) t) -
        (1/2)*(∑ j, ∑ k, (∑ b, A j b*A k b) *
          interpolatedMoment A ξ (pderiv k (pderiv j p)) t)) t :=
  hasDerivAt_gaussianSqrtInterpolation A (coarseForms A ξ) p t ht ht'

omit [Fintype K] [DecidableEq K] in
private theorem hasDerivAt_coarseForms_update (A : K → B → ℝ) (ξ : B → ℝ) (j : K) (b : B) (s : ℝ) :
    HasDerivAt (fun u => coarseForms A (Function.update ξ b u) j) (A j b) s := by
  let v := ∑ k ∈ Finset.univ.erase b, A j k*ξ k
  have he (u : ℝ) : coarseForms A (Function.update ξ b u) j = v+A j b*u := by
    unfold coarseForms
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b),Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp_rw [he]
  exact ((hasDerivAt_id s).const_mul (A j b)).const_add v |>.congr_deriv (by simp)

/-- Differentiation in the direction of one original fine variable. -/
noncomputable def coarseDerivative (A : K → B → ℝ) (b : B) (p : MvPolynomial K ℝ) :
    MvPolynomial K ℝ := ∑ j, C (A j b)*pderiv j p

theorem hasDerivAt_interpolatedMoment_update (A : K → B → ℝ) (ξ : B → ℝ) (b : B)
    (p : MvPolynomial K ℝ) (t s : ℝ) :
    HasDerivAt (fun u => interpolatedMoment A (Function.update ξ b u) p t)
      (Real.sqrt t*interpolatedMoment A (Function.update ξ b s) (coarseDerivative A b p) t) s := by
  let D : K → B → ℝ := fun j k => Real.sqrt (1-t)*A j k
  let v : K → ℝ → ℝ := fun j u => Real.sqrt t*coarseForms A (Function.update ξ b u) j
  have hv (j : K) : HasDerivAt (v j) (Real.sqrt t*A j b) s :=
    (hasDerivAt_coarseForms_update A ξ j b s).const_mul _
  have h := hasDerivAt_integral_gaussian_affine D p v _ s hv
  have he (u : ℝ) (x : B → ℝ) (j : K) :
      v j u + ∑ k, D j k*x k =
        Real.sqrt t*coarseForms A (Function.update ξ b u) j+Real.sqrt (1-t)*∑ k, A j k*x k := by
    dsimp [v,D]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [he] at h
  change HasDerivAt (fun u => interpolatedMoment A (Function.update ξ b u) p t) _ s at h
  refine h.congr_deriv ?_
  simp only [coarseDerivative,interpolatedMoment_sum,interpolatedMoment_C_mul,Finset.mul_sum,mul_assoc]
  simp only [interpolatedMoment,Finset.mul_sum]

/-- Average over the fine variables of the product and the Gaussian-interpolated polynomial. -/
noncomputable def jointInterpolatedMoment (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (p : MvPolynomial K ℝ) (t : ℝ) : ℝ :=
  signAverage (fun e => F (signArray e)*interpolatedMoment A (signArray e) p t)

omit [Fintype K] [DecidableEq K] in
theorem continuous_jointInterpolatedMoment (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (p : MvPolynomial K ℝ) : Continuous (jointInterpolatedMoment A F p) := by
  unfold jointInterpolatedMoment signAverage
  exact continuous_const.mul (continuous_finsetSum _ fun e _ =>
    continuous_const.mul (continuous_interpolatedMoment A (signArray e) p))

theorem hasDerivAt_jointInterpolatedMoment (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (p : MvPolynomial K ℝ) (t : ℝ) (ht : 0<t) (ht' : t<1) :
    HasDerivAt (jointInterpolatedMoment A F p)
    (signAverage (fun e => F (signArray e) *
      ((1/(2*Real.sqrt t))*(∑ j, coarseForms A (signArray e) j*interpolatedMoment A (signArray e) (pderiv j p) t) -
        (1/2)*(∑ j, ∑ k, (∑ b, A j b*A k b) *
          interpolatedMoment A (signArray e) (pderiv k (pderiv j p)) t)))) t := by
  unfold jointInterpolatedMoment signAverage
  exact (HasDerivAt.fun_sum (fun e _ =>
    (hasDerivAt_interpolatedMoment A (signArray e) p t ht ht').const_mul (F (signArray e)))).const_mul _

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

/-- The first derivative of the conditional interpolated moment in a fine variable. -/
noncomputable def jointCoordDeriv1 (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ : B → (B → ℝ) → ℝ) (b : B) (ξ : B → ℝ) (p : MvPolynomial K ℝ) (t : ℝ) : ℝ :=
  F₁ b ξ*interpolatedMoment A ξ p t +
    F ξ*Real.sqrt t*interpolatedMoment A ξ (coarseDerivative A b p) t

noncomputable def jointCoordDeriv2 (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ : B → (B → ℝ) → ℝ) (b : B) (ξ : B → ℝ) (p : MvPolynomial K ℝ) (t : ℝ) : ℝ :=
  let D := coarseDerivative A b
  F₂ b ξ*interpolatedMoment A ξ p t +
    2*F₁ b ξ*Real.sqrt t*interpolatedMoment A ξ (D p) t +
    F ξ*(Real.sqrt t)^2*interpolatedMoment A ξ (D (D p)) t

noncomputable def jointCoordDeriv3 (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ F₃ : B → (B → ℝ) → ℝ) (b : B) (ξ : B → ℝ) (p : MvPolynomial K ℝ) (t : ℝ) : ℝ :=
  let D := coarseDerivative A b
  F₃ b ξ*interpolatedMoment A ξ p t +
    3*F₂ b ξ*Real.sqrt t*interpolatedMoment A ξ (D p) t +
    3*F₁ b ξ*(Real.sqrt t)^2*interpolatedMoment A ξ (D (D p)) t +
    F ξ*(Real.sqrt t)^3*interpolatedMoment A ξ (D (D (D p))) t

theorem hasDerivAt_jointCoord (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ : B → (B → ℝ) → ℝ) (ξ : B → ℝ) (b : B) (p : MvPolynomial K ℝ) (t s : ℝ)
    (hF : HasDerivAt (fun u => F (Function.update ξ b u)) (F₁ b (Function.update ξ b s)) s) :
    HasDerivAt (fun u => F (Function.update ξ b u)*interpolatedMoment A (Function.update ξ b u) p t)
      (jointCoordDeriv1 A F F₁ b (Function.update ξ b s) p t) s := by
  refine (hF.mul (hasDerivAt_interpolatedMoment_update A ξ b p t s)).congr_deriv ?_
  unfold jointCoordDeriv1
  ring

theorem hasDerivAt_jointCoordDeriv1 (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ : B → (B → ℝ) → ℝ) (ξ : B → ℝ) (b : B) (p : MvPolynomial K ℝ) (t s : ℝ)
    (hF : HasDerivAt (fun u => F (Function.update ξ b u)) (F₁ b (Function.update ξ b s)) s)
    (hF₁ : HasDerivAt (fun u => F₁ b (Function.update ξ b u)) (F₂ b (Function.update ξ b s)) s) :
    HasDerivAt (fun u => jointCoordDeriv1 A F F₁ b (Function.update ξ b u) p t)
      (jointCoordDeriv2 A F F₁ F₂ b (Function.update ξ b s) p t) s := by
  have hG := hasDerivAt_interpolatedMoment_update A ξ b p t s
  have hG₁ := hasDerivAt_interpolatedMoment_update A ξ b (coarseDerivative A b p) t s
  unfold jointCoordDeriv1 jointCoordDeriv2
  refine ((hF₁.mul hG).add ((hF.mul_const (Real.sqrt t)).mul hG₁)).congr_deriv ?_
  ring

theorem hasDerivAt_jointCoordDeriv2 (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ F₃ : B → (B → ℝ) → ℝ) (ξ : B → ℝ) (b : B) (p : MvPolynomial K ℝ) (t s : ℝ)
    (hF : HasDerivAt (fun u => F (Function.update ξ b u)) (F₁ b (Function.update ξ b s)) s)
    (hF₁ : HasDerivAt (fun u => F₁ b (Function.update ξ b u)) (F₂ b (Function.update ξ b s)) s)
    (hF₂ : HasDerivAt (fun u => F₂ b (Function.update ξ b u)) (F₃ b (Function.update ξ b s)) s) :
    HasDerivAt (fun u => jointCoordDeriv2 A F F₁ F₂ b (Function.update ξ b u) p t)
      (jointCoordDeriv3 A F F₁ F₂ F₃ b (Function.update ξ b s) p t) s := by
  have hG := hasDerivAt_interpolatedMoment_update A ξ b p t s
  have hG₁ := hasDerivAt_interpolatedMoment_update A ξ b (coarseDerivative A b p) t s
  have hG₂ := hasDerivAt_interpolatedMoment_update A ξ b (coarseDerivative A b (coarseDerivative A b p)) t s
  dsimp only [jointCoordDeriv2,jointCoordDeriv3]
  refine (((hF₂.mul hG).add (((hF₁.const_mul 2).mul_const (Real.sqrt t)).mul hG₁)).add
    ((hF.mul_const ((Real.sqrt t)^2)).mul hG₂)).congr_deriv ?_
  ring

omit [Fintype B] in
private theorem signArray_update (e : B → Bool) (b : B) (c : Bool) :
    signArray (Function.update e b c) = Function.update (signArray e) b (signValue c) := by
  funext k
  by_cases h : k=b
  · subst k; simp [signArray]
  · simp [signArray,Function.update_of_ne h]

/-- Conditional replacement for the actual polynomial interpolation, with the
third derivative displayed by the product rule. -/
theorem abs_jointCoord_ibp (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ F₃ : B → (B → ℝ) → ℝ) (b : B) (p : MvPolynomial K ℝ) (t : ℝ)
    (M : (B → Bool) → ℝ)
    (hF : ∀ ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F (Function.update ξ b u)) (F₁ b (Function.update ξ b s)) s)
    (hF₁ : ∀ ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₁ b (Function.update ξ b u)) (F₂ b (Function.update ξ b s)) s)
    (hF₂ : ∀ ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₂ b (Function.update ξ b u)) (F₃ b (Function.update ξ b s)) s)
    (hM : ∀ e s, s ∈ Set.Icc (-1:ℝ) 1 →
      |jointCoordDeriv3 A F F₁ F₂ F₃ b (Function.update (signArray e) b s) p t| ≤ M e) :
    |signAverage (fun e => signValue (e b)*(F (signArray e)*interpolatedMoment A (signArray e) p t)) -
      signAverage (fun e => jointCoordDeriv1 A F F₁ b (signArray e) p t)| ≤ (2/3)*signAverage M := by
  let a : (B → Bool) → ℝ → ℝ := fun e s => F (Function.update (signArray e) b s)*
    interpolatedMoment A (Function.update (signArray e) b s) p t
  let a₁ : (B → Bool) → ℝ → ℝ := fun e s => jointCoordDeriv1 A F F₁ b (Function.update (signArray e) b s) p t
  let a₂ : (B → Bool) → ℝ → ℝ := fun e s => jointCoordDeriv2 A F F₁ F₂ b (Function.update (signArray e) b s) p t
  let a₃ : (B → Bool) → ℝ → ℝ := fun e s => jointCoordDeriv3 A F F₁ F₂ F₃ b (Function.update (signArray e) b s) p t
  refine abs_signAverage_ibp b _ _ a a₁ a₂ a₃ M ?_ ?_ ?_ ?_ ?_ hM
  · intro e
    simp [a,signArray_update,signValue]
  · intro e
    simp [a₁,signArray_update,signValue]
  · intro e s hs
    exact hasDerivAt_jointCoord A F F₁ _ b p t s (hF _ _ hs)
  · intro e s hs
    exact hasDerivAt_jointCoordDeriv1 A F F₁ F₂ _ b p t s (hF _ _ hs) (hF₁ _ _ hs)
  · intro e s hs
    exact hasDerivAt_jointCoordDeriv2 A F F₁ F₂ F₃ _ b p t s (hF _ _ hs) (hF₁ _ _ hs) (hF₂ _ _ hs)

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

omit [DecidableEq B] [DecidableEq K] in
/-- The sum of the first derivatives in the fine variables, retaining the residual
from truncation of the coefficient array. -/
theorem sum_jointCoordDeriv1_residual (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ : B → (B → ℝ) → ℝ) (ξ : B → ℝ) (j : K) (p : MvPolynomial K ℝ) (t : ℝ) :
    (∑ b, A j b*jointCoordDeriv1 A F F₁ b ξ p t) =
      (∑ b, A j b*F₁ b ξ)*interpolatedMoment A ξ p t+
      F ξ*Real.sqrt t*(∑ k, (∑ b, A j b*A k b)*interpolatedMoment A ξ (pderiv k p) t) := by
  simp only [jointCoordDeriv1,mul_add,Finset.sum_add_distrib,coarseDerivative,
    interpolatedMoment_sum,interpolatedMoment_C_mul]
  have hfirst : (∑ b, A j b*(F₁ b ξ*interpolatedMoment A ξ p t)) =
      (∑ b, A j b*F₁ b ξ)*interpolatedMoment A ξ p t := by
    simp_rw [← mul_assoc (A j _)]
    rw [← Finset.sum_mul]
  rw [hfirst]
  congr 1
  calc
    _ = ∑ b, ∑ k, F ξ*Real.sqrt t*(A j b*A k b*interpolatedMoment A ξ (pderiv k p) t) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ k, ∑ b, F ξ*Real.sqrt t*(A j b*A k b*interpolatedMoment A ξ (pderiv k p) t) :=
      Finset.sum_comm
    _ = _ := by simp_rw [← Finset.mul_sum,← Finset.sum_mul]

theorem sum_jointCoordDeriv1 (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ : B → (B → ℝ) → ℝ) (ξ : B → ℝ) (j : K) (p : MvPolynomial K ℝ) (t : ℝ)
    (hc : ∑ b, A j b*F₁ b ξ = 0) :
    (∑ b, A j b*jointCoordDeriv1 A F F₁ b ξ p t) =
      F ξ*Real.sqrt t*(∑ k, (∑ b, A j b*A k b)*interpolatedMoment A ξ (pderiv k p) t) := by
  simpa [hc] using sum_jointCoordDeriv1_residual A F F₁ ξ j p t

omit [DecidableEq B] [DecidableEq K] in
/-- The interpolation identity at a fixed array of signs, with a residual. -/
theorem jointInterpolation_residual_identity (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ : B → (B → ℝ) → ℝ) (e : B → Bool) (p : MvPolynomial K ℝ) (t : ℝ)
    (ht : 0<t) :
    F (signArray e)*((1/(2*Real.sqrt t))*(∑ j, coarseForms A (signArray e) j*
        interpolatedMoment A (signArray e) (pderiv j p) t) -
      (1/2)*(∑ j, ∑ k, (∑ b, A j b*A k b)*
        interpolatedMoment A (signArray e) (pderiv k (pderiv j p)) t)) =
      (1/(2*Real.sqrt t))*((∑ j, ∑ b, A j b*(
        signValue (e b)*(F (signArray e)*interpolatedMoment A (signArray e) (pderiv j p) t) -
        jointCoordDeriv1 A F F₁ b (signArray e) (pderiv j p) t)) +
        ∑ j, (∑ b, A j b*F₁ b (signArray e))*interpolatedMoment A (signArray e) (pderiv j p) t) := by
  let ξ := signArray e
  have h1 (j : K) :
      (∑ b, A j b*(signValue (e b)*(F ξ*interpolatedMoment A ξ (pderiv j p) t))) =
        F ξ*(coarseForms A ξ j*interpolatedMoment A ξ (pderiv j p) t) := by
    unfold coarseForms
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by dsimp [ξ,signArray]; ring
  have h2 (j : K) := sum_jointCoordDeriv1_residual A F F₁ ξ j (pderiv j p) t
  change _ = (1/(2*Real.sqrt t))*((∑ j, ∑ b, A j b*(
        signValue (e b)*(F ξ*interpolatedMoment A ξ (pderiv j p) t) -
        jointCoordDeriv1 A F F₁ b ξ (pderiv j p) t)) +
        ∑ j, (∑ b, A j b*F₁ b ξ)*interpolatedMoment A ξ (pderiv j p) t)
  simp_rw [mul_sub,Finset.sum_sub_distrib,h1,h2]
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have ht0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  field_simp
  ring

theorem jointInterpolation_remainder_identity (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ : B → (B → ℝ) → ℝ) (e : B → Bool) (p : MvPolynomial K ℝ) (t : ℝ)
    (ht : 0<t) (hc : ∀ j, ∑ b, A j b*F₁ b (signArray e) = 0) :
    F (signArray e)*((1/(2*Real.sqrt t))*(∑ j, coarseForms A (signArray e) j*
        interpolatedMoment A (signArray e) (pderiv j p) t) -
      (1/2)*(∑ j, ∑ k, (∑ b, A j b*A k b)*
        interpolatedMoment A (signArray e) (pderiv k (pderiv j p)) t)) =
      (1/(2*Real.sqrt t))*(∑ j, ∑ b, A j b*(
        signValue (e b)*(F (signArray e)*interpolatedMoment A (signArray e) (pderiv j p) t) -
        jointCoordDeriv1 A F F₁ b (signArray e) (pderiv j p) t)) := by
  simpa [hc] using jointInterpolation_residual_identity A F F₁ e p t ht

/-- The derivative of the joint expectation with the first-order residual retained. -/
theorem hasDerivAt_jointInterpolation_residual (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ : B → (B → ℝ) → ℝ) (p : MvPolynomial K ℝ) (t : ℝ)
    (ht : 0<t) (ht' : t<1) :
    HasDerivAt (jointInterpolatedMoment A F p)
      ((1/(2*Real.sqrt t))*((∑ j, ∑ b, A j b*(
        signAverage (fun e => signValue (e b)*(F (signArray e)*
          interpolatedMoment A (signArray e) (pderiv j p) t)) -
        signAverage (fun e => jointCoordDeriv1 A F F₁ b (signArray e) (pderiv j p) t)))+
        ∑ j, signAverage (fun e => (∑ b, A j b*F₁ b (signArray e))*
          interpolatedMoment A (signArray e) (pderiv j p) t))) t := by
  refine (hasDerivAt_jointInterpolatedMoment A F p t ht ht').congr_deriv ?_
  simp_rw [jointInterpolation_residual_identity A F F₁ _ p t ht]
  rw [signAverage_const_mul,signAverage_add,signAverage_sum]
  simp_rw [signAverage_sum,signAverage_const_mul,signAverage_sub]

theorem hasDerivAt_jointInterpolation_remainder (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ : B → (B → ℝ) → ℝ) (p : MvPolynomial K ℝ) (t : ℝ)
    (ht : 0<t) (ht' : t<1) (hc : ∀ e j, ∑ b, A j b*F₁ b (signArray e) = 0) :
    HasDerivAt (jointInterpolatedMoment A F p)
      ((1/(2*Real.sqrt t))*(∑ j, ∑ b, A j b*(
        signAverage (fun e => signValue (e b)*(F (signArray e)*
          interpolatedMoment A (signArray e) (pderiv j p) t)) -
        signAverage (fun e => jointCoordDeriv1 A F F₁ b (signArray e) (pderiv j p) t)))) t := by
  simpa [hc,signAverage] using hasDerivAt_jointInterpolation_residual A F F₁ p t ht ht'

omit [Fintype K] [DecidableEq K] in
theorem jointInterpolatedMoment_one (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (p : MvPolynomial K ℝ) :
    jointInterpolatedMoment A F p 1 =
      signAverage (fun e => F (signArray e)*eval (coarseForms A (signArray e)) p) := by
  simp [jointInterpolatedMoment,interpolatedMoment]

omit [Fintype K] [DecidableEq K] in
theorem jointInterpolatedMoment_zero (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (p : MvPolynomial K ℝ) :
    jointInterpolatedMoment A F p 0 =
      signAverage (fun e => F (signArray e)) *
        (∫ x, eval (fun j => ∑ b, A j b*x b) p ∂standardGaussianLaw B) := by
  simp only [jointInterpolatedMoment,interpolatedMoment,Real.sqrt_zero,zero_mul,sub_zero,
    Real.sqrt_one,one_mul,zero_add]
  rw [mul_comm,← signAverage_const_mul]
  congr 1
  funext e
  ring

/-- Finite-sign form of the interpolation inequality in Proposition 3.1.
The hypothesis on M is the third derivative bound, and its weighted sum is
the quantity estimated by the coefficient and moment bounds of Step 1. -/
theorem abs_joint_sign_gaussian_comparison_residual (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ F₃ : B → (B → ℝ) → ℝ) (p : MvPolynomial K ℝ)
    (M : ℝ → K → B → (B → Bool) → ℝ) (C δ : ℝ) (hδ : 0≤δ)
    (hF : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F (Function.update ξ b u)) (F₁ b (Function.update ξ b s)) s)
    (hF₁ : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₁ b (Function.update ξ b u)) (F₂ b (Function.update ξ b s)) s)
    (hF₂ : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₂ b (Function.update ξ b u)) (F₃ b (Function.update ξ b s)) s)
    (hc : ∀ t ∈ Set.Ioo (0:ℝ) 1, |∑ j, signAverage (fun e => (∑ b, A j b*F₁ b (signArray e))*
          interpolatedMoment A (signArray e) (pderiv j p) t)| ≤ δ)
    (hM : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ j b e s, s ∈ Set.Icc (-1:ℝ) 1 →
      |jointCoordDeriv3 A F F₁ F₂ F₃ b (Function.update (signArray e) b s) (pderiv j p) t| ≤ M t j b e)
    (hC : ∀ t ∈ Set.Ioo (0:ℝ) 1, (∑ j, ∑ b, |A j b| *signAverage (M t j b)) ≤ C) :
    |signAverage (fun e => F (signArray e)*eval (coarseForms A (signArray e)) p) -
      signAverage (fun e => F (signArray e)) *
        (∫ x, eval (fun j => ∑ b, A j b*x b) p ∂standardGaussianLaw B)| ≤ (2/3)*C+δ := by
  rw [← jointInterpolatedMoment_one,← jointInterpolatedMoment_zero]
  have hder (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :=
    hasDerivAt_jointInterpolation_residual A F F₁ p t ht.1 ht.2
  have hbound (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
      |deriv (jointInterpolatedMoment A F p) t| ≤ (C/3+δ/2)/Real.sqrt t := by
    rw [(hder t ht).deriv,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(2*Real.sqrt t))]
    let R : K → B → ℝ := fun j b =>
      signAverage (fun e => signValue (e b)*(F (signArray e)*interpolatedMoment A (signArray e) (pderiv j p) t)) -
        signAverage (fun e => jointCoordDeriv1 A F F₁ b (signArray e) (pderiv j p) t)
    have hr (j : K) (b : B) : |R j b| ≤ (2/3)*signAverage (M t j b) :=
      abs_jointCoord_ibp A F F₁ F₂ F₃ b (pderiv j p) t _ (hF b) (hF₁ b) (hF₂ b) (hM t ht j b)
    have hs : |∑ j, ∑ b, A j b*R j b| ≤ (2/3)*C := by
      calc
        _ ≤ ∑ j, |∑ b, A j b*R j b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, ∑ b, |A j b*R j b| := Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, ∑ b, |A j b| *((2/3)*signAverage (M t j b)) := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum
          intro b _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hr j b) (abs_nonneg _)
        _ = (2/3)*(∑ j, ∑ b, |A j b| *signAverage (M t j b)) := by
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro b _
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hC t ht) (by norm_num)
    have hs' : |(∑ j, ∑ b, A j b*R j b)+
        ∑ j, signAverage (fun e => (∑ b, A j b*F₁ b (signArray e))*
          interpolatedMoment A (signArray e) (pderiv j p) t)| ≤ (2/3)*C+δ :=
      (abs_add_le _ _).trans (add_le_add hs (hc t ht))
    calc
      _ ≤ (1/(2*Real.sqrt t))*((2/3)*C+δ) := mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = _ := by ring
  have ht₀ : (1/2:ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hC₀ : 0 ≤ C := le_trans (show
      0 ≤ ∑ j : K, ∑ b : B, |A j b| * signAverage (M (1/2) j b) from
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (abs_nonneg _) (by
          have h := signAverage_mono (f := fun _ => 0) (g := M (1/2) j b)
            (fun e => le_trans (abs_nonneg _) (hM _ ht₀ j b e 0 (by norm_num)))
          simpa [signAverage] using h))
    (hC _ ht₀)
  have h := abs_endpoint_sub_le_of_deriv_inv_sqrt (show 0≤C/3+δ/2 by positivity)
    (continuous_jointInterpolatedMoment A F p).continuousOn
    (fun t ht => (hder t ht).differentiableAt) hbound
  linarith

theorem abs_joint_sign_gaussian_comparison (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ F₃ : B → (B → ℝ) → ℝ) (p : MvPolynomial K ℝ)
    (M : ℝ → K → B → (B → Bool) → ℝ) (C : ℝ)
    (hF : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F (Function.update ξ b u)) (F₁ b (Function.update ξ b s)) s)
    (hF₁ : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₁ b (Function.update ξ b u)) (F₂ b (Function.update ξ b s)) s)
    (hF₂ : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₂ b (Function.update ξ b u)) (F₃ b (Function.update ξ b s)) s)
    (hc : ∀ e j, ∑ b, A j b*F₁ b (signArray e) = 0)
    (hM : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ j b e s, s ∈ Set.Icc (-1:ℝ) 1 →
      |jointCoordDeriv3 A F F₁ F₂ F₃ b (Function.update (signArray e) b s) (pderiv j p) t| ≤ M t j b e)
    (hC : ∀ t ∈ Set.Ioo (0:ℝ) 1, (∑ j, ∑ b, |A j b| *signAverage (M t j b)) ≤ C) :
    |signAverage (fun e => F (signArray e)*eval (coarseForms A (signArray e)) p) -
      signAverage (fun e => F (signArray e)) *
        (∫ x, eval (fun j => ∑ b, A j b*x b) p ∂standardGaussianLaw B)| ≤ (2/3)*C := by
  simpa only [add_zero] using abs_joint_sign_gaussian_comparison_residual A F F₁ F₂ F₃ p M C 0
    (by norm_num) hF hF₁ hF₂ (fun t ht => by simp [hc,signAverage]) hM hC

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

omit [Fintype B] [DecidableEq B] [DecidableEq K] in
theorem coarseDerivative_sum (A : K → B → ℝ) (b : B) {J : Type*}
    (S : Finset J) (q : J → MvPolynomial K ℝ) :
    coarseDerivative A b (∑ j ∈ S, q j) = ∑ j ∈ S, coarseDerivative A b (q j) := by
  simp only [coarseDerivative,map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

omit [Fintype B] [DecidableEq B] [DecidableEq K] in
theorem coarseDerivative_C_mul (A : K → B → ℝ) (b : B) (c : ℝ) (p : MvPolynomial K ℝ) :
    coarseDerivative A b (C c*p) = C c*coarseDerivative A b p := by
  simp only [coarseDerivative,pderiv_C_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq B] [DecidableEq K] in
private theorem abs_interpolatedMoment_sum_C_mul_le (A : K → B → ℝ) (ξ : B → ℝ)
    (p : K → MvPolynomial K ℝ) (c : K → ℝ) (t H : ℝ)
    (h : ∀ j, |interpolatedMoment A ξ (p j) t| ≤ H) :
    |interpolatedMoment A ξ (∑ j, C (c j)*p j) t| ≤ (∑ j, |c j|)*H := by
  simp only [interpolatedMoment_sum,interpolatedMoment_C_mul,Finset.sum_mul]
  calc
    _ ≤ ∑ j, |c j*interpolatedMoment A ξ (p j) t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

omit [DecidableEq B] [DecidableEq K] in
theorem abs_interpolatedMoment_coarseDerivative (A : K → B → ℝ) (ξ : B → ℝ)
    (p : MvPolynomial K ℝ) (b : B) (t H : ℝ)
    (h : ∀ j, |interpolatedMoment A ξ (pderiv j p) t| ≤ H) :
    |interpolatedMoment A ξ (coarseDerivative A b p) t| ≤ (∑ j, |A j b|)*H :=
  abs_interpolatedMoment_sum_C_mul_le A ξ _ _ _ _ h

omit [DecidableEq B] [DecidableEq K] in
theorem abs_interpolatedMoment_coarseDerivative_two (A : K → B → ℝ) (ξ : B → ℝ)
    (p : MvPolynomial K ℝ) (b : B) (t H : ℝ)
    (h : ∀ j k, |interpolatedMoment A ξ (pderiv k (pderiv j p)) t| ≤ H) :
    |interpolatedMoment A ξ (coarseDerivative A b (coarseDerivative A b p)) t| ≤
      (∑ j, |A j b|)^2*H := by
  have he : coarseDerivative A b (coarseDerivative A b p) =
      ∑ j, C (A j b)*coarseDerivative A b (pderiv j p) := by
    conv_lhs => rw [show coarseDerivative A b p = ∑ j, C (A j b)*pderiv j p from rfl]
    rw [coarseDerivative_sum]
    simp only [coarseDerivative_C_mul]
  rw [he]
  calc
    _ ≤ (∑ j, |A j b|)*((∑ j, |A j b|)*H) :=
      abs_interpolatedMoment_sum_C_mul_le A ξ _ _ _ _ fun j =>
        abs_interpolatedMoment_coarseDerivative A ξ _ b t H (h j)
    _ = _ := by ring

omit [DecidableEq B] [DecidableEq K] in
theorem abs_interpolatedMoment_coarseDerivative_three (A : K → B → ℝ) (ξ : B → ℝ)
    (p : MvPolynomial K ℝ) (b : B) (t H : ℝ)
    (h : ∀ j k l, |interpolatedMoment A ξ (pderiv l (pderiv k (pderiv j p))) t| ≤ H) :
    |interpolatedMoment A ξ (coarseDerivative A b (coarseDerivative A b (coarseDerivative A b p))) t| ≤
      (∑ j, |A j b|)^3*H := by
  have he : coarseDerivative A b (coarseDerivative A b (coarseDerivative A b p)) =
      ∑ j, C (A j b)*coarseDerivative A b (coarseDerivative A b (pderiv j p)) := by
    conv_lhs => rw [show coarseDerivative A b p = ∑ j, C (A j b)*pderiv j p from rfl]
    simp only [coarseDerivative_sum,coarseDerivative_C_mul]
  rw [he]
  calc
    _ ≤ (∑ j, |A j b|)*((∑ j, |A j b|)^2*H) :=
      abs_interpolatedMoment_sum_C_mul_le A ξ _ _ _ _ fun j =>
        abs_interpolatedMoment_coarseDerivative_two A ξ _ b t H (h j)
    _ = _ := by ring

omit [DecidableEq B] [DecidableEq K] in
/-- The actual third derivative remainder in the interpolation, bounded by
the four derivative bounds of the fine-energy product and the coarse polynomial moments. -/
theorem abs_jointCoordDeriv3_le (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ F₃ : B → (B → ℝ) → ℝ) (ξ : B → ℝ) (b : B) (p : MvPolynomial K ℝ) (t : ℝ)
    (d₀ d₁ d₂ d₃ H : ℝ) (h₀ : |F ξ| ≤ d₀) (h₁ : |F₁ b ξ| ≤ d₁)
    (h₂ : |F₂ b ξ| ≤ d₂) (h₃ : |F₃ b ξ| ≤ d₃) (ht : t ≤ 1)
    (hp₀ : |interpolatedMoment A ξ p t| ≤ H)
    (hp₁ : ∀ j, |interpolatedMoment A ξ (pderiv j p) t| ≤ H)
    (hp₂ : ∀ j k, |interpolatedMoment A ξ (pderiv k (pderiv j p)) t| ≤ H)
    (hp₃ : ∀ j k l, |interpolatedMoment A ξ (pderiv l (pderiv k (pderiv j p))) t| ≤ H) :
    let a := ∑ j, |A j b|
    |jointCoordDeriv3 A F F₁ F₂ F₃ b ξ p t| ≤ H*(d₃+3*d₂*a+3*d₁*a^2+d₀*a^3) := by
  dsimp only
  let a := ∑ j, |A j b|
  have ha : 0 ≤ a := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hH := (abs_nonneg _).trans hp₀
  have hd₀ := (abs_nonneg _).trans h₀
  have hd₁ := (abs_nonneg _).trans h₁
  have hd₂ := (abs_nonneg _).trans h₂
  have hd₃ := (abs_nonneg _).trans h₃
  have hs : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht
  have hs2 : (Real.sqrt t)^2 ≤ 1 := by nlinarith [Real.sqrt_nonneg t]
  have hs3 : (Real.sqrt t)^3 ≤ 1 := by
    calc
      _ = (Real.sqrt t)^2*Real.sqrt t := by ring
      _ ≤ 1*1 := mul_le_mul hs2 hs (Real.sqrt_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hP₁ := abs_interpolatedMoment_coarseDerivative A ξ p b t H hp₁
  have hP₂ := abs_interpolatedMoment_coarseDerivative_two A ξ p b t H hp₂
  have hP₃ := abs_interpolatedMoment_coarseDerivative_three A ξ p b t H hp₃
  dsimp only [jointCoordDeriv3]
  calc
    _ ≤ |F₃ b ξ*interpolatedMoment A ξ p t| +
        |3*F₂ b ξ*Real.sqrt t*interpolatedMoment A ξ (coarseDerivative A b p) t| +
        |3*F₁ b ξ*(Real.sqrt t)^2*interpolatedMoment A ξ (coarseDerivative A b (coarseDerivative A b p)) t| +
        |F ξ*(Real.sqrt t)^3*interpolatedMoment A ξ (coarseDerivative A b (coarseDerivative A b (coarseDerivative A b p))) t| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ d₃*H + 3*d₂*1*(a*H) + 3*d₁*1*(a^2*H) + d₀*1*(a^3*H) := by
      simp only [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (3:ℝ)),abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]
      gcongr
    _ = _ := by dsimp [a]; ring

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

/-- Sum of the absolute coefficients of one fine variable across the coarse forms. -/
noncomputable def coarseAbsCoeff (A : K → B → ℝ) (b : B) : ℝ := ∑ j, |A j b|

omit [Fintype B] [DecidableEq B] [DecidableEq K] in
theorem coarseAbsCoeff_le (A : K → B → ℝ) (η : ℝ) (h : ∀ j b, |A j b| ≤ η) (b : B) :
    coarseAbsCoeff A b ≤ (Fintype.card K:ℝ)*η := by
  unfold coarseAbsCoeff
  calc
    _ ≤ ∑ _ : K, η := Finset.sum_le_sum fun j _ => h j b
    _ = _ := by simp

omit [DecidableEq B] [DecidableEq K] in
theorem sum_coarseAbsCoeff_sq_le (A : K → B → ℝ) (h : ∀ j, ∑ b, (A j b)^2 ≤ 1) :
    ∑ b, (coarseAbsCoeff A b)^2 ≤ (Fintype.card K:ℝ)^2 := by
  have hp (j k : K) : (∑ b, |A j b| *|A k b|) ≤ 1 := by
    have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ (fun b => |A j b|) (fun b => |A k b|)
      (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
    simp only [sq_abs] at hcs
    exact hcs.trans (by
      calc
        _ ≤ Real.sqrt 1*Real.sqrt 1 := mul_le_mul (Real.sqrt_le_sqrt (h j)) (Real.sqrt_le_sqrt (h k))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := by simp)
  simp only [coarseAbsCoeff,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : K, ∑ k : K, ∑ b : B, |A k b| * |A j b| :=
      Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ ≤ ∑ _j : K, ∑ _k : K, (1:ℝ) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hp k j
    _ = _ := by simp

omit [DecidableEq B] in
/-- Bounding the weighted third-derivative remainder by the first through third
derivative sums of the product of energies. -/
theorem sum_weighted_derivative_remainder_le (a d₁ d₂ d₃ : B → ℝ)
    (d₀ L W : ℝ) (ha : ∀ b, 0 ≤ a b) (hd₁ : ∀ b, 0 ≤ d₁ b)
    (hd₂ : ∀ b, 0 ≤ d₂ b) (hd₃ : ∀ b, 0 ≤ d₃ b) (hd₀ : 0 ≤ d₀)
    (_hL : 0 ≤ L) (hW : 0 ≤ W) (haL : ∀ b, a b ≤ L) (haW : ∑ b, (a b)^2 ≤ W^2) :
    ∑ b, a b*(d₃ b+3*d₂ b*a b+3*d₁ b*(a b)^2+d₀*(a b)^3) ≤
      L*(∑ b, d₃ b) + 3*L^2*(∑ b, d₂ b) +
      3*L^2*W*Real.sqrt (∑ b, (d₁ b)^2) + d₀*L^2*W^2 := by
  have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ a d₁ (fun b _ => ha b) (fun b _ => hd₁ b)
  have hcs' : ∑ b, a b*d₁ b ≤ W*Real.sqrt (∑ b, (d₁ b)^2) := by
    refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact (Real.sqrt_le_sqrt haW).trans_eq (Real.sqrt_sq hW)
  calc
    _ = (∑ b, a b*d₃ b) + 3*(∑ b, (a b)^2*d₂ b) +
        3*(∑ b, (a b)^3*d₁ b) + d₀*(∑ b, (a b)^4) := by
      have he (b : B) : a b*(d₃ b+3*d₂ b*a b+3*d₁ b*(a b)^2+d₀*(a b)^3) =
          a b*d₃ b+3*((a b)^2*d₂ b)+3*((a b)^3*d₁ b)+d₀*(a b)^4 := by ring
      simp only [he,Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := by
      have h3 : ∑ b, a b*d₃ b ≤ L*(∑ b, d₃ b) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (haL b) (hd₃ b)
      have h2 : ∑ b, (a b)^2*d₂ b ≤ L^2*(∑ b, d₂ b) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha b) (haL b) 2) (hd₂ b)
      have h1 : ∑ b, (a b)^3*d₁ b ≤ L^2*W*Real.sqrt (∑ b, (d₁ b)^2) := by
        calc
          _ ≤ L^2*(∑ b, a b*d₁ b) := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro b _
            rw [pow_succ _ 2,mul_assoc]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha b) (haL b) 2) (mul_nonneg (ha b) (hd₁ b))
          _ ≤ L^2*(W*Real.sqrt (∑ b, (d₁ b)^2)) :=
            mul_le_mul_of_nonneg_left hcs' (sq_nonneg _)
          _ = _ := by ring
      have h0 : ∑ b, (a b)^4 ≤ L^2*W^2 := by
        calc
          _ ≤ L^2*(∑ b, (a b)^2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro b _
            rw [show (a b)^4=(a b)^2*(a b)^2 by ring]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha b) (haL b) 2) (sq_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left haW (sq_nonneg _)
      have h1' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 3)
      have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 3)
      have h0' := mul_le_mul_of_nonneg_left h0 hd₀
      linarith

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

/-- Finite-sign Cauchy--Schwarz, in the normalization of the joint comparison. -/
theorem signAverage_mul_le_sqrt (f g : (B → Bool) → ℝ)
    (hf : ∀ e, 0 ≤ f e) (hg : ∀ e, 0 ≤ g e) :
    signAverage (fun e => f e*g e) ≤
      Real.sqrt (signAverage (fun e => (f e)^2))*Real.sqrt (signAverage (fun e => (g e)^2)) := by
  let w : ℝ := (Fintype.card (B → Bool):ℝ)⁻¹
  have hw : 0 ≤ w := by positivity
  have h := sum_mul_le_sqrt_mul_sqrt Finset.univ f g (fun e _ => hf e) (fun e _ => hg e)
  unfold signAverage
  change w*(∑ e, f e*g e) ≤ Real.sqrt (w*(∑ e, (f e)^2))*Real.sqrt (w*(∑ e, (g e)^2))
  calc
    _ ≤ w*(Real.sqrt (∑ e, (f e)^2)*Real.sqrt (∑ e, (g e)^2)) :=
      mul_le_mul_of_nonneg_left h hw
    _ = _ := by
      rw [Real.sqrt_mul hw,Real.sqrt_mul hw]
      calc
        _ = (Real.sqrt w)^2*(Real.sqrt (∑ e, (f e)^2)*Real.sqrt (∑ e, (g e)^2)) := by rw [Real.sq_sqrt hw]
        _ = _ := by ring

/-- The finite comparison with the actual moment and derivative-sum bounds separated.
The four cross moments can be bounded by Cauchy--Schwarz and the energy moments. -/
theorem abs_joint_sign_comparison_of_envelopes_residual (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ F₃ : B → (B → ℝ) → ℝ) (p : MvPolynomial K ℝ)
    (H d₀ : (B → Bool) → ℝ) (d₁ d₂ d₃ : (B → Bool) → B → ℝ)
    (η C₀ C₁ C₂ C₃ ρ : ℝ) (hη : 0 ≤ η) (hρ : 0≤ρ)
    (hA : ∀ j b, |A j b| ≤ η) (hA₂ : ∀ j, ∑ b, (A j b)^2 ≤ 1)
    (hH : ∀ e, 0 ≤ H e) (hd₀ : ∀ e, 0 ≤ d₀ e)
    (hd₁ : ∀ e b, 0 ≤ d₁ e b) (hd₂ : ∀ e b, 0 ≤ d₂ e b) (hd₃ : ∀ e b, 0 ≤ d₃ e b)
    (hF : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F (Function.update ξ b u)) (F₁ b (Function.update ξ b s)) s)
    (hF₁ : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₁ b (Function.update ξ b u)) (F₂ b (Function.update ξ b s)) s)
    (hF₂ : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₂ b (Function.update ξ b u)) (F₃ b (Function.update ξ b s)) s)
    (hc : ∀ e j, |∑ b, A j b*F₁ b (signArray e)| ≤ ρ*d₀ e)
    (hD₀ : ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → |F (Function.update (signArray e) b s)| ≤ d₀ e)
    (hD₁ : ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → |F₁ b (Function.update (signArray e) b s)| ≤ d₁ e b)
    (hD₂ : ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → |F₂ b (Function.update (signArray e) b s)| ≤ d₂ e b)
    (hD₃ : ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → |F₃ b (Function.update (signArray e) b s)| ≤ d₃ e b)
    (hp₁ : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → ∀ j,
      |interpolatedMoment A (Function.update (signArray e) b s) (pderiv j p) t| ≤ H e)
    (hp₂ : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → ∀ j k,
      |interpolatedMoment A (Function.update (signArray e) b s) (pderiv k (pderiv j p)) t| ≤ H e)
    (hp₃ : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → ∀ j k l,
      |interpolatedMoment A (Function.update (signArray e) b s) (pderiv l (pderiv k (pderiv j p))) t| ≤ H e)
    (hp₄ : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → ∀ j k l m,
      |interpolatedMoment A (Function.update (signArray e) b s) (pderiv m (pderiv l (pderiv k (pderiv j p)))) t| ≤ H e)
    (hC₀ : signAverage (fun e => H e*d₀ e) ≤ C₀)
    (hC₁ : signAverage (fun e => H e*Real.sqrt (∑ b, (d₁ e b)^2)) ≤ C₁)
    (hC₂ : signAverage (fun e => H e*(∑ b, d₂ e b)) ≤ C₂)
    (hC₃ : signAverage (fun e => H e*(∑ b, d₃ e b)) ≤ C₃) :
    let W : ℝ := Fintype.card K
    let L := W*η
    |signAverage (fun e => F (signArray e)*eval (coarseForms A (signArray e)) p) -
      signAverage (fun e => F (signArray e)) *
        (∫ x, eval (fun j => ∑ b, A j b*x b) p ∂standardGaussianLaw B)| ≤
       (2/3)*(L*C₃+3*L^2*C₂+3*L^2*W*C₁+L^2*W^2*C₀)+W*ρ*C₀ := by
  dsimp only
  let W : ℝ := Fintype.card K
  let L := W*η
  let a := coarseAbsCoeff A
  let M : B → (B → Bool) → ℝ := fun b e =>
    H e*(d₃ e b+3*d₂ e b*a b+3*d₁ e b*(a b)^2+d₀ e*(a b)^3)
  have hW : 0 ≤ W := by positivity
  have hL : 0 ≤ L := mul_nonneg hW hη
  have ha (b : B) : 0 ≤ a b := Finset.sum_nonneg fun j _ => abs_nonneg _
  have haL (b : B) : a b ≤ L := coarseAbsCoeff_le A η hA b
  have haW : ∑ b, (a b)^2 ≤ W^2 := sum_coarseAbsCoeff_sq_le A hA₂
  have hC₀' : 0≤C₀ := by
    have hh := signAverage_mono (f := fun _ => 0) (g:=fun e => H e*d₀ e)
      (fun e => mul_nonneg (hH e) (hd₀ e))
    have hz : signAverage (fun _ : B → Bool => (0:ℝ))=0 := by simp [signAverage]
    rw [hz] at hh
    exact hh.trans hC₀
  apply abs_joint_sign_gaussian_comparison_residual A F F₁ F₂ F₃ p (fun _ _ b => M b) _
    (W*ρ*C₀) (by positivity) hF hF₁ hF₂
  · intro t ht
    have hp (j : K) (e : B → Bool) :
        |(∑ b, A j b*F₁ b (signArray e))*interpolatedMoment A (signArray e) (pderiv j p) t| ≤ H e*(ρ*d₀ e) := by
      by_cases hb : Nonempty B
      · obtain ⟨b⟩ := hb
        have hs : signArray e b ∈ Set.Icc (-1:ℝ) 1 := by
          cases he : e b <;> simp [signArray,signValue,he]
        have hp' := hp₁ t ht e b (signArray e b) hs j
        rw [Function.update_eq_self] at hp'
        rw [abs_mul,mul_comm]
        exact mul_le_mul hp' (hc e j) (abs_nonneg _) (hH e)
      · let := not_nonempty_iff.mp hb
        simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_mul,abs_zero]
        exact mul_nonneg (hH e) (mul_nonneg hρ (hd₀ e))
    calc
      _ ≤ ∑ j, |signAverage (fun e => (∑ b, A j b*F₁ b (signArray e))*
          interpolatedMoment A (signArray e) (pderiv j p) t)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : K, ρ*C₀ := by
        apply Finset.sum_le_sum
        intro j _
        refine (abs_signAverage_le _).trans ((signAverage_mono (hp j)).trans ?_)
        have he (e : B → Bool) : H e*(ρ*d₀ e)=ρ*(H e*d₀ e) := by ring
        simp_rw [he,signAverage_const_mul]
        exact mul_le_mul_of_nonneg_left hC₀ hρ
      _ = W*ρ*C₀ := by simp [W,Finset.sum_const,nsmul_eq_mul,mul_assoc]
  · intro t ht j b e s hs
    exact abs_jointCoordDeriv3_le A F F₁ F₂ F₃ (Function.update (signArray e) b s) b
      (pderiv j p) t (d₀ e) (d₁ e b) (d₂ e b) (d₃ e b) (H e)
      (hD₀ e b s hs) (hD₁ e b s hs) (hD₂ e b s hs) (hD₃ e b s hs) ht.2.le
      (hp₁ t ht e b s hs j) (hp₂ t ht e b s hs j) (hp₃ t ht e b s hs j) (hp₄ t ht e b s hs j)
  · intro t ht
    change ∑ j, ∑ b, |A j b| *signAverage (M b) ≤ L*C₃+3*L^2*C₂+3*L^2*W*C₁+L^2*W^2*C₀
    have he : (∑ j, ∑ b, |A j b| *signAverage (M b)) =
        signAverage (fun e => H e*(∑ b, a b*(d₃ e b+3*d₂ e b*a b+3*d₁ e b*(a b)^2+d₀ e*(a b)^3))) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      change (∑ b, a b*signAverage (M b)) = _
      simp_rw [← signAverage_const_mul,← signAverage_sum]
      congr 1
      funext e
      simp only [M,Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [he]
    calc
      _ ≤ signAverage (fun e => H e*(L*(∑ b, d₃ e b)+3*L^2*(∑ b, d₂ e b)+
          3*L^2*W*Real.sqrt (∑ b, (d₁ e b)^2)+d₀ e*L^2*W^2)) :=
        signAverage_mono fun e => mul_le_mul_of_nonneg_left
          (sum_weighted_derivative_remainder_le a (d₁ e) (d₂ e) (d₃ e) (d₀ e) L W
            ha (hd₁ e) (hd₂ e) (hd₃ e) (hd₀ e) hL hW haL haW) (hH e)
      _ = L*signAverage (fun e => H e*(∑ b, d₃ e b)) +
          3*L^2*signAverage (fun e => H e*(∑ b, d₂ e b)) +
          3*L^2*W*signAverage (fun e => H e*Real.sqrt (∑ b, (d₁ e b)^2)) +
          L^2*W^2*signAverage (fun e => H e*d₀ e) := by
        have h (e : B → Bool) : H e*(L*(∑ b, d₃ e b)+3*L^2*(∑ b, d₂ e b)+
            3*L^2*W*Real.sqrt (∑ b, (d₁ e b)^2)+d₀ e*L^2*W^2) =
          L*(H e*(∑ b, d₃ e b))+3*L^2*(H e*(∑ b, d₂ e b))+
          3*L^2*W*(H e*Real.sqrt (∑ b, (d₁ e b)^2))+L^2*W^2*(H e*d₀ e) := by ring
        simp_rw [h,signAverage_add,signAverage_const_mul]
      _ ≤ _ := by gcongr

theorem abs_joint_sign_comparison_of_envelopes (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ F₃ : B → (B → ℝ) → ℝ) (p : MvPolynomial K ℝ)
    (H d₀ : (B → Bool) → ℝ) (d₁ d₂ d₃ : (B → Bool) → B → ℝ)
    (η C₀ C₁ C₂ C₃ : ℝ) (hη : 0 ≤ η)
    (hA : ∀ j b, |A j b| ≤ η) (hA₂ : ∀ j, ∑ b, (A j b)^2 ≤ 1)
    (hH : ∀ e, 0 ≤ H e) (hd₀ : ∀ e, 0 ≤ d₀ e)
    (hd₁ : ∀ e b, 0 ≤ d₁ e b) (hd₂ : ∀ e b, 0 ≤ d₂ e b) (hd₃ : ∀ e b, 0 ≤ d₃ e b)
    (hF : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F (Function.update ξ b u)) (F₁ b (Function.update ξ b s)) s)
    (hF₁ : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₁ b (Function.update ξ b u)) (F₂ b (Function.update ξ b s)) s)
    (hF₂ : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₂ b (Function.update ξ b u)) (F₃ b (Function.update ξ b s)) s)
    (hc : ∀ e j, ∑ b, A j b*F₁ b (signArray e) = 0)
    (hD₀ : ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → |F (Function.update (signArray e) b s)| ≤ d₀ e)
    (hD₁ : ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → |F₁ b (Function.update (signArray e) b s)| ≤ d₁ e b)
    (hD₂ : ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → |F₂ b (Function.update (signArray e) b s)| ≤ d₂ e b)
    (hD₃ : ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → |F₃ b (Function.update (signArray e) b s)| ≤ d₃ e b)
    (hp₁ : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → ∀ j,
      |interpolatedMoment A (Function.update (signArray e) b s) (pderiv j p) t| ≤ H e)
    (hp₂ : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → ∀ j k,
      |interpolatedMoment A (Function.update (signArray e) b s) (pderiv k (pderiv j p)) t| ≤ H e)
    (hp₃ : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → ∀ j k l,
      |interpolatedMoment A (Function.update (signArray e) b s) (pderiv l (pderiv k (pderiv j p))) t| ≤ H e)
    (hp₄ : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → ∀ j k l m,
      |interpolatedMoment A (Function.update (signArray e) b s) (pderiv m (pderiv l (pderiv k (pderiv j p)))) t| ≤ H e)
    (hC₀ : signAverage (fun e => H e*d₀ e) ≤ C₀)
    (hC₁ : signAverage (fun e => H e*Real.sqrt (∑ b, (d₁ e b)^2)) ≤ C₁)
    (hC₂ : signAverage (fun e => H e*(∑ b, d₂ e b)) ≤ C₂)
    (hC₃ : signAverage (fun e => H e*(∑ b, d₃ e b)) ≤ C₃) :
    let W : ℝ := Fintype.card K
    let L := W*η
    |signAverage (fun e => F (signArray e)*eval (coarseForms A (signArray e)) p) -
      signAverage (fun e => F (signArray e)) *
        (∫ x, eval (fun j => ∑ b, A j b*x b) p ∂standardGaussianLaw B)| ≤
       (2/3)*(L*C₃+3*L^2*C₂+3*L^2*W*C₁+L^2*W^2*C₀) := by
  simpa using abs_joint_sign_comparison_of_envelopes_residual A F F₁ F₂ F₃ p H d₀ d₁ d₂ d₃
    η C₀ C₁ C₂ C₃ 0 hη (by norm_num) hA hA₂ hH hd₀ hd₁ hd₂ hd₃ hF hF₁ hF₂
    (fun e j => by simp [hc]) hD₀ hD₁ hD₂ hD₃ hp₁ hp₂ hp₃ hp₄ hC₀ hC₁ hC₂ hC₃

end OrientedLines
