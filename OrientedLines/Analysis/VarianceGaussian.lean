module

public import OrientedLines.Analysis.JointInterpolation

/-! # Gaussian interpolation with a prescribed variance -/

@[expose] public section

set_option maxHeartbeats 2000000
namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial Finset Set
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

/-- Gaussian moment with independent Gaussian variables scaled by the standard
deviation of the common fine distribution. -/
noncomputable def varianceInterpolatedMoment (A : K → B → ℝ) (v : ℝ) (x : B → ℝ)
    (p : MvPolynomial K ℝ) (t : ℝ) : ℝ :=
  ∫ z, eval (fun j => Real.sqrt t*coarseForms A x j+
    Real.sqrt (1-t)*∑ b, (Real.sqrt v*A j b)*z b) p ∂standardGaussianLaw B

theorem integrable_varianceInterpolatedMoment (A : K → B → ℝ) (v : ℝ) (x : B → ℝ)
    (p : MvPolynomial K ℝ) (t : ℝ) :
    Integrable (fun z => eval (fun j => Real.sqrt t*coarseForms A x j+
    Real.sqrt (1-t)*∑ b, (Real.sqrt v*A j b)*z b) p) (standardGaussianLaw B) := by
  let D : K → B → ℝ := fun j b => Real.sqrt (1-t)*(Real.sqrt v*A j b)
  have he (z : B → ℝ) (j : K) : Real.sqrt (1-t)*∑ b, (Real.sqrt v*A j b)*z b =
      ∑ b, D j b*z b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by dsimp [D]; ring
  simp_rw [he]
  exact integrable_gaussian_affine_poly D _ p

theorem varianceInterpolatedMoment_sum (A : K → B → ℝ) (v : ℝ) (x : B → ℝ)
    {J : Type*} (S : Finset J) (p : J → MvPolynomial K ℝ) (t : ℝ) :
    varianceInterpolatedMoment A v x (∑ j ∈ S, p j) t =
      ∑ j ∈ S, varianceInterpolatedMoment A v x (p j) t := by
  simp only [varianceInterpolatedMoment,map_sum]
  rw [integral_finsetSum _ (fun j _ => integrable_varianceInterpolatedMoment A v x (p j) t)]

theorem varianceInterpolatedMoment_C_mul (A : K → B → ℝ) (v : ℝ) (x : B → ℝ)
    (c : ℝ) (p : MvPolynomial K ℝ) (t : ℝ) :
    varianceInterpolatedMoment A v x (C c*p) t = c*varianceInterpolatedMoment A v x p t := by
  simp only [varianceInterpolatedMoment,map_mul,eval_C,integral_const_mul]

theorem hasDerivAt_varianceInterpolatedMoment (A : K → B → ℝ) (v : ℝ) (hv : 0≤v) (x : B → ℝ)
    (p : MvPolynomial K ℝ) (t : ℝ) (ht : 0<t) (ht' : t<1) :
    HasDerivAt (varianceInterpolatedMoment A v x p)
      ((1/(2*Real.sqrt t))*(∑ j, coarseForms A x j*varianceInterpolatedMoment A v x (pderiv j p) t) -
        (v/2)*(∑ j, ∑ k, (∑ b, A j b*A k b)*varianceInterpolatedMoment A v x (pderiv k (pderiv j p)) t)) t := by
  have h := hasDerivAt_gaussianSqrtInterpolation (fun j b => Real.sqrt v*A j b) (coarseForms A x) p t ht ht'
  change HasDerivAt (varianceInterpolatedMoment A v x p) _ t at h
  refine h.congr_deriv ?_
  have he (j k : K) : (∑ b, (Real.sqrt v*A j b)*(Real.sqrt v*A k b))=v*(∑ b, A j b*A k b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    calc
      _ = (Real.sqrt v)^2*(A j b*A k b) := by ring
      _ = _ := by rw [Real.sq_sqrt hv]
  simp only [he,varianceInterpolatedMoment]
  simp_rw [mul_assoc,← Finset.mul_sum]
  ring

/-- Continuity of a Gaussian moment when its mean and its common Gaussian
rescaling vary continuously. -/
theorem continuous_varianceInterpolatedMoment (A : K → B → ℝ) (v : ℝ)
    (p : MvPolynomial K ℝ) :
    Continuous (fun q : (B → ℝ) × ℝ => varianceInterpolatedMoment A v q.1 p q.2) := by
  -- Split polynomial into deterministic mean coordinates, scale, and Gaussian coordinates.
  let f : K → MvPolynomial ((K ⊕ Unit) ⊕ B) ℝ := fun j =>
    X (.inl (.inl j)) + X (.inl (.inr ()))*
      ∑ b, C (Real.sqrt v*A j b)*X (.inr b)
  let r : MvPolynomial ((K ⊕ Unit) ⊕ B) ℝ := aeval f p
  let z : (K ⊕ Unit) → ((B → ℝ) × ℝ) → ℝ := fun i q =>
    Sum.elim (fun j => Real.sqrt q.2*coarseForms A q.1 j) (fun _ => Real.sqrt (1-q.2)) i
  have hz (i : K ⊕ Unit) : Continuous (z i) := by
    cases i with
    | inl j =>
      change Continuous (fun q : (B → ℝ) × ℝ => Real.sqrt q.2*∑ b, A j b*q.1 b)
      fun_prop
    | inr j =>
      change Continuous (fun q : (B → ℝ) × ℝ => Real.sqrt (1-q.2))
      fun_prop
  have he (q : (B → ℝ) × ℝ) (w : B → ℝ) :
      eval (Sum.elim (fun j => z j q) w) r =
        eval (fun j => Real.sqrt q.2*coarseForms A q.1 j+
          Real.sqrt (1-q.2)*∑ b, (Real.sqrt v*A j b)*w b) p := by
    let g : ((K ⊕ Unit) ⊕ B) → ℝ := Sum.elim (fun j => z j q) w
    have hf : r = eval₂ C f p := rfl
    change eval g r = _
    rw [hf,← eval_assoc f g p]
    have hg : eval g ∘ f = fun j => Real.sqrt q.2*coarseForms A q.1 j+
          Real.sqrt (1-q.2)*∑ b, (Real.sqrt v*A j b)*w b := by
      funext j
      simp [f,g,z,Function.comp_def]
    rw [hg]
  have hcont : Continuous (fun q : (B → ℝ) × ℝ => ∫ w,
      eval (Sum.elim (fun j => z j q) w) r ∂standardGaussianLaw B) := by
    let S := K ⊕ Unit
    -- The Gaussian integral of a monomial is a product of continuous powers
    -- and a fixed Gaussian moment; extend by finite addition.
    have hpoly (r' : MvPolynomial (S ⊕ B) ℝ) :
        Continuous (fun q : (B → ℝ) × ℝ => ∫ w,
          eval (Sum.elim (fun j => z j q) w) r' ∂standardGaussianLaw B) := by
      induction r' using MvPolynomial.induction_on' with
      | monomial d c =>
        have hsplit (q : (B → ℝ) × ℝ) (w : B → ℝ) :
            eval (Sum.elim (fun j => z j q) w) (monomial d c) =
              (c*∏ j : S, z j q^d (.inl j))*(∏ b, w b^d (.inr b)) := by
          rw [eval_monomial,Finsupp.prod_fintype,Fintype.prod_sum_type]
          · simp only [Sum.elim_inl,Sum.elim_inr,mul_assoc]; rfl
          · simp
        simp_rw [hsplit,integral_const_mul]
        exact (continuous_const.mul (continuous_finsetProd _ fun j _ => (hz j).pow _)).mul continuous_const
      | add p q hp hq =>
        have ha (u : (B → ℝ) × ℝ) : (∫ w, eval (Sum.elim (fun j => z j u) w) (p+q) ∂standardGaussianLaw B) =
            (∫ w, eval (Sum.elim (fun j => z j u) w) p ∂standardGaussianLaw B) +
            ∫ w, eval (Sum.elim (fun j => z j u) w) q ∂standardGaussianLaw B := by
          simp only [map_add]
          exact integral_add (integrable_eval_gaussian_split _ _) (integrable_eval_gaussian_split _ _)
        simp_rw [ha]
        exact hp.add hq
    exact hpoly r
  simpa only [he,varianceInterpolatedMoment] using hcont

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial Finset Set
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

private theorem hasDerivAt_coarseForms_update_var (A : K → B → ℝ) (ξ : B → ℝ) (j : K) (b : B) (s : ℝ) :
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

theorem hasDerivAt_varianceInterpolatedMoment_update (A : K → B → ℝ) (v₀ : ℝ) (ξ : B → ℝ) (b : B)
    (p : MvPolynomial K ℝ) (t s : ℝ) :
    HasDerivAt (fun u => varianceInterpolatedMoment A v₀ (Function.update ξ b u) p t)
      (Real.sqrt t*varianceInterpolatedMoment A v₀ (Function.update ξ b s) (coarseDerivative A b p) t) s := by
  let D : K → B → ℝ := fun j k => Real.sqrt (1-t)*(Real.sqrt v₀*A j k)
  let v : K → ℝ → ℝ := fun j u => Real.sqrt t*coarseForms A (Function.update ξ b u) j
  have hv (j : K) : HasDerivAt (v j) (Real.sqrt t*A j b) s :=
    (hasDerivAt_coarseForms_update_var A ξ j b s).const_mul (Real.sqrt t)
  have h := hasDerivAt_integral_gaussian_affine D p v _ s hv
  have he (u : ℝ) (x : B → ℝ) (j : K) :
      v j u + ∑ k, D j k*x k =
        Real.sqrt t*coarseForms A (Function.update ξ b u) j+Real.sqrt (1-t)*∑ k, (Real.sqrt v₀*A j k)*x k := by
    dsimp [v,D]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [he] at h
  change HasDerivAt (fun u => varianceInterpolatedMoment A v₀ (Function.update ξ b u) p t) _ s at h
  refine h.congr_deriv ?_
  simp only [coarseDerivative,varianceInterpolatedMoment_sum,varianceInterpolatedMoment_C_mul,Finset.mul_sum,mul_assoc]
  simp only [varianceInterpolatedMoment,Finset.mul_sum,mul_assoc]

noncomputable def varianceJointCoordDeriv1 (A : K → B → ℝ) (v : ℝ) (F : (B → ℝ) → ℝ)
    (F₁ : B → (B → ℝ) → ℝ) (b : B) (ξ : B → ℝ) (p : MvPolynomial K ℝ) (t : ℝ) : ℝ :=
  F₁ b ξ*varianceInterpolatedMoment A v ξ p t +
    F ξ*Real.sqrt t*varianceInterpolatedMoment A v ξ (coarseDerivative A b p) t

noncomputable def varianceJointCoordDeriv2 (A : K → B → ℝ) (v : ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ : B → (B → ℝ) → ℝ) (b : B) (ξ : B → ℝ) (p : MvPolynomial K ℝ) (t : ℝ) : ℝ :=
  let D := coarseDerivative A b
  F₂ b ξ*varianceInterpolatedMoment A v ξ p t +
    2*F₁ b ξ*Real.sqrt t*varianceInterpolatedMoment A v ξ (D p) t +
    F ξ*(Real.sqrt t)^2*varianceInterpolatedMoment A v ξ (D (D p)) t

noncomputable def varianceJointCoordDeriv3 (A : K → B → ℝ) (v : ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ F₃ : B → (B → ℝ) → ℝ) (b : B) (ξ : B → ℝ) (p : MvPolynomial K ℝ) (t : ℝ) : ℝ :=
  let D := coarseDerivative A b
  F₃ b ξ*varianceInterpolatedMoment A v ξ p t +
    3*F₂ b ξ*Real.sqrt t*varianceInterpolatedMoment A v ξ (D p) t +
    3*F₁ b ξ*(Real.sqrt t)^2*varianceInterpolatedMoment A v ξ (D (D p)) t +
    F ξ*(Real.sqrt t)^3*varianceInterpolatedMoment A v ξ (D (D (D p))) t

theorem hasDerivAt_varianceJointCoord (A : K → B → ℝ) (v : ℝ) (F : (B → ℝ) → ℝ)
    (F₁ : B → (B → ℝ) → ℝ) (ξ : B → ℝ) (b : B) (p : MvPolynomial K ℝ) (t s : ℝ)
    (hF : HasDerivAt (fun u => F (Function.update ξ b u)) (F₁ b (Function.update ξ b s)) s) :
    HasDerivAt (fun u => F (Function.update ξ b u)*varianceInterpolatedMoment A v (Function.update ξ b u) p t)
      (varianceJointCoordDeriv1 A v F F₁ b (Function.update ξ b s) p t) s := by
  refine (hF.mul (hasDerivAt_varianceInterpolatedMoment_update A v ξ b p t s)).congr_deriv ?_
  unfold varianceJointCoordDeriv1
  ring

theorem hasDerivAt_varianceJointCoordDeriv1 (A : K → B → ℝ) (v : ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ : B → (B → ℝ) → ℝ) (ξ : B → ℝ) (b : B) (p : MvPolynomial K ℝ) (t s : ℝ)
    (hF : HasDerivAt (fun u => F (Function.update ξ b u)) (F₁ b (Function.update ξ b s)) s)
    (hF₁ : HasDerivAt (fun u => F₁ b (Function.update ξ b u)) (F₂ b (Function.update ξ b s)) s) :
    HasDerivAt (fun u => varianceJointCoordDeriv1 A v F F₁ b (Function.update ξ b u) p t)
      (varianceJointCoordDeriv2 A v F F₁ F₂ b (Function.update ξ b s) p t) s := by
  have hG := hasDerivAt_varianceInterpolatedMoment_update A v ξ b p t s
  have hG₁ := hasDerivAt_varianceInterpolatedMoment_update A v ξ b (coarseDerivative A b p) t s
  unfold varianceJointCoordDeriv1 varianceJointCoordDeriv2
  refine ((hF₁.mul hG).add ((hF.mul_const (Real.sqrt t)).mul hG₁)).congr_deriv ?_
  ring

theorem hasDerivAt_varianceJointCoordDeriv2 (A : K → B → ℝ) (v : ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ F₃ : B → (B → ℝ) → ℝ) (ξ : B → ℝ) (b : B) (p : MvPolynomial K ℝ) (t s : ℝ)
    (hF : HasDerivAt (fun u => F (Function.update ξ b u)) (F₁ b (Function.update ξ b s)) s)
    (hF₁ : HasDerivAt (fun u => F₁ b (Function.update ξ b u)) (F₂ b (Function.update ξ b s)) s)
    (hF₂ : HasDerivAt (fun u => F₂ b (Function.update ξ b u)) (F₃ b (Function.update ξ b s)) s) :
    HasDerivAt (fun u => varianceJointCoordDeriv2 A v F F₁ F₂ b (Function.update ξ b u) p t)
      (varianceJointCoordDeriv3 A v F F₁ F₂ F₃ b (Function.update ξ b s) p t) s := by
  have hG := hasDerivAt_varianceInterpolatedMoment_update A v ξ b p t s
  have hG₁ := hasDerivAt_varianceInterpolatedMoment_update A v ξ b (coarseDerivative A b p) t s
  have hG₂ := hasDerivAt_varianceInterpolatedMoment_update A v ξ b (coarseDerivative A b (coarseDerivative A b p)) t s
  dsimp only [varianceJointCoordDeriv2,varianceJointCoordDeriv3]
  refine (((hF₂.mul hG).add (((hF₁.const_mul 2).mul_const (Real.sqrt t)).mul hG₁)).add
    ((hF.mul_const ((Real.sqrt t)^2)).mul hG₂)).congr_deriv ?_
  ring


end OrientedLines
