module

public import OrientedLines.Analysis.GaussianQuadratic
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.MeasureTheory.Integral.Pi

/-! # Gaussian polynomial integration by parts and interpolation -/

@[expose] public section

set_option maxHeartbeats 1000000

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem eval_monomial_prod (x : ι → ℝ) (d : ι →₀ ℕ) (c : ℝ) :
    eval x (monomial d c) = c * ∏ j, x j ^ d j := by
  rw [eval_monomial, Finsupp.prod_fintype]
  simp

omit [DecidableEq ι] in
theorem integrable_eval_gaussian_monomial (d : ι →₀ ℕ) (c : ℝ) :
    Integrable (fun x => eval x (monomial d c)) (standardGaussianLaw ι) := by
  simp_rw [eval_monomial_prod]
  exact (Integrable.fintype_prod (fun i => integrable_gaussian_pow 1 (d i))).const_mul c

omit [DecidableEq ι] in
theorem integral_eval_gaussian_monomial (d : ι →₀ ℕ) (c : ℝ) :
    (∫ x, eval x (monomial d c) ∂standardGaussianLaw ι) =
      c * ∏ j, ∫ t, t^(d j) ∂gaussianReal 0 1 := by
  simp_rw [eval_monomial_prod]
  rw [integral_const_mul,standardGaussianLaw]
  congr 1
  exact integral_fintype_prod_eq_prod (fun j (t : ℝ) => t^d j)

omit [DecidableEq ι] in
theorem integrable_eval_gaussian_poly (p : MvPolynomial ι ℝ) :
    Integrable (fun x => eval x p) (standardGaussianLaw ι) := by
  rw [p.as_sum]
  simp_rw [map_sum]
  exact integrable_finsetSum _ fun d _ => integrable_eval_gaussian_monomial d _

private theorem integral_eval_gaussian_monomial_ibp (i : ι) (d : ι →₀ ℕ) (c : ℝ) :
    (∫ x, eval x (X i * monomial d c) ∂standardGaussianLaw ι) =
      ∫ x, eval x (pderiv i (monomial d c)) ∂standardGaussianLaw ι := by
  rw [X,monomial_mul,one_mul,pderiv_monomial]
  rw [integral_eval_gaussian_monomial,integral_eval_gaussian_monomial]
  let J := fun (n : ℕ) => ∫ t : ℝ, t^n ∂gaussianReal 0 1
  change c * (∏ j, J (((Finsupp.single i 1+d : ι →₀ ℕ)) j)) =
    c * (d i : ℝ) * (∏ j, J (((d-Finsupp.single i 1 : ι →₀ ℕ)) j))
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hprod : (∏ j ∈ Finset.univ.erase i, J (((Finsupp.single i 1+d : ι →₀ ℕ)) j)) =
      ∏ j ∈ Finset.univ.erase i, J (((d-Finsupp.single i 1 : ι →₀ ℕ)) j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji := Finset.ne_of_mem_erase hj
    simp [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_of_ne hji]
  rw [hprod]
  simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same]
  have hJ : J (1+d i) = (d i : ℝ)*J (d i-1) := by
    cases h : d i with
    | zero => simp [J]
    | succ n =>
      rw [show 1+(n+1)=n+2 by omega]
      dsimp [J]
      rw [integral_gaussian_pow_succ_succ]
      simp [Nat.cast_succ]
  rw [hJ]
  ring

/-- Coordinatewise integration by parts on a finite product of standard Gaussian laws. -/
theorem integral_eval_gaussian_poly_ibp (i : ι) (p : MvPolynomial ι ℝ) :
    (∫ x, x i * eval x p ∂standardGaussianLaw ι) =
      ∫ x, eval x (pderiv i p) ∂standardGaussianLaw ι := by
  have hl : (fun x : ι → ℝ => x i * eval x p) = fun x => eval x (X i * p) := by
    funext x
    simp
  rw [hl]
  nth_rw 1 2 [p.as_sum]
  simp_rw [Finset.mul_sum, map_sum]
  rw [integral_finsetSum _ (fun d _ => integrable_eval_gaussian_poly _),
    integral_finsetSum _ (fun d _ => integrable_eval_gaussian_poly _)]
  exact Finset.sum_congr rfl fun d _ => integral_eval_gaussian_monomial_ibp i d _
end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A polynomial after affine substitution of its variables. -/
noncomputable def gaussianAffineSubst (A : κ → ι → ℝ) (u : κ → ℝ)
    (p : MvPolynomial κ ℝ) : MvPolynomial ι ℝ :=
  aeval (fun j => C (u j) + ∑ k, C (A j k) * X k) p

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem eval_gaussianAffineSubst (A : κ → ι → ℝ) (u : κ → ℝ)
    (p : MvPolynomial κ ℝ) (x : ι → ℝ) :
    eval x (gaussianAffineSubst A u p) = eval (fun j => u j + ∑ k, A j k * x k) p := by
  unfold gaussianAffineSubst
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp => simp [hp]

theorem pderiv_gaussianAffineSubst (A : κ → ι → ℝ) (u : κ → ℝ)
    (p : MvPolynomial κ ℝ) (i : ι) :
    pderiv i (gaussianAffineSubst A u p) =
      ∑ j, C (A j i) * gaussianAffineSubst A u (pderiv j p) := by
  unfold gaussianAffineSubst
  let f : κ → MvPolynomial ι ℝ := fun j => C (u j) + ∑ k, C (A j k) * X k
  change pderiv i (aeval f p) = ∑ j, C (A j i) * aeval f (pderiv j p)
  have hf (j : κ) : pderiv i (f j) = C (A j i) := by
    dsimp [f]
    simp only [map_add,pderiv_C,zero_add,map_sum,pderiv_C_mul,pderiv_X]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq,mul_add,Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [map_mul,aeval_X,pderiv_mul,hp,hf,map_add,mul_add,Finset.sum_add_distrib]
    have hh : (∑ j, C (A j i) * (aeval f p * aeval f (pderiv j (X k : MvPolynomial κ ℝ)))) = C (A k i) * aeval f p := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        rw [pderiv_X_of_ne (Ne.symm hj)]
        simp
      · simp
    rw [hh]
    rw [Finset.sum_mul]
    rw [mul_comm (aeval f p) (C (A k i))]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Integration by parts for a polynomial in an affine Gaussian vector. The row
products are the covariance coefficients, with no invertibility assumption. -/
theorem integral_gaussian_affine_poly_ibp
    (A : κ → ι → ℝ) (u : κ → ℝ) (p : MvPolynomial κ ℝ) (i : ι) :
    (∫ x, x i * eval (fun j => u j + ∑ k, A j k * x k) p ∂standardGaussianLaw ι) =
      ∑ j, A j i * ∫ x, eval (fun j => u j + ∑ k, A j k * x k) (pderiv j p)
        ∂standardGaussianLaw ι := by
  simp_rw [← eval_gaussianAffineSubst]
  rw [integral_eval_gaussian_poly_ibp,pderiv_gaussianAffineSubst]
  simp_rw [map_sum,map_mul,eval_C]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro j _
    exact (integrable_eval_gaussian_poly _).const_mul _

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem integrable_gaussian_affine_poly (A : κ → ι → ℝ) (u : κ → ℝ)
    (p : MvPolynomial κ ℝ) :
    Integrable (fun x => eval (fun j => u j + ∑ k, A j k * x k) p) (standardGaussianLaw ι) := by
  simp_rw [← eval_gaussianAffineSubst]
  exact integrable_eval_gaussian_poly _

theorem integral_gaussian_linear_poly_ibp
    (A : κ → ι → ℝ) (u : κ → ℝ) (p : MvPolynomial κ ℝ) (z : ι → ℝ) :
    (∫ x, (∑ i, z i*x i) * eval (fun j => u j + ∑ k, A j k*x k) p ∂standardGaussianLaw ι) =
      ∑ j, (∑ i, z i*A j i) * ∫ x, eval (fun j => u j + ∑ k, A j k*x k) (pderiv j p)
        ∂standardGaussianLaw ι := by
  have h (i : ι) : Integrable (fun x => z i * (x i * eval (fun j => u j+∑ k, A j k*x k) p))
      (standardGaussianLaw ι) := by
    simp_rw [← eval_gaussianAffineSubst]
    convert (integrable_eval_gaussian_poly (X i * gaussianAffineSubst A u p)).const_mul (z i) using 1
    funext x
    simp [map_mul]
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun i _ => h i)]
  simp_rw [integral_const_mul,integral_gaussian_affine_poly_ibp,Finset.mul_sum]
  rw [Finset.sum_comm]

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Chain rule for a multivariate polynomial along a differentiable path. -/
theorem hasDerivAt_mvPolynomial_eval (p : MvPolynomial κ ℝ)
    (v : κ → ℝ → ℝ) (w : κ → ℝ) (t : ℝ)
    (hv : ∀ j, HasDerivAt (v j) (w j) t) :
    HasDerivAt (fun s => eval (fun j => v j s) p)
      (∑ j, w j * eval (fun k => v k t) (pderiv j p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (hasDerivAt_const t a)
  | add p q hp hq =>
    simp only [map_add,mul_add,Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul,eval_X]
    refine (hp.mul (hv j)).congr_deriv ?_
    simp only [pderiv_mul,map_add,map_mul,eval_X,mul_add,Finset.sum_add_distrib]
    rw [Finset.sum_mul]
    have hs : (∑ k, w k * (eval (fun k => v k t) p * eval (fun k => v k t) (pderiv k (X j : MvPolynomial κ ℝ)))) =
        eval (fun k => v k t) p * w j := by
      rw [Finset.sum_eq_single j]
      · simp
        ring
      · intro k _ hk
        rw [pderiv_X_of_ne (Ne.symm hk)]
        simp
      · simp
    rw [hs]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem eval_monomial_sum_split (v : κ → ℝ) (x : ι → ℝ) (d : κ ⊕ ι →₀ ℕ) (c : ℝ) :
    eval (Sum.elim v x) (monomial d c) =
      (c * ∏ j : κ, v j ^ d (.inl j)) * ∏ i : ι, x i ^ d (.inr i) := by
  rw [eval_monomial_prod, Fintype.prod_sum_type]
  simp [mul_assoc]

omit [DecidableEq ι] [DecidableEq κ] in
theorem integrable_eval_gaussian_split (p : MvPolynomial (κ ⊕ ι) ℝ) (v : κ → ℝ) :
    Integrable (fun x => eval (Sum.elim v x) p) (standardGaussianLaw ι) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    simp_rw [eval_monomial_sum_split]
    exact (Integrable.fintype_prod (fun i => integrable_gaussian_pow 1 (d (.inr i)))).const_mul _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq

omit [DecidableEq ι] [DecidableEq κ] in
private theorem integrable_eval_gaussian_split_deriv (p : MvPolynomial (κ ⊕ ι) ℝ)
    (v w : κ → ℝ) :
    Integrable (fun x : ι → ℝ => ∑ j : κ, w j * eval (Sum.elim v x) (pderiv (Sum.inl j : κ ⊕ ι) p)) (standardGaussianLaw ι) := by
  apply integrable_finsetSum
  intro j hj
  exact (integrable_eval_gaussian_split (pderiv (Sum.inl j : κ ⊕ ι) p) v).const_mul (w j)

/-- Differentiation under the Gaussian integral for a polynomial with differentiable real parameters.
The proof expands a finite polynomial and needs no unproved interchange of limits. -/
theorem hasDerivAt_integral_eval_gaussian_split (p : MvPolynomial (κ ⊕ ι) ℝ)
    (v : κ → ℝ → ℝ) (w : κ → ℝ) (t : ℝ)
    (hv : ∀ j, HasDerivAt (v j) (w j) t) :
    HasDerivAt (fun s => ∫ x, eval (Sum.elim (fun j => v j s) x) p ∂standardGaussianLaw ι)
      (∫ x, ∑ j, w j * eval (Sum.elim (fun k => v k t) x) (pderiv (.inl j) p) ∂standardGaussianLaw ι) t := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    let g : ℝ → ℝ := fun s => c * ∏ j : κ, v j s ^ d (.inl j)
    let h : (ι → ℝ) → ℝ := fun x => ∏ i : ι, x i ^ d (.inr i)
    have hg : DifferentiableAt ℝ g t := by
      dsimp [g]
      exact (differentiableAt_const c).mul (DifferentiableAt.fun_finsetProd (fun j _ => (hv j).differentiableAt.pow _))
    have hval (s : ℝ) (x : ι → ℝ) :
        eval (Sum.elim (fun j => v j s) x) (monomial d c) = g s * h x :=
      eval_monomial_sum_split _ _ _ _
    have hder (x : ι → ℝ) :
        (∑ j, w j * eval (Sum.elim (fun k => v k t) x) (pderiv (.inl j) (monomial d c))) =
          deriv g t * h x := by
      have hpath (j : κ ⊕ ι) : HasDerivAt (fun s => Sum.elim (fun k => v k s) x j)
          (Sum.elim w (fun _ => 0) j) t := by
        cases j with
        | inl j => exact hv j
        | inr j => exact hasDerivAt_const t (x j)
      have hp := hasDerivAt_mvPolynomial_eval (monomial d c) _ _ t hpath
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero] at hp
      have hh := hg.hasDerivAt.mul_const (h x)
      have hf : (fun s => eval (Sum.elim (fun j => v j s) x) (monomial d c)) = fun s => g s * h x := funext fun s => hval s x
      rw [hf] at hp
      exact hp.unique hh
    simp_rw [hval,hder,integral_const_mul]
    exact hg.hasDerivAt.mul_const _
  | add p q hp hq =>
    have he (s : ℝ) : (∫ x, eval (Sum.elim (fun j => v j s) x) (p+q) ∂standardGaussianLaw ι) =
        (∫ x, eval (Sum.elim (fun j => v j s) x) p ∂standardGaussianLaw ι) +
        ∫ x, eval (Sum.elim (fun j => v j s) x) q ∂standardGaussianLaw ι := by
      simp only [map_add]
      exact integral_add (integrable_eval_gaussian_split _ _) (integrable_eval_gaussian_split _ _)
    simp_rw [he,map_add,mul_add,Finset.sum_add_distrib]
    rw [integral_add (integrable_eval_gaussian_split_deriv _ _ _) (integrable_eval_gaussian_split_deriv _ _ _)]
    exact hp.add hq

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem continuous_integral_eval_gaussian_split (p : MvPolynomial (κ ⊕ ι) ℝ)
    (v : κ → ℝ → ℝ) (hv : ∀ j, Continuous (v j)) :
    Continuous (fun s => ∫ x, eval (Sum.elim (fun j => v j s) x) p ∂standardGaussianLaw ι) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    simp_rw [eval_monomial_sum_split,integral_const_mul]
    exact (continuous_const.mul (continuous_finsetProd _ fun j _ => (hv j).pow _)).mul continuous_const
  | add p q hp hq =>
    have he (s : ℝ) : (∫ x, eval (Sum.elim (fun j => v j s) x) (p+q) ∂standardGaussianLaw ι) =
        (∫ x, eval (Sum.elim (fun j => v j s) x) p ∂standardGaussianLaw ι) +
        ∫ x, eval (Sum.elim (fun j => v j s) x) q ∂standardGaussianLaw ι := by
      simp only [map_add]
      exact integral_add (integrable_eval_gaussian_split _ _) (integrable_eval_gaussian_split _ _)
    simp_rw [he]
    exact hp.add hq

/-- The polynomial used when both a deterministic vector and a Gaussian vector are rescaled. -/
noncomputable def gaussianInterpolationPoly (A : κ → ι → ℝ) (z : κ → ℝ)
    (p : MvPolynomial κ ℝ) : MvPolynomial (Bool ⊕ ι) ℝ :=
  aeval (fun j => C (z j)*X (.inl false) + X (.inl true)*∑ i, C (A j i)*X (.inr i)) p

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem eval_gaussianInterpolationPoly (A : κ → ι → ℝ) (z : κ → ℝ)
    (p : MvPolynomial κ ℝ) (r s : ℝ) (x : ι → ℝ) :
    eval (Sum.elim (fun b : Bool => if b then s else r) x) (gaussianInterpolationPoly A z p) =
      eval (fun j => r*z j + s*∑ i, A j i*x i) p := by
  unfold gaussianInterpolationPoly
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp => simp [hp,mul_comm (z j) r]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem continuous_gaussianInterpolation (A : κ → ι → ℝ) (z : κ → ℝ)
    (p : MvPolynomial κ ℝ) (r s : ℝ → ℝ) (hr : Continuous r) (hs : Continuous s) :
    Continuous (fun t => ∫ x, eval (fun j => r t*z j + s t*∑ i, A j i*x i) p ∂standardGaussianLaw ι) := by
  let v : Bool → ℝ → ℝ := fun b => if b then s else r
  have hv (b : Bool) : Continuous (v b) := by cases b <;> assumption
  have h := continuous_integral_eval_gaussian_split (gaussianInterpolationPoly A z p) v hv
  have he (q : ℝ) (x : ι → ℝ) :
      eval (Sum.elim (fun b => v b q) x) (gaussianInterpolationPoly A z p) =
        eval (fun j => r q*z j+s q*∑ i, A j i*x i) p :=
    by
      have hvq : (fun b => v b q) = (fun b : Bool => if b then s q else r q) := by
        funext b; cases b <;> rfl
      rw [hvq]
      exact eval_gaussianInterpolationPoly A z p (r q) (s q) x
  simp_rw [he] at h
  exact h

theorem hasDerivAt_gaussianInterpolation (A : κ → ι → ℝ) (z : κ → ℝ)
    (p : MvPolynomial κ ℝ) (r s : ℝ → ℝ) (r' s' t : ℝ)
    (hr : HasDerivAt r r' t) (hs : HasDerivAt s s' t) :
    HasDerivAt (fun t => ∫ x, eval (fun j => r t*z j+s t*∑ i, A j i*x i) p ∂standardGaussianLaw ι)
      (∫ x, ∑ j, (r'*z j+s'*∑ i, A j i*x i) *
        eval (fun k => r t*z k+s t*∑ i, A k i*x i) (pderiv j p) ∂standardGaussianLaw ι) t := by
  let P := gaussianInterpolationPoly A z p
  let v : Bool → ℝ → ℝ := fun b => if b then s else r
  let w : Bool → ℝ := fun b => if b then s' else r'
  have hv (b : Bool) : HasDerivAt (v b) (w b) t := by cases b <;> assumption
  have he (q : ℝ) (x : ι → ℝ) :
      eval (Sum.elim (fun b => v b q) x) P = eval (fun j => r q*z j+s q*∑ i, A j i*x i) p :=
    by
      have hvq : (fun b => v b q) = (fun b : Bool => if b then s q else r q) := by
        funext b; cases b <;> rfl
      rw [hvq]
      exact eval_gaussianInterpolationPoly A z p (r q) (s q) x
  have hd (x : ι → ℝ) : (∑ b, w b * eval (Sum.elim (fun k => v k t) x) (pderiv (.inl b) P)) =
      ∑ j, (r'*z j+s'*∑ i, A j i*x i) * eval (fun k => r t*z k+s t*∑ i, A k i*x i) (pderiv j p) := by
    have hpath (b : Bool ⊕ ι) : HasDerivAt (fun q => Sum.elim (fun k => v k q) x b)
        (Sum.elim w (fun _ => 0) b) t := by
      cases b with
      | inl b => exact hv b
      | inr i => exact hasDerivAt_const t (x i)
    have hp := hasDerivAt_mvPolynomial_eval P _ _ t hpath
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero] at hp
    have hh (j : κ) : HasDerivAt (fun q => r q*z j+s q*∑ i, A j i*x i)
        (r'*z j+s'*∑ i, A j i*x i) t := (hr.mul_const _).add (hs.mul_const _)
    have hq := hasDerivAt_mvPolynomial_eval p _ _ t hh
    simp_rw [he] at hp
    exact hp.unique hq
  have h := hasDerivAt_integral_eval_gaussian_split P v w t hv
  simp_rw [he,hd] at h
  exact h

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem integrable_gaussian_linear_mul_poly (A : κ → ι → ℝ) (u : κ → ℝ)
    (p : MvPolynomial κ ℝ) (z : ι → ℝ) :
    Integrable (fun x => (∑ i, z i*x i)*eval (fun j => u j + ∑ k, A j k*x k) p)
      (standardGaussianLaw ι) := by
  simp_rw [← eval_gaussianAffineSubst]
  let q : MvPolynomial ι ℝ := ∑ i, C (z i)*X i
  have h (x : ι → ℝ) : (∑ i, z i*x i)*eval x (gaussianAffineSubst A u p) =
      eval x (q*gaussianAffineSubst A u p) := by simp [q]
  simp_rw [h]
  exact integrable_eval_gaussian_poly _

/-- The Gaussian part of the interpolation derivative, including the exact covariance
matrix coefficients. -/
theorem hasDerivAt_gaussianInterpolation_cov (A : κ → ι → ℝ) (z : κ → ℝ)
    (p : MvPolynomial κ ℝ) (r s : ℝ → ℝ) (r' s' t : ℝ)
    (hr : HasDerivAt r r' t) (hs : HasDerivAt s s' t) :
    let H := fun k (x : ι → ℝ) => r t*z k + s t*∑ i, A k i*x i
    HasDerivAt (fun q => ∫ x, eval (fun j => r q*z j+s q*∑ i, A j i*x i) p ∂standardGaussianLaw ι)
      (r'*(∑ j, z j*∫ x, eval (fun k => H k x) (pderiv j p) ∂standardGaussianLaw ι) +
       s'*s t*(∑ j, ∑ k, (∑ i, A j i*A k i)*∫ x, eval (fun l => H l x) (pderiv k (pderiv j p)) ∂standardGaussianLaw ι)) t := by
  dsimp only
  let B : κ → ι → ℝ := fun j i => s t*A j i
  let u : κ → ℝ := fun j => r t*z j
  let V : (ι → ℝ) → κ → ℝ := fun x j => u j+∑ i, B j i*x i
  have he (x : ι → ℝ) (j : κ) : r t*z j+s t*∑ i, A j i*x i = V x j := by
    simp only [V,u,B,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  refine (hasDerivAt_gaussianInterpolation A z p r s r' s' t hr hs).congr_deriv ?_
  simp_rw [he]
  have h1 (j : κ) : Integrable (fun x => r'*z j*eval (V x) (pderiv j p)) (standardGaussianLaw ι) :=
    (integrable_gaussian_affine_poly B u _).const_mul _
  have h2 (j : κ) : Integrable (fun x => s' *((∑ i, A j i*x i)*eval (V x) (pderiv j p))) (standardGaussianLaw ι) :=
    (integrable_gaussian_linear_mul_poly B u _ (A j)).const_mul _
  simp_rw [add_mul,mul_assoc s']
  simp_rw [Finset.sum_add_distrib]
  rw [integral_add (integrable_finsetSum _ (fun j _ => h1 j)) (integrable_finsetSum _ (fun j _ => h2 j))]
  rw [integral_finsetSum _ (fun j _ => h1 j),integral_finsetSum _ (fun j _ => h2 j)]
  simp_rw [integral_const_mul]
  simp_rw [show ∀ j : κ, (∫ x, (∑ i, A j i*x i)*eval (V x) (pderiv j p) ∂standardGaussianLaw ι) =
      ∑ k, (∑ i, A j i*B k i)*∫ x, eval (V x) (pderiv k (pderiv j p)) ∂standardGaussianLaw ι
    from fun j => integral_gaussian_linear_poly_ibp B u (pderiv j p) (A j)]
  have hcov (j k : κ) : (∑ i, A j i*B k i) = s t*(∑ i, A j i*A k i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp [B]; ring
  simp_rw [hcov]
  simp_rw [Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    have hc : (∑ i, s t*A j i*A k i) = s t*(∑ i, A j i*A k i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    ring_nf
    rw [hc]
    ring

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Differentiation of the actual square-root interpolation, with the Gaussian term
already integrated by parts. -/
theorem hasDerivAt_gaussianSqrtInterpolation (A : κ → ι → ℝ) (z : κ → ℝ)
    (p : MvPolynomial κ ℝ) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    let V := fun (q : ℝ) (x : ι → ℝ) j => Real.sqrt q * z j + Real.sqrt (1-q)*∑ i, A j i*x i
    HasDerivAt (fun q => ∫ x, eval (V q x) p ∂standardGaussianLaw ι)
      ((1/(2*Real.sqrt t))*(∑ j, z j*∫ x, eval (V t x) (pderiv j p) ∂standardGaussianLaw ι) -
       (1/2)*(∑ j, ∑ k, (∑ i, A j i*A k i)*∫ x, eval (V t x) (pderiv k (pderiv j p)) ∂standardGaussianLaw ι)) t := by
  dsimp only
  have h0 : 1-t ≠ 0 := by linarith
  have hr := Real.hasDerivAt_sqrt ht.ne'
  have hs : HasDerivAt (fun q : ℝ => Real.sqrt (1-q)) (-1/(2*Real.sqrt (1-t))) t := by
    have hs₀ : HasDerivAt (fun q : ℝ => 1-q) (-1) t := by
      change HasDerivAt ((fun _ : ℝ => 1) - id) (-1) t
      simpa only [zero_sub] using (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
    exact hs₀.sqrt h0
  have h := hasDerivAt_gaussianInterpolation_cov A z p Real.sqrt (fun q => Real.sqrt (1-q)) _ _ t hr hs
  refine h.congr_deriv ?_
  dsimp only
  have hsqrt : Real.sqrt (1-t) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  rw [show -1/(2*Real.sqrt (1-t))*Real.sqrt (1-t) = -(1/2) by field_simp]
  ring

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Derivative of an affine Gaussian polynomial integral with arbitrary differentiable mean. -/
theorem hasDerivAt_integral_gaussian_affine (A : κ → ι → ℝ)
    (p : MvPolynomial κ ℝ) (u : κ → ℝ → ℝ) (w : κ → ℝ) (t : ℝ)
    (hu : ∀ j, HasDerivAt (u j) (w j) t) :
    HasDerivAt (fun s => ∫ x, eval (fun j => u j s+∑ i, A j i*x i) p ∂standardGaussianLaw ι)
      (∑ j, w j*∫ x, eval (fun k => u k t+∑ i, A k i*x i) (pderiv j p)
        ∂standardGaussianLaw ι) t := by
  let f : κ → MvPolynomial (κ ⊕ ι) ℝ := fun j => X (.inl j)+∑ i, C (A j i)*X (.inr i)
  have he (p : MvPolynomial κ ℝ) (s : ℝ) (x : ι → ℝ) :
      eval (Sum.elim (fun j => u j s) x) (aeval f p) = eval (fun j => u j s+∑ i, A j i*x i) p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp,hq]
    | mul_X p j hp => simp [hp,f]
  let P := aeval f p
  have hd (x : ι → ℝ) : (∑ j : κ, w j*eval (Sum.elim (fun k => u k t) x) (pderiv (.inl j) P)) =
      ∑ j, w j*eval (fun k => u k t+∑ i, A k i*x i) (pderiv j p) := by
    have hpath (b : κ ⊕ ι) : HasDerivAt (fun s => Sum.elim (fun k => u k s) x b)
        (Sum.elim w (fun _ => 0) b) t := by
      cases b with
      | inl j => exact hu j
      | inr i => exact hasDerivAt_const t (x i)
    have hP := hasDerivAt_mvPolynomial_eval P _ _ t hpath
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero] at hP
    have hpath' (j : κ) : HasDerivAt (fun s => u j s+∑ i, A j i*x i) (w j) t :=
      (hu j).add_const _
    have hp := hasDerivAt_mvPolynomial_eval p _ _ t hpath'
    have hfun : (fun s => eval (Sum.elim (fun j => u j s) x) P) =
        fun s => eval (fun j => u j s+∑ i, A j i*x i) p := funext fun s => he p s x
    rw [hfun] at hP
    exact hP.unique hp
  have h := hasDerivAt_integral_eval_gaussian_split P u w t hu
  have he' (s : ℝ) (x : ι → ℝ) :
      eval (Sum.elim (fun j => u j s) x) P = eval (fun j => u j s+∑ i, A j i*x i) p := he p s x
  simp_rw [he',hd] at h
  rw [integral_finsetSum _ (fun j _ => (integrable_gaussian_affine_poly A (fun k => u k t) (pderiv j p)).const_mul (w j))] at h
  simp_rw [integral_const_mul] at h
  exact h

end OrientedLines
