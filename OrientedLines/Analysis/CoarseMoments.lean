module

public import OrientedLines.Analysis.JointInterpolation
public import OrientedLines.Analysis.SubgaussianMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.Order.Chebyshev

/-! # Coarse polynomial moments in the joint comparison -/

@[expose] public section

namespace OrientedLines
open Finset
variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The normalized average of a constant over all sign arrays. -/
theorem signAverage_const (c : ℝ) : signAverage (fun _ : B → Bool => c) = c := by
  simp [signAverage,mul_comm]

/-- Factorization of the exponential moment of an arbitrary finite linear combination
of independent signs. -/
theorem signAverage_exp_sum (S : Finset B) (a : B → ℝ) :
    signAverage (fun e => Real.exp (∑ b∈S,a b*signValue (e b))) =
      ∏ b∈S, Real.cosh (a b) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [signAverage_const]
  | @insert b S hb ih =>
    rw [Finset.prod_insert hb]
    rw [← signAverage_replace b]
    have he (e : B → Bool) (v : Bool) :
        (∑ c∈S,a c*signValue (Function.update e b v c)) =
        ∑ c∈S,a c*signValue (e c) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Function.update_of_ne (by exact ne_of_mem_of_not_mem hc hb)]
    have hfun (e : B → Bool) :
        (Real.exp (∑ c∈insert b S,a c*signValue (Function.update e b true c))+
         Real.exp (∑ c∈insert b S,a c*signValue (Function.update e b false c)))/2 =
          Real.cosh (a b)*Real.exp (∑ c∈S,a c*signValue (e c)) := by
      rw [Finset.sum_insert hb,Finset.sum_insert hb,he,he]
      simp only [Function.update_self,signValue,if_true,if_false,
        Bool.false_eq_true,mul_one,mul_neg,Real.exp_add,Real.cosh_eq]
      ring
    simp_rw [hfun]
    rw [signAverage_const_mul,ih]

/-- Sub-Gaussian exponential moment bound in the finite-sign normalization of
Proposition 3.1. -/
theorem signAverage_exp_sum_le (S : Finset B) (a : B → ℝ) (t : ℝ) :
    signAverage (fun e => Real.exp (t*(∑ b∈S,a b*signValue (e b)))) ≤
      Real.exp ((∑ b∈S,(a b)^2)*t^2/2) := by
  have he (e : B → Bool) : t*(∑ b∈S,a b*signValue (e b)) =
      ∑ b∈S,(t*a b)*signValue (e b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [he,signAverage_exp_sum]
  calc
    _ ≤ ∏ b∈S, Real.exp ((t*a b)^2/2) :=
      Finset.prod_le_prod (fun _ _ => by rw [Real.cosh_eq]; positivity) (fun _ _ => Real.cosh_le_exp_half_sq _)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp_rw [mul_pow]
      rw [← Finset.sum_div,← Finset.mul_sum]
      ring
/-- All absolute moments of a normalized finite sign form, uniformly in the
number of signs. -/
theorem signAverage_abs_sum_pow_le (S : Finset B) (a : B → ℝ)
    (h : (∑ b∈S,(a b)^2) ≤ 1) (k : ℕ) :
    signAverage (fun e => |∑ b∈S,a b*signValue (e b)|^k) ≤
      2*Real.exp (1/2)*(k.factorial:ℝ) := by
  let X := fun e : B → Bool => ∑ b∈S,a b*signValue (e b)
  have hfact : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  change signAverage (fun e => |X e|^k) ≤ _
  have hpt (x : ℝ) : |x|^k ≤ (k.factorial:ℝ)*(Real.exp x+Real.exp (-x)) := by
    have h₁ := (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k)
    refine h₁.trans ?_
    have h₂ : Real.exp |x| ≤ Real.exp x+Real.exp (-x) := by
      by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [abs_of_neg (lt_of_not_ge hx)]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    rw [mul_comm (Real.exp |x|)]
    exact mul_le_mul_of_nonneg_left h₂ hfact.le
  refine (signAverage_mono fun e => hpt (X e)).trans ?_
  rw [signAverage_const_mul,signAverage_add]
  have hpos := signAverage_exp_sum_le S a 1
  have hneg := signAverage_exp_sum_le S a (-1)
  simp only [one_mul,one_pow, mul_one] at hpos
  norm_num at hneg
  have hh : Real.exp ((∑ b∈S,(a b)^2)/2) ≤ Real.exp (1/2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpos' := hpos.trans hh
  have hneg' : signAverage (fun e => Real.exp (-X e)) ≤ Real.exp (1/2) := by
    simpa [X] using hneg.trans hh
  change signAverage (fun e => Real.exp (X e)) ≤ Real.exp (1/2) at hpos'
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hpos' hneg') hfact.le]

end OrientedLines
namespace OrientedLines
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {B : Type*} [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
/-- The normalized Gaussian rows have the same exponential moment bound as
the normalized Rademacher rows. -/
theorem hasSubgaussianMGF_gaussian_sum (a : B → ℝ) :
    HasSubgaussianMGF (fun x : B → ℝ => ∑ b, a b*x b)
      (∑ b, (‖a b‖₊)^2) (standardGaussianLaw B) := by
  have hi : iIndepFun (fun i (x : B → ℝ) => x i) (standardGaussianLaw B) :=
    iIndepFun_pi (X:=fun _ => id) (fun _ => aemeasurable_id)
  have hG : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) := by
    constructor
    · intro t
      exact integrable_exp_mul_gaussianReal t
    · intro t
      rw [mgf_id_gaussianReal]
      simp
  have hcoord (i : B) : HasSubgaussianMGF (fun x : B → ℝ => x i) 1 (standardGaussianLaw B) := by
    have h := measurePreserving_eval (μ := fun _ : B => gaussianReal 0 1) i
    have hG' : HasSubgaussianMGF id 1 ((standardGaussianLaw B).map (fun x : B → ℝ => x i)) := by
      exact h.map_eq.symm ▸ hG
    exact HasSubgaussianMGF.of_map h.measurable.aemeasurable hG' 
  refine HasSubgaussianMGF.sum_of_iIndepFun ?_ ?_
  · exact hi.comp (fun b x => a b*x) fun _ => measurable_const.mul measurable_id
  · intro b hb
    have h := (hcoord b).const_mul (a b)
    have he : (⟨(a b)^2,sq_nonneg (a b)⟩ : ℝ≥0)*1 = ‖a b‖₊^2 := by
      rw [mul_one]
      apply NNReal.eq
      change (a b)^2 = ((‖a b‖₊^2:ℝ≥0):ℝ)
      rw [NNReal.coe_pow,coe_nnnorm,Real.norm_eq_abs,sq_abs]
    exact he ▸ h

omit [DecidableEq B] in
/-- The absolute moments of every normalized Gaussian row, uniformly in
the number of independent standard normals. -/
theorem integral_abs_gaussian_sum_pow_le (a : B → ℝ) (h : (∑ b, (a b)^2) ≤ 1)
    (k : ℕ) :
    ∫ x : B → ℝ, |∑ b,a b*x b|^k ∂standardGaussianLaw B ≤
      2*Real.exp (1/2)*(k.factorial:ℝ) := by
  have hG := hasSubgaussianMGF_gaussian_sum a
  have h' := integral_abs_pow_le hG k (t := 1) (by norm_num)
  have he : ((∑ b, ‖a b‖₊^2 : ℝ≥0):ℝ) = ∑ b,(a b)^2 := by
    simp [Real.norm_eq_abs, sq_abs]
  rw [he] at h'
  norm_num at h'
  refine h'.trans ?_
  have hE := Real.exp_le_exp.mpr (show (∑ b,(a b)^2)/2 ≤ 1/2 by linarith)
  calc
    _ ≤ (k.factorial:ℝ)*(2*Real.exp (1/2)) := by gcongr
    _ = _ := by ring
end OrientedLines
namespace OrientedLines
open MvPolynomial Finset
variable {K : Type*} [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
/-- The absolute sum of coefficients controls a polynomial on any box of
radius at least one, with exponent equal to its total degree. -/
theorem abs_eval_le_coeffSum_mul_pow (p : MvPolynomial K ℝ) (x : K → ℝ)
    (M : ℝ) (hM : 1 ≤ M) (hx : ∀ j, |x j| ≤ M) :
    |eval x p| ≤ (∑ d ∈ p.support, |p.coeff d|)*M^p.totalDegree := by
  rw [eval_eq,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [abs_mul,Finset.abs_prod]
  simp only [abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∏ i ∈ d.support, M^(d i) :=
      Finset.prod_le_prod (fun _ _ => by positivity)
        (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hx i) _)
    _ = M^(d.sum fun _ e => e) := by rw [Finsupp.sum,Finset.prod_pow_eq_pow_sum]
    _ ≤ M^p.totalDegree := pow_le_pow_right₀ hM (le_totalDegree hd)

/-- Differentiation increases the coefficient sum by at most the total degree
and does not increase total degree. -/
theorem coeffSum_pderiv_le (p : MvPolynomial K ℝ) (i : K) :
    (∑ d ∈ (pderiv i p).support, |(pderiv i p).coeff d|) ≤
      p.totalDegree*(∑ d ∈ p.support, |p.coeff d|) ∧
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  let T := (pderiv i p).support
  let f := fun d : K →₀ ℕ => d + Finsupp.single i 1
  have hf : Function.Injective f := fun a b h => add_right_cancel h
  have hsub : T.image f ⊆ p.support := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hm
    simp only [T,MvPolynomial.mem_support_iff] at hd
    rw [coeff_pderiv] at hd
    exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hd)
  have hdeg (d : K →₀ ℕ) (hd : d ∈ T) : (∑ j, f d j) ≤ p.totalDegree := by
    have h := le_totalDegree (hsub (mem_image_of_mem f hd))
    simpa [Finsupp.sum_fintype] using h
  have hdi (d : K →₀ ℕ) (hd : d ∈ T) : d i + 1 ≤ p.totalDegree := by
    have hh := Finset.single_le_sum (f := fun j => f d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (by simpa [f] using hh.trans (hdeg d hd))
  constructor
  · change (∑ d∈T, |(pderiv i p).coeff d|) ≤ _
    calc
      _ ≤ ∑ d∈T, (p.totalDegree:ℝ)*|p.coeff (f d)| := by
        apply Finset.sum_le_sum
        intro d hd
        rw [coeff_pderiv,abs_mul,abs_of_nonneg (show 0 ≤ (d i:ℝ)+1 by positivity)]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdi d hd) (abs_nonneg _)
      _ = (p.totalDegree:ℝ)*(∑ d∈T.image f, |p.coeff d|) := by
        rw [Finset.mul_sum,Finset.sum_image]
        exact fun _ _ _ _ h => hf h
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)) (by positivity)
  · unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro d hd
    change d.sum (fun _ e => e) ≤ p.totalDegree
    rw [Finsupp.sum_fintype _ _ (by simp)]
    refine (Finset.sum_le_sum fun j _ => ?_).trans (hdeg d hd)
    exact Nat.le_add_right _ _

end OrientedLines

namespace OrientedLines
open Finset MvPolynomial MeasureTheory ProbabilityTheory
open scoped NNReal
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
/-- A positive constant plus a finite sum of nonnegative terms has a moment
bound with the number of terms, not the dimension of the original array. -/
theorem add_sum_pow_le {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (f : K → ℝ)
    (hc : 0 ≤ c) (hf : ∀ j, 0 ≤ f j) :
    (c+∑ j,f j)^n ≤ (Fintype.card K+1:ℝ)^(n-1)*(c^n+∑ j,(f j)^n) := by
  let g := fun o : Option K => Option.elim o c f
  have hg : ∀ o ∈ (Finset.univ : Finset (Option K)), 0 ≤ g o := by
    intro o ho
    cases o with
    | none => exact hc
    | some j => exact hf j
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := pow_sum_le_card_mul_sum_pow hg k
  simpa [g,Fintype.sum_option,Fintype.card_option,Nat.cast_add,Nat.succ_eq_add_one] using h

omit [DecidableEq B] [DecidableEq K] in
/-- The Gaussian factor used to control every coarse polynomial. -/
theorem integral_one_add_sum_abs_gaussian_pow_le
    (A : K → B → ℝ) (hA : ∀ j, ∑ b,(A j b)^2 ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    (∫ x, (1+∑ j,|∑ b,A j b*x b|)^n ∂standardGaussianLaw B) ≤
      (Fintype.card K+1:ℝ)^(n-1)*(1+(Fintype.card K:ℝ)*(2*Real.exp (1/2)*(n.factorial:ℝ))) := by
  let G := fun (j : K) (x : B → ℝ) => |∑ b,A j b*x b|
  let M := (Fintype.card K+1:ℝ)^(n-1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hG (j : K) : Integrable (fun x => (G j x)^n) (standardGaussianLaw B) := by
    have h := (integrable_gaussian_linear_pow (A j) n).norm
    simpa [G,Real.norm_eq_abs,abs_pow] using h
  have hsum : Integrable (fun x => ∑ j,(G j x)^n) (standardGaussianLaw B) :=
    integrable_finsetSum _ (fun j _ => hG j)
  change (∫ x, (1+∑ j,G j x)^n ∂standardGaussianLaw B) ≤ _
  have hp (x : B → ℝ) : (1+∑ j,G j x)^n ≤ M*(1+∑ j,(G j x)^n) := by
    simpa [M,one_pow] using add_sum_pow_le hn 1 (fun j => G j x) (by norm_num) (fun _ => abs_nonneg _)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
    (((integrable_const (1:ℝ)).add hsum).const_mul M) (Filter.Eventually.of_forall hp)).trans ?_
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hsum,integral_const,integral_finsetSum _ (fun j _ => hG j)]
  simp only [probReal_univ,smul_eq_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ hM
  apply add_le_add_right
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset K)) fun j _ =>
    integral_abs_gaussian_sum_pow_le (A j) (hA j) n
  simpa [G] using h

omit [Fintype K] [DecidableEq K] in
/-- Uniform bound for the coarse linear forms after replacing one sign. -/
theorem abs_coarseForms_update_le (A : K → B → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hA : ∀ j b, |A j b| ≤ η) (e : B → Bool) (b : B)
    (s : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1) (j : K) :
    |coarseForms A (Function.update (signArray e) b s) j| ≤
      |coarseForms A (signArray e) j|+2*η := by
  have hh : |signArray e b| = 1 := by
    unfold signArray signValue
    split <;> norm_num
  have h : coarseForms A (Function.update (signArray e) b s) j =
      coarseForms A (signArray e) j+A j b*(s-signArray e b) := by
    unfold coarseForms
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    simp only [Function.update_self]
    have he : (∑ c ∈ Finset.univ.erase b, A j c*Function.update (signArray e) b s c) =
        ∑ c ∈ Finset.univ.erase b,A j c*signArray e c := by
      exact Finset.sum_congr rfl fun c hc => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
    rw [he]
    ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  apply add_le_add_right
  have hdist : |s-signArray e b| ≤ 2 := by
    refine (abs_sub s (signArray e b)).trans ?_
    rw [hh]
    linarith only [abs_le.mpr hs]
  exact (mul_le_mul (hA j b) hdist (abs_nonneg _) hη).trans_eq (by ring)

end OrientedLines

namespace OrientedLines
open Finset MvPolynomial MeasureTheory ProbabilityTheory
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
/-- A uniform bound on the Gaussian-averaged coarse polynomial at any replacement
value, for every interpolation parameter in [0,1]. -/
theorem abs_interpolatedMoment_update_le
    (A : K → B → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hA : ∀ j b, |A j b| ≤ η) (hA₂ : ∀ j, ∑ b,(A j b)^2 ≤ 1)
    (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1 ≤ m) (hp : p.totalDegree ≤ m)
    (e : B → Bool) (b : B) (s t : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let D := 1+2*η+∑ j, |coarseForms A (signArray e) j|
    |interpolatedMoment A (Function.update (signArray e) b s) p t| ≤
      (∑ d∈p.support,|p.coeff d|)*D^m*
      ((Fintype.card K+1:ℝ)^(m-1)*(1+(Fintype.card K:ℝ)*(2*Real.exp (1/2)*(m.factorial:ℝ)))) := by
  dsimp only
  let D := 1+2*η+∑ j, |coarseForms A (signArray e) j|
  let G := fun (j : K) (x : B → ℝ) => |∑ b,A j b*x b|
  let a := ∑ d∈p.support,|p.coeff d|
  let M := (Fintype.card K+1:ℝ)^(m-1)
  have hD : 1 ≤ D := by dsimp [D]; linarith [Finset.sum_nonneg (s := (Finset.univ : Finset K)) (fun j _ => abs_nonneg (coarseForms A (signArray e) j))]
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let y := fun (x : B → ℝ) j => Real.sqrt t*coarseForms A (Function.update (signArray e) b s) j+
      Real.sqrt (1-t)*∑ b,A j b*x b
  have hy (x : B → ℝ) (j : K) : |y x j| ≤ D*(1+∑ j,G j x) := by
    have hS : 0 ≤ ∑ j,G j x := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hG : G j x ≤ ∑ k,G k x :=
      Finset.single_le_sum (f := fun k => G k x) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have hC : |coarseForms A (signArray e) j| ≤ ∑ j,|coarseForms A (signArray e) j| :=
      Finset.single_le_sum (f := fun k => |coarseForms A (signArray e) k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have ht₁ : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht.2
    have ht₂ : Real.sqrt (1-t) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show 1-t ≤ 1 by linarith [ht.1])
    dsimp only [y]
    calc
      _ ≤ |Real.sqrt t*coarseForms A (Function.update (signArray e) b s) j|+
          |Real.sqrt (1-t)*∑ b,A j b*x b| := abs_add_le _ _
      _ ≤ |coarseForms A (Function.update (signArray e) b s) j|+G j x := by
        rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
        dsimp [G]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ht₁) (mul_le_of_le_one_left (abs_nonneg _) ht₂)
      _ ≤ D+∑ k,G k x := by
        have hc := abs_coarseForms_update_le A η hη hA e b s hs j
        dsimp [D]
        linarith [hc,hG,hC]
      _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hD) hS]
  have hGint (j : K) : Integrable (fun x => (G j x)^m) (standardGaussianLaw B) := by
    simpa [G,Real.norm_eq_abs,abs_pow] using (integrable_gaussian_linear_pow (A j) m).norm
  have hsum : Integrable (fun x => ∑ j,(G j x)^m) (standardGaussianLaw B) :=
    integrable_finsetSum _ (fun j _ => hGint j)
  have hbnd (x : B → ℝ) : |eval (y x) p| ≤ a*D^m*M*(1+∑ j,(G j x)^m) := by
    have hS : 0 ≤ ∑ j,G j x := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : 1 ≤ D*(1+∑ j,G j x) := by nlinarith only [hD,hS,mul_nonneg (sub_nonneg.mpr hD) hS]
    calc
      _ ≤ a*(D*(1+∑ j,G j x))^p.totalDegree := abs_eval_le_coeffSum_mul_pow p _ _ h1 (hy x)
      _ ≤ a*(D*(1+∑ j,G j x))^m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hp) ha
      _ = a*D^m*(1+∑ j,G j x)^m := by rw [mul_pow,mul_assoc]
      _ ≤ _ := by
        rw [mul_assoc (a*D^m)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa [M,one_pow] using add_sum_pow_le hm 1 (fun j => G j x) (by norm_num) (fun _ => abs_nonneg _)
  change |∫ x, eval (y x) p ∂standardGaussianLaw B| ≤ _
  refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (((integrable_const (1:ℝ)).add hsum).const_mul (a*D^m*M))
    (Filter.Eventually.of_forall hbnd)).trans ?_)
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hsum,integral_const,integral_finsetSum _ (fun j _ => hGint j)]
  simp only [probReal_univ,smul_eq_mul,one_mul]
  change _ ≤ a*D^m*(M*(1+(Fintype.card K:ℝ)*(2*Real.exp (1/2)*(m.factorial:ℝ))))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  simpa [G] using (Finset.sum_le_sum (s := (Finset.univ : Finset K)) fun j _ =>
    integral_abs_gaussian_sum_pow_le (A j) (hA₂ j) m)

end OrientedLines

namespace OrientedLines
open MvPolynomial Finset
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
/-- Uniform moment bounds of the replacement envelope on the sign array. -/
theorem signAverage_coarse_envelope_pow_le
    (A : K → B → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hA : ∀ j, ∑ b,(A j b)^2 ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    signAverage (fun e => (1+2*η+∑ j,|coarseForms A (signArray e) j|)^n) ≤
      (Fintype.card K+1:ℝ)^(n-1)*
        ((1+2*η)^n+(Fintype.card K:ℝ)*(2*Real.exp (1/2)*(n.factorial:ℝ))) := by
  let M := (Fintype.card K+1:ℝ)^(n-1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine (signAverage_mono fun e => add_sum_pow_le hn (1+2*η)
    (fun j => |coarseForms A (signArray e) j|) (by positivity) (fun _ => abs_nonneg _)).trans ?_
  rw [signAverage_const_mul,signAverage_add,signAverage_const,signAverage_sum]
  apply mul_le_mul_of_nonneg_left _ hM
  apply add_le_add_right
  simpa [coarseForms,signArray] using (Finset.sum_le_sum (s := (Finset.univ : Finset K)) fun j _ =>
    signAverage_abs_sum_pow_le Finset.univ (A j) (hA j) n)

end OrientedLines

namespace OrientedLines
open Finset MvPolynomial
variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Every successive partial derivative has degree at most the original degree,
and the absolute coefficient sum grows by at most that degree per derivative. -/
theorem coeffSum_foldl_pderiv_le (p : MvPolynomial K ℝ) (js : List K)
    (m : ℕ) (hm : p.totalDegree ≤ m) :
    let q := js.foldl (fun p j => pderiv j p) p
    (∑ d∈q.support, |q.coeff d|) ≤ (m:ℝ)^js.length*(∑ d∈p.support,|p.coeff d|) ∧
    q.totalDegree ≤ m := by
  induction js generalizing p with
  | nil => simpa
  | cons j js ih =>
    dsimp only [List.foldl_cons,List.length_cons]
    have hb := coeffSum_pderiv_le p j
    have h := ih (pderiv j p) (hb.2.trans hm)
    dsimp only at h
    refine ⟨h.1.trans ?_, h.2⟩
    have hc : (∑ d∈(pderiv j p).support,|(pderiv j p).coeff d|) ≤
        (m:ℝ)*(∑ d∈p.support,|p.coeff d|) :=
      hb.1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    calc
      _ ≤ (m:ℝ)^js.length*((m:ℝ)*(∑ d∈p.support,|p.coeff d|)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by rw [pow_succ,mul_assoc]

end OrientedLines

namespace OrientedLines
open Finset MvPolynomial
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

/-- A single coarse envelope bounds all partial derivatives up to order four,
uniformly in the changed sign and the interpolation parameter. -/
theorem abs_interpolatedMoment_foldl_pderiv_update_le
    (A : K → B → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hA : ∀ j b, |A j b| ≤ η) (hA₂ : ∀ j, ∑ b,(A j b)^2 ≤ 1)
    (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1 ≤ m) (hp : p.totalDegree ≤ m)
    (hcoeff : (∑ d∈p.support,|p.coeff d|) ≤ 1)
    (js : List K) (hjs : js.length ≤ 4)
    (e : B → Bool) (b : B) (s t : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let D := 1+2*η+∑ j, |coarseForms A (signArray e) j|
    |interpolatedMoment A (Function.update (signArray e) b s)
      (js.foldl (fun p j => pderiv j p) p) t| ≤
      (m:ℝ)^4*D^m*
      ((Fintype.card K+1:ℝ)^(m-1)*(1+(Fintype.card K:ℝ)*(2*Real.exp (1/2)*(m.factorial:ℝ)))) := by
  dsimp only
  let q := js.foldl (fun p j => pderiv j p) p
  have hc := coeffSum_foldl_pderiv_le p js m hp
  dsimp only at hc
  have hb := abs_interpolatedMoment_update_le A η hη hA hA₂ q m hm hc.2 e b s t hs ht
  dsimp only at hb
  refine hb.trans ?_
  have hn : (∑ d∈q.support,|q.coeff d|) ≤ (m:ℝ)^4 := by
    refine hc.1.trans ?_
    calc
      _ ≤ (m:ℝ)^js.length*1 := mul_le_mul_of_nonneg_left hcoeff (by positivity)
      _ ≤ _ := by rw [mul_one]; exact pow_le_pow_right₀ (by exact_mod_cast hm) hjs
  gcongr

end OrientedLines

namespace OrientedLines
open MvPolynomial MeasureTheory
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

/-- The coarse-polynomial hypotheses of the finite joint comparison follow from
the coefficient normalization and row squared-sum bounds. Only the fine energy
derivative envelopes and their cross-moment bounds remain. -/
theorem abs_joint_sign_comparison_of_fine_envelopes_residual (A : K → B → ℝ)
    (F : (B → ℝ) → ℝ) (F₁ F₂ F₃ : B → (B → ℝ) → ℝ)
    (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1 ≤ m) (hp : p.totalDegree ≤ m)
    (hcoeff : (∑ d∈p.support,|p.coeff d|) ≤ 1)
    (η C₀ C₁ C₂ C₃ ρ : ℝ) (hη : 0 ≤ η) (hρ : 0≤ρ)
    (hA : ∀ j b, |A j b| ≤ η) (hA₂ : ∀ j, ∑ b,(A j b)^2 ≤ 1)
    (d₀ : (B → Bool) → ℝ) (d₁ d₂ d₃ : (B → Bool) → B → ℝ)
    (hd₀ : ∀ e, 0 ≤ d₀ e)
    (hd₁ : ∀ e b, 0 ≤ d₁ e b) (hd₂ : ∀ e b, 0 ≤ d₂ e b) (hd₃ : ∀ e b, 0 ≤ d₃ e b)
    (hF : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F (Function.update ξ b u)) (F₁ b (Function.update ξ b s)) s)
    (hF₁ : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₁ b (Function.update ξ b u)) (F₂ b (Function.update ξ b s)) s)
    (hF₂ : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₂ b (Function.update ξ b u)) (F₃ b (Function.update ξ b s)) s)
    (hc : ∀ e j, |∑ b, A j b*F₁ b (signArray e)| ≤ ρ*d₀ e)
    (hD₀ : ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → |F (Function.update (signArray e) b s)| ≤ d₀ e)
    (hD₁ : ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → |F₁ b (Function.update (signArray e) b s)| ≤ d₁ e b)
    (hD₂ : ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → |F₂ b (Function.update (signArray e) b s)| ≤ d₂ e b)
    (hD₃ : ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → |F₃ b (Function.update (signArray e) b s)| ≤ d₃ e b)
    (H : (B → Bool) → ℝ)
    (hH : ∀ e, (m:ℝ)^4*(1+2*η+∑ j,|coarseForms A (signArray e) j|)^m*
      ((Fintype.card K+1:ℝ)^(m-1)*(1+(Fintype.card K:ℝ)*(2*Real.exp (1/2)*(m.factorial:ℝ)))) ≤ H e)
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
  have hH₀ (e : B → Bool) : 0 ≤ H e := (by positivity : 0 ≤
    (m:ℝ)^4*(1+2*η+∑ j,|coarseForms A (signArray e) j|)^m*
      ((Fintype.card K+1:ℝ)^(m-1)*(1+(Fintype.card K:ℝ)*(2*Real.exp (1/2)*(m.factorial:ℝ))))).trans (hH e)
  apply abs_joint_sign_comparison_of_envelopes_residual A F F₁ F₂ F₃ p H d₀ d₁ d₂ d₃ η C₀ C₁ C₂ C₃ ρ
    hη hρ hA hA₂ hH₀ hd₀ hd₁ hd₂ hd₃ hF hF₁ hF₂ hc hD₀ hD₁ hD₂ hD₃
  · intro t ht e b s hs j
    exact (abs_interpolatedMoment_foldl_pderiv_update_le A η hη hA hA₂ p m hm hp hcoeff
      [j] (by simp) e b s t hs ⟨ht.1.le,ht.2.le⟩).trans (hH e)
  · intro t ht e b s hs j k
    exact (abs_interpolatedMoment_foldl_pderiv_update_le A η hη hA hA₂ p m hm hp hcoeff
      [j,k] (by simp) e b s t hs ⟨ht.1.le,ht.2.le⟩).trans (hH e)
  · intro t ht e b s hs j k l
    exact (abs_interpolatedMoment_foldl_pderiv_update_le A η hη hA hA₂ p m hm hp hcoeff
      [j,k,l] (by simp) e b s t hs ⟨ht.1.le,ht.2.le⟩).trans (hH e)
  · intro t ht e b s hs j k l r
    exact (abs_interpolatedMoment_foldl_pderiv_update_le A η hη hA hA₂ p m hm hp hcoeff
      [j,k,l,r] (by simp) e b s t hs ⟨ht.1.le,ht.2.le⟩).trans (hH e)
  · exact hC₀
  · exact hC₁
  · exact hC₂
  · exact hC₃

theorem abs_joint_sign_comparison_of_fine_envelopes (A : K → B → ℝ)
    (F : (B → ℝ) → ℝ) (F₁ F₂ F₃ : B → (B → ℝ) → ℝ)
    (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1 ≤ m) (hp : p.totalDegree ≤ m)
    (hcoeff : (∑ d∈p.support,|p.coeff d|) ≤ 1)
    (η C₀ C₁ C₂ C₃ : ℝ) (hη : 0 ≤ η)
    (hA : ∀ j b, |A j b| ≤ η) (hA₂ : ∀ j, ∑ b,(A j b)^2 ≤ 1)
    (d₀ : (B → Bool) → ℝ) (d₁ d₂ d₃ : (B → Bool) → B → ℝ)
    (hd₀ : ∀ e, 0 ≤ d₀ e)
    (hd₁ : ∀ e b, 0 ≤ d₁ e b) (hd₂ : ∀ e b, 0 ≤ d₂ e b) (hd₃ : ∀ e b, 0 ≤ d₃ e b)
    (hF : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F (Function.update ξ b u)) (F₁ b (Function.update ξ b s)) s)
    (hF₁ : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₁ b (Function.update ξ b u)) (F₂ b (Function.update ξ b s)) s)
    (hF₂ : ∀ b ξ s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₂ b (Function.update ξ b u)) (F₃ b (Function.update ξ b s)) s)
    (hc : ∀ e j, ∑ b, A j b*F₁ b (signArray e) = 0)
    (hD₀ : ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → |F (Function.update (signArray e) b s)| ≤ d₀ e)
    (hD₁ : ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → |F₁ b (Function.update (signArray e) b s)| ≤ d₁ e b)
    (hD₂ : ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → |F₂ b (Function.update (signArray e) b s)| ≤ d₂ e b)
    (hD₃ : ∀ e b s, s ∈ Set.Icc (-1:ℝ) 1 → |F₃ b (Function.update (signArray e) b s)| ≤ d₃ e b)
    (H : (B → Bool) → ℝ)
    (hH : ∀ e, (m:ℝ)^4*(1+2*η+∑ j,|coarseForms A (signArray e) j|)^m*
      ((Fintype.card K+1:ℝ)^(m-1)*(1+(Fintype.card K:ℝ)*(2*Real.exp (1/2)*(m.factorial:ℝ)))) ≤ H e)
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
  simpa using abs_joint_sign_comparison_of_fine_envelopes_residual A F F₁ F₂ F₃ p m hm hp hcoeff
    η C₀ C₁ C₂ C₃ 0 hη (by norm_num) hA hA₂ d₀ d₁ d₂ d₃ hd₀ hd₁ hd₂ hd₃ hF hF₁ hF₂
    (fun e j => by simp [hc]) hD₀ hD₁ hD₂ hD₃ H hH hC₀ hC₁ hC₂ hC₃

end OrientedLines
namespace OrientedLines
open Finset
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
/-- Cauchy--Schwarz with the explicit coarse-envelope moments, so a fine
factor needs only a squared-moment bound. -/
theorem signAverage_coarse_envelope_mul_le
    (A : K → B → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hA : ∀ j, ∑ b,(A j b)^2 ≤ 1)
    (m : ℕ) (hm : 1 ≤ m) (g : (B → Bool) → ℝ) (hg : ∀ e, 0 ≤ g e) :
    let D := fun e => 1+2*η+∑ j,|coarseForms A (signArray e) j|
    signAverage (fun e => D e^m*g e) ≤
      Real.sqrt ((Fintype.card K+1:ℝ)^(2*m-1)*
        ((1+2*η)^(2*m)+(Fintype.card K:ℝ)*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ))))*
      Real.sqrt (signAverage (fun e => (g e)^2)) := by
  dsimp only
  let D := fun e : B → Bool => 1+2*η+∑ j,|coarseForms A (signArray e) j|
  have hD (e : B → Bool) : 0 ≤ D e := by dsimp [D]; positivity
  refine (signAverage_mul_le_sqrt (fun e => D e^m) g
    (fun e => pow_nonneg (hD e) _) hg).trans ?_
  apply mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  have h := signAverage_coarse_envelope_pow_le A η hη hA (2*m) (by omega)
  have he : (fun e => (D e^m)^2) = fun e => D e^(2*m) := by
    funext e
    rw [← pow_mul,Nat.mul_comm m 2]
  rw [he]
  exact h
end OrientedLines
