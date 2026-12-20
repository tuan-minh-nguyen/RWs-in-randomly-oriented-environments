module

public import OrientedLines.Analysis.BoundedJointInterpolation
public import OrientedLines.Analysis.IntegralCauchySchwarz

/-! # Coarse polynomial moments for bounded iid laws -/

@[expose] public section

namespace OrientedLines
open Finset MvPolynomial MeasureTheory ProbabilityTheory Set
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

theorem abs_coarseForms_bounded_update_le (A : K → B → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hA : ∀ j b, |A j b| ≤ η) (ξ : B → ℝ) (hξ : ∀ b, |ξ b|≤1) (b : B)
    (s : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1) (j : K) :
    |coarseForms A (Function.update ξ b s) j| ≤
      |coarseForms A ξ j|+2*η := by
  have h : coarseForms A (Function.update ξ b s) j =
      coarseForms A ξ j+A j b*(s-ξ b) := by
    unfold coarseForms
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    simp only [Function.update_self]
    have he : (∑ c ∈ Finset.univ.erase b, A j c*Function.update ξ b s c) =
        ∑ c ∈ Finset.univ.erase b,A j c*ξ c := by
      exact Finset.sum_congr rfl fun c hc => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
    rw [he]
    ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  apply add_le_add_right
  have hdist : |s-ξ b| ≤ 2 := by
    refine (abs_sub s (ξ b)).trans ?_
    linarith only [abs_le.mpr hs,hξ b]
  exact (mul_le_mul (hA j b) hdist (abs_nonneg _) hη).trans_eq (by ring)


theorem abs_varianceInterpolatedMoment_update_le
    (A : K → B → ℝ) (v : ℝ) (hv : 0≤v) (hv₁ : v≤1) (η : ℝ) (hη : 0 ≤ η)
    (hA : ∀ j b, |A j b| ≤ η) (hA₂ : ∀ j, ∑ b,(A j b)^2 ≤ 1)
    (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1 ≤ m) (hp : p.totalDegree ≤ m)
    (ξ : B → ℝ) (hξ : ∀ b, |ξ b|≤1) (b : B) (s t : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let D := 1+2*η+∑ j, |coarseForms A ξ j|
    |varianceInterpolatedMoment A v (Function.update ξ b s) p t| ≤
      (∑ d∈p.support,|p.coeff d|)*D^m*
      ((Fintype.card K+1:ℝ)^(m-1)*(1+(Fintype.card K:ℝ)*(2*Real.exp (1/2)*(m.factorial:ℝ)))) := by
  dsimp only
  have hrow (j : K) : ∑ b, (Real.sqrt v*A j b)^2≤1 := by
    calc
      _ = v*(∑ b,(A j b)^2) := by simp_rw [mul_pow,Real.sq_sqrt hv,Finset.mul_sum]
      _ ≤ v*1 := mul_le_mul_of_nonneg_left (hA₂ j) hv
      _ ≤ 1 := by simpa using hv₁
  let D := 1+2*η+∑ j, |coarseForms A ξ j|
  let G := fun (j : K) (x : B → ℝ) => |∑ b,(Real.sqrt v*A j b)*x b|
  let a := ∑ d∈p.support,|p.coeff d|
  let M := (Fintype.card K+1:ℝ)^(m-1)
  have hD : 1 ≤ D := by dsimp [D]; linarith [Finset.sum_nonneg (s := (Finset.univ : Finset K)) (fun j _ => abs_nonneg (coarseForms A ξ j))]
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let y := fun (x : B → ℝ) j => Real.sqrt t*coarseForms A (Function.update ξ b s) j+
      Real.sqrt (1-t)*∑ b,(Real.sqrt v*A j b)*x b
  have hy (x : B → ℝ) (j : K) : |y x j| ≤ D*(1+∑ j,G j x) := by
    have hS : 0 ≤ ∑ j,G j x := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hG : G j x ≤ ∑ k,G k x :=
      Finset.single_le_sum (f := fun k => G k x) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have hC : |coarseForms A ξ j| ≤ ∑ j,|coarseForms A ξ j| :=
      Finset.single_le_sum (f := fun k => |coarseForms A ξ k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have ht₁ : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht.2
    have ht₂ : Real.sqrt (1-t) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show 1-t ≤ 1 by linarith [ht.1])
    dsimp only [y]
    calc
      _ ≤ |Real.sqrt t*coarseForms A (Function.update ξ b s) j|+
          |Real.sqrt (1-t)*∑ b,(Real.sqrt v*A j b)*x b| := abs_add_le _ _
      _ ≤ |coarseForms A (Function.update ξ b s) j|+G j x := by
        rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
        dsimp [G]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ht₁) (mul_le_of_le_one_left (abs_nonneg _) ht₂)
      _ ≤ D+∑ k,G k x := by
        have hc := abs_coarseForms_bounded_update_le A η hη hA ξ hξ b s hs j
        dsimp [D]
        linarith [hc,hG,hC]
      _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hD) hS]
  have hGint (j : K) : Integrable (fun x => (G j x)^m) (standardGaussianLaw B) := by
    simpa [G,Real.norm_eq_abs,abs_pow] using (integrable_gaussian_linear_pow (fun b => Real.sqrt v*A j b) m).norm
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
    integral_abs_gaussian_sum_pow_le (fun b => Real.sqrt v*A j b) (hrow j) m)


theorem abs_varianceInterpolatedMoment_foldl_pderiv_update_le
    (A : K → B → ℝ) (v : ℝ) (hv : 0≤v) (hv₁ : v≤1) (η : ℝ) (hη : 0 ≤ η)
    (hA : ∀ j b, |A j b| ≤ η) (hA₂ : ∀ j, ∑ b,(A j b)^2 ≤ 1)
    (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1 ≤ m) (hp : p.totalDegree ≤ m)
    (hcoeff : (∑ d∈p.support,|p.coeff d|) ≤ 1)
    (js : List K) (hjs : js.length ≤ 4)
    (ξ : B → ℝ) (hξ : ∀ b, |ξ b|≤1) (b : B) (s t : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let D := 1+2*η+∑ j, |coarseForms A ξ j|
    |varianceInterpolatedMoment A v (Function.update ξ b s)
      (js.foldl (fun p j => pderiv j p) p) t| ≤
      (m:ℝ)^4*D^m*
      ((Fintype.card K+1:ℝ)^(m-1)*(1+(Fintype.card K:ℝ)*(2*Real.exp (1/2)*(m.factorial:ℝ)))) := by
  dsimp only
  let q := js.foldl (fun p j => pderiv j p) p
  have hc := coeffSum_foldl_pderiv_le p js m hp
  dsimp only at hc
  have hb := abs_varianceInterpolatedMoment_update_le A v hv hv₁ η hη hA hA₂ q m hm hc.2 ξ hξ b s t hs ht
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
open Finset MeasureTheory MvPolynomial Set
variable {B K X : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem continuous_coarse_envelope (ξ : X → ℝ) (hξ : Continuous ξ)
    (A : K → B → ℝ) (η : ℝ) :
    Continuous (fun e : B → X => 1+2*η+∑ j, |coarseForms A (ξ ∘ e) j|) := by
  apply continuous_const.add
  apply continuous_finset_sum
  intro j _
  apply Continuous.abs
  apply continuous_finset_sum
  intro b _
  exact continuous_const.mul (hξ.comp (continuous_apply b))

theorem integral_coarse_envelope_pow_le (ξ : X → ℝ) (hξ : Continuous ξ)
    (hb : ∀ x, |ξ x|≤1) (hmean : ∫ x, ξ x ∂μ=0)
    (A : K → B → ℝ) (η : ℝ) (hη : 0≤η)
    (hA : ∀ j, ∑ b,(A j b)^2≤1) (n : ℕ) (hn : 1≤n) :
    ∫ e : B → X, (1+2*η+∑ j, |coarseForms A (ξ ∘ e) j|)^n ∂(Measure.pi fun _ : B => μ) ≤
      (Fintype.card K+1:ℝ)^(n-1)*((1+2*η)^n+(Fintype.card K:ℝ)*(2*Real.exp (1/2)*(n.factorial:ℝ))) := by
  let ν := Measure.pi fun _ : B => μ
  let M := (Fintype.card K+1:ℝ)^(n-1)
  let d := fun e : B → X => 1+2*η+∑ j, |coarseForms A (ξ ∘ e) j|
  let f := fun j (e : B → X) => |coarseForms A (ξ ∘ e) j|^n
  have hM : 0≤M := by dsimp [M]; positivity
  have hf (j : K) : Continuous (f j) := by
    apply Continuous.pow
    apply Continuous.abs
    apply continuous_finset_sum
    intro b _
    exact continuous_const.mul (hξ.comp (continuous_apply b))
  have hfI (j : K) : Integrable (f j) ν := integrable_continuous_iid μ _ (hf j)
  have hD := (continuous_coarse_envelope ξ hξ A η).pow n
  have hr : Continuous (fun e => M*((1+2*η)^n+∑ j, f j e)) :=
    continuous_const.mul (continuous_const.add (continuous_finset_sum _ fun j _ => hf j))
  calc
    _ ≤ ∫ e, M*((1+2*η)^n+∑ j, f j e) ∂ν :=
      integral_mono (integrable_continuous_iid μ _ hD) (integrable_continuous_iid μ _ hr)
        (fun e => add_sum_pow_le hn (1+2*η) (fun j => |coarseForms A (ξ ∘ e) j|) (by positivity) (fun _ => abs_nonneg _))
    _ = M*((1+2*η)^n+∑ j, ∫ e, f j e ∂ν) := by
      rw [integral_const_mul,integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hfI j),
        integral_finsetSum _ (fun j _ => hfI j)]
      simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hM
      apply add_le_add_right
      simpa [Finset.sum_const,nsmul_eq_mul, f,coarseForms] using
        (Finset.sum_le_sum (s:= (univ : Finset K)) fun j _ =>
          integral_abs_bounded_sum_pow_le μ ξ hξ.measurable hb hmean (A j) (hA j) n)

theorem integral_coarse_envelope_mul_le (ξ : X → ℝ) (hξ : Continuous ξ)
    (hb : ∀ x, |ξ x|≤1) (hmean : ∫ x, ξ x ∂μ=0)
    (A : K → B → ℝ) (η : ℝ) (hη : 0≤η)
    (hA : ∀ j, ∑ b,(A j b)^2≤1) (m : ℕ) (hm : 1≤m)
    (g : (B → X) → ℝ) (hg : Continuous g) (hg₀ : ∀ e, 0≤g e) :
    let D := fun e : B → X => 1+2*η+∑ j, |coarseForms A (ξ ∘ e) j|
    ∫ e, D e^m*g e ∂(Measure.pi fun _ : B => μ) ≤
      Real.sqrt ((Fintype.card K+1:ℝ)^(2*m-1)*
        ((1+2*η)^(2*m)+(Fintype.card K:ℝ)*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ))))*
      Real.sqrt (∫ e, (g e)^2 ∂(Measure.pi fun _ : B => μ)) := by
  dsimp only
  let ν := Measure.pi fun _ : B => μ
  let D := fun e : B → X => 1+2*η+∑ j, |coarseForms A (ξ ∘ e) j|
  have hD := (continuous_coarse_envelope ξ hξ A η).pow m
  have hD₀ (e : B → X) : 0≤D e := by dsimp [D]; positivity
  refine (le_abs_self _).trans ((abs_integral_mul_le (integrable_continuous_iid μ _ (hD.pow 2))
    (integrable_continuous_iid μ _ (hg.pow 2)) (integrable_continuous_iid μ _ (hD.mul hg))).trans ?_)
  apply mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  have he : (fun e => (D e^m)^2) = fun e => D e^(2*m) := by
    funext e
    rw [← pow_mul,Nat.mul_comm m 2]
  change (∫ e, (D e^m)^2 ∂ν)≤_
  rw [he]
  exact integral_coarse_envelope_pow_le μ ξ hξ hb hmean A η hη hA (2*m) (by omega)
end OrientedLines

namespace OrientedLines
open Finset MeasureTheory MvPolynomial
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]
private theorem abs_varianceInterpolatedMoment_sum_C_mul_le (A : K → B → ℝ) (v : ℝ) (ξ : B → ℝ)
    (p : K → MvPolynomial K ℝ) (c : K → ℝ) (t H : ℝ)
    (h : ∀ j, |varianceInterpolatedMoment A v ξ (p j) t| ≤ H) :
    |varianceInterpolatedMoment A v ξ (∑ j, C (c j)*p j) t| ≤ (∑ j, |c j|)*H := by
  simp only [varianceInterpolatedMoment_sum,varianceInterpolatedMoment_C_mul,Finset.sum_mul]
  calc
    _ ≤ ∑ j, |c j*varianceInterpolatedMoment A v ξ (p j) t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

theorem abs_varianceInterpolatedMoment_coarseDerivative (A : K → B → ℝ) (v : ℝ) (ξ : B → ℝ)
    (p : MvPolynomial K ℝ) (b : B) (t H : ℝ)
    (h : ∀ j, |varianceInterpolatedMoment A v ξ (pderiv j p) t| ≤ H) :
    |varianceInterpolatedMoment A v ξ (coarseDerivative A b p) t| ≤ (∑ j, |A j b|)*H :=
  abs_varianceInterpolatedMoment_sum_C_mul_le A v ξ _ _ _ _ h

theorem abs_varianceInterpolatedMoment_coarseDerivative_two (A : K → B → ℝ) (v : ℝ) (ξ : B → ℝ)
    (p : MvPolynomial K ℝ) (b : B) (t H : ℝ)
    (h : ∀ j k, |varianceInterpolatedMoment A v ξ (pderiv k (pderiv j p)) t| ≤ H) :
    |varianceInterpolatedMoment A v ξ (coarseDerivative A b (coarseDerivative A b p)) t| ≤
      (∑ j, |A j b|)^2*H := by
  have he : coarseDerivative A b (coarseDerivative A b p) =
      ∑ j, C (A j b)*coarseDerivative A b (pderiv j p) := by
    conv_lhs => rw [show coarseDerivative A b p = ∑ j, C (A j b)*pderiv j p from rfl]
    rw [coarseDerivative_sum]
    simp only [coarseDerivative_C_mul]
  rw [he]
  calc
    _ ≤ (∑ j, |A j b|)*((∑ j, |A j b|)*H) :=
      abs_varianceInterpolatedMoment_sum_C_mul_le A v ξ _ _ _ _ fun j =>
        abs_varianceInterpolatedMoment_coarseDerivative A v ξ _ b t H (h j)
    _ = _ := by ring

theorem abs_varianceInterpolatedMoment_coarseDerivative_three (A : K → B → ℝ) (v : ℝ) (ξ : B → ℝ)
    (p : MvPolynomial K ℝ) (b : B) (t H : ℝ)
    (h : ∀ j k l, |varianceInterpolatedMoment A v ξ (pderiv l (pderiv k (pderiv j p))) t| ≤ H) :
    |varianceInterpolatedMoment A v ξ (coarseDerivative A b (coarseDerivative A b (coarseDerivative A b p))) t| ≤
      (∑ j, |A j b|)^3*H := by
  have he : coarseDerivative A b (coarseDerivative A b (coarseDerivative A b p)) =
      ∑ j, C (A j b)*coarseDerivative A b (coarseDerivative A b (pderiv j p)) := by
    conv_lhs => rw [show coarseDerivative A b p = ∑ j, C (A j b)*pderiv j p from rfl]
    simp only [coarseDerivative_sum,coarseDerivative_C_mul]
  rw [he]
  calc
    _ ≤ (∑ j, |A j b|)*((∑ j, |A j b|)^2*H) :=
      abs_varianceInterpolatedMoment_sum_C_mul_le A v ξ _ _ _ _ fun j =>
        abs_varianceInterpolatedMoment_coarseDerivative_two A v ξ _ b t H (h j)
    _ = _ := by ring

/-- The actual third derivative remainder in the interpolation, bounded by
the four derivative bounds of the fine-energy product and the coarse polynomial moments. -/
theorem abs_varianceJointCoordDeriv3_le (A : K → B → ℝ) (v : ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ F₃ : B → (B → ℝ) → ℝ) (ξ : B → ℝ) (b : B) (p : MvPolynomial K ℝ) (t : ℝ)
    (d₀ d₁ d₂ d₃ H : ℝ) (h₀ : |F ξ| ≤ d₀) (h₁ : |F₁ b ξ| ≤ d₁)
    (h₂ : |F₂ b ξ| ≤ d₂) (h₃ : |F₃ b ξ| ≤ d₃) (ht : t ≤ 1)
    (hp₀ : |varianceInterpolatedMoment A v ξ p t| ≤ H)
    (hp₁ : ∀ j, |varianceInterpolatedMoment A v ξ (pderiv j p) t| ≤ H)
    (hp₂ : ∀ j k, |varianceInterpolatedMoment A v ξ (pderiv k (pderiv j p)) t| ≤ H)
    (hp₃ : ∀ j k l, |varianceInterpolatedMoment A v ξ (pderiv l (pderiv k (pderiv j p))) t| ≤ H) :
    let a := ∑ j, |A j b|
    |varianceJointCoordDeriv3 A v F F₁ F₂ F₃ b ξ p t| ≤ H*(d₃+3*d₂*a+3*d₁*a^2+d₀*a^3) := by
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
  have hP₁ := abs_varianceInterpolatedMoment_coarseDerivative A v ξ p b t H hp₁
  have hP₂ := abs_varianceInterpolatedMoment_coarseDerivative_two A v ξ p b t H hp₂
  have hP₃ := abs_varianceInterpolatedMoment_coarseDerivative_three A v ξ p b t H hp₃
  dsimp only [varianceJointCoordDeriv3]
  calc
    _ ≤ |F₃ b ξ*varianceInterpolatedMoment A v ξ p t| +
        |3*F₂ b ξ*Real.sqrt t*varianceInterpolatedMoment A v ξ (coarseDerivative A b p) t| +
        |3*F₁ b ξ*(Real.sqrt t)^2*varianceInterpolatedMoment A v ξ (coarseDerivative A b (coarseDerivative A b p)) t| +
        |F ξ*(Real.sqrt t)^3*varianceInterpolatedMoment A v ξ (coarseDerivative A b (coarseDerivative A b (coarseDerivative A b p))) t| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ d₃*H + 3*d₂*1*(a*H) + 3*d₁*1*(a^2*H) + d₀*1*(a^3*H) := by
      simp only [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (3:ℝ)),abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]
      gcongr
    _ = _ := by dsimp [a]; ring

end OrientedLines

namespace OrientedLines
open MeasureTheory MvPolynomial Finset Set
variable {B K X : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem abs_variance_comparison_of_envelopes (ξ : X → ℝ) (hξ : Continuous ξ)
    (hb : ∀ x, |ξ x|≤1) (hmean : ∫ x, ξ x ∂μ=0) (hthird : ∫ x, ξ x^3 ∂μ=0)
    (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ F₃ : B → (B → ℝ) → ℝ) (p : MvPolynomial K ℝ)
    (hFcont : Continuous F) (hF₁cont : ∀ b, Continuous (F₁ b))
    (H g : (B → X) → ℝ) (d₁ d₂ d₃ : (B → X) → B → ℝ)
    (η N ρ : ℝ) (hη : 0≤η) (hρ : 0≤ρ)
    (hA : ∀ j b, |A j b|≤η) (hA₂ : ∀ j, ∑ b,(A j b)^2≤1)
    (hH : ∀ e, 0≤H e) (hg : ∀ e, 0≤g e)
    (hHc : Continuous H) (hgc : Continuous g)
    (hd₁c : ∀ b, Continuous (fun e => d₁ e b))
    (hd₂c : ∀ b, Continuous (fun e => d₂ e b))
    (hd₃c : ∀ b, Continuous (fun e => d₃ e b))
    (hd₁ : ∀ e b, 0≤d₁ e b) (hd₂ : ∀ e b, 0≤d₂ e b) (hd₃ : ∀ e b, 0≤d₃ e b)
    (hS₁ : ∀ e, Real.sqrt (∑ b,(d₁ e b)^2)≤g e)
    (hS₂ : ∀ e, ∑ b,d₂ e b≤g e) (hS₃ : ∀ e, ∑ b,d₃ e b≤g e)
    (hF : ∀ b x s, s∈Icc (-1:ℝ) 1 → HasDerivAt (fun u => F (Function.update x b u)) (F₁ b (Function.update x b s)) s)
    (hF₁ : ∀ b x s, s∈Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₁ b (Function.update x b u)) (F₂ b (Function.update x b s)) s)
    (hF₂ : ∀ b x s, s∈Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₂ b (Function.update x b u)) (F₃ b (Function.update x b s)) s)
    (hc : ∀ e j, |∑ b,A j b*F₁ b (ξ ∘ e)|≤ρ*g e)
    (hD₀ : ∀ e b s, s∈Icc (-1:ℝ) 1 → |F (Function.update (ξ ∘ e) b s)|≤g e)
    (hD₁ : ∀ e b s, s∈Icc (-1:ℝ) 1 → |F₁ b (Function.update (ξ ∘ e) b s)|≤d₁ e b)
    (hD₂ : ∀ e b s, s∈Icc (-1:ℝ) 1 → |F₂ b (Function.update (ξ ∘ e) b s)|≤d₂ e b)
    (hD₃ : ∀ e b s, s∈Icc (-1:ℝ) 1 → |F₃ b (Function.update (ξ ∘ e) b s)|≤d₃ e b)
    (hp : ∀ t∈Ioo (0:ℝ) 1, ∀ e b s, s∈Icc (-1:ℝ) 1 → ∀ js : List K, js.length≤4 →
      |varianceInterpolatedMoment A (∫ x, ξ x^2 ∂μ) (Function.update (ξ ∘ e) b s)
        (js.foldl (fun q j => pderiv j q) p) t|≤H e)
    (hN : ∫ e, H e*g e ∂(Measure.pi fun _ : B => μ)≤N) :
    let W : ℝ := Fintype.card K
    let L := W*η
    |(∫ e : B → X, F (ξ ∘ e)*eval (coarseForms A (ξ ∘ e)) p ∂(Measure.pi fun _ : B => μ)) -
      (∫ e : B → X, F (ξ ∘ e) ∂(Measure.pi fun _ : B => μ))*
        (∫ z, eval (fun j => ∑ b, (Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b)*z b) p ∂standardGaussianLaw B)|≤
       (2/3)*(L*N+3*L^2*N+3*L^2*W*N+L^2*W^2*N)+W*ρ*N := by
  dsimp only
  let ν := Measure.pi fun _ : B => μ
  let v := ∫ x, ξ x^2 ∂μ
  let W : ℝ := Fintype.card K
  let L := W*η
  let a := coarseAbsCoeff A
  let M : B → (B → X) → ℝ := fun b e =>
    H e*(d₃ e b+3*d₂ e b*a b+3*d₁ e b*(a b)^2+g e*(a b)^3)
  have hW : 0≤W := by positivity
  have hL : 0≤L := mul_nonneg hW hη
  have ha (b : B) : 0≤a b := Finset.sum_nonneg fun j _ => abs_nonneg _
  have haL (b : B) : a b≤L := coarseAbsCoeff_le A η hA b
  have haW : ∑ b,(a b)^2≤W^2 := sum_coarseAbsCoeff_sq_le A hA₂
  have hN₀ : 0≤N := (integral_nonneg fun e => mul_nonneg (hH e) (hg e)).trans hN
  have hMc (b : B) : Continuous (M b) := by
    dsimp [M]
    exact hHc.mul (((hd₃c b).add ((continuous_const.mul (hd₂c b)).mul continuous_const)).add
      ((continuous_const.mul (hd₁c b)).mul continuous_const) |>.add (hgc.mul continuous_const))
  have hMI (b : B) : Integrable (M b) ν := integrable_continuous_iid μ _ (hMc b)
  apply abs_variance_joint_comparison μ ξ hξ hb hmean hthird A F F₁ F₂ F₃ p hFcont hF₁cont
    (fun _ _ b => M b) _ (W*ρ*N) (by positivity) (by positivity) hF hF₁ hF₂
  · intro t ht j b e s hs
    exact abs_varianceJointCoordDeriv3_le A v F F₁ F₂ F₃ (Function.update (ξ ∘ e) b s) b
      (pderiv j p) t (g e) (d₁ e b) (d₂ e b) (d₃ e b) (H e)
      (hD₀ e b s hs) (hD₁ e b s hs) (hD₂ e b s hs) (hD₃ e b s hs) ht.2.le
      (hp t ht e b s hs [j] (by simp))
      (fun k => hp t ht e b s hs [j,k] (by simp))
      (fun k l => hp t ht e b s hs [j,k,l] (by simp))
      (fun k l m => hp t ht e b s hs [j,k,l,m] (by simp))
  · exact fun _ _ _ b => hMI b
  · intro t ht
    change ∑ j, ∑ b, |A j b| *(∫ e, M b e ∂ν)≤L*N+3*L^2*N+3*L^2*W*N+L^2*W^2*N
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    change (∑ b, a b*(∫ e, M b e ∂ν))≤_
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun b _ => (hMI b).const_mul (a b))]
    let c := L+3*L^2+3*L^2*W+L^2*W^2
    have hc₀ : 0≤c := by dsimp [c]; positivity
    calc
      _ ≤ ∫ e, c*(H e*g e) ∂ν := by
        apply integral_mono (integrable_finsetSum _ fun b _ => (hMI b).const_mul (a b))
          ((integrable_continuous_iid μ _ (hHc.mul hgc)).const_mul c)
        intro e
        have he : (∑ b, a b*M b e)=H e*(∑ b, a b*(d₃ e b+3*d₂ e b*a b+3*d₁ e b*(a b)^2+g e*(a b)^3)) := by
          simp only [M,Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        change (∑ b, a b*M b e)≤c*(H e*g e)
        rw [he]
        have h := sum_weighted_derivative_remainder_le a (d₁ e) (d₂ e) (d₃ e) (g e) L W
          ha (hd₁ e) (hd₂ e) (hd₃ e) (hg e) hL hW haL haW
        refine (mul_le_mul_of_nonneg_left h (hH e)).trans ?_
        have h' : L*(∑ b,d₃ e b)+3*L^2*(∑ b,d₂ e b)+3*L^2*W*Real.sqrt (∑ b,(d₁ e b)^2)+g e*L^2*W^2 ≤ c*g e := by
          dsimp [c]
          calc
            _ ≤ L*g e+3*L^2*g e+3*L^2*W*g e+g e*L^2*W^2 := by gcongr <;> apply_rules [hS₁,hS₂,hS₃]
            _ = _ := by ring
        exact (mul_le_mul_of_nonneg_left h' (hH e)).trans (le_of_eq (by ring))
      _ = c*(∫ e, H e*g e ∂ν) := integral_const_mul _ _
      _ ≤ c*N := mul_le_mul_of_nonneg_left hN hc₀
      _ = _ := by dsimp [c]; ring
  · intro t ht
    have harray := continuous_iid_array (B:=B) ξ hξ
    have hpnt (j : K) (e : B → X) :
        |(∑ b,A j b*F₁ b (ξ ∘ e))*varianceInterpolatedMoment A v (ξ ∘ e) (pderiv j p) t|≤ρ*(H e*g e) := by
      by_cases hne : Nonempty B
      · obtain ⟨b⟩ := hne
        have hh := hp t ht e b (ξ (e b)) (abs_le.mp (hb _)) [j] (by simp)
        change |varianceInterpolatedMoment A v (Function.update (ξ ∘ e) b ((ξ ∘ e) b)) (pderiv j p) t|≤H e at hh
        rw [Function.update_eq_self] at hh
        rw [abs_mul]
        exact (mul_le_mul (hc e j) hh (abs_nonneg _) (mul_nonneg hρ (hg e))).trans (le_of_eq (by ring))
      · let := not_nonempty_iff.mp hne
        simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_mul,abs_zero]
        exact mul_nonneg hρ (mul_nonneg (hH e) (hg e))
    calc
      _ ≤ ∑ j, |∫ e : B → X, (∑ b,A j b*F₁ b (ξ ∘ e))*varianceInterpolatedMoment A v (ξ ∘ e) (pderiv j p) t ∂ν| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : K, ρ*N := by
        apply Finset.sum_le_sum
        intro j _
        have hi : Continuous (fun e : B → X => (∑ b,A j b*F₁ b (ξ ∘ e))*varianceInterpolatedMoment A v (ξ ∘ e) (pderiv j p) t) :=
          (continuous_finset_sum _ fun b _ => continuous_const.mul ((hF₁cont b).comp harray)).mul
            ((continuous_varianceInterpolatedMoment_fixed A v (pderiv j p) t).comp harray)
        refine (abs_integral_le_integral_abs).trans ?_
        refine (integral_mono (integrable_continuous_iid μ _ hi.abs)
          ((integrable_continuous_iid μ _ (hHc.mul hgc)).const_mul ρ) (hpnt j)).trans ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hN hρ
      _ = _ := by simp [W,Finset.sum_const,nsmul_eq_mul,mul_assoc]
end OrientedLines
