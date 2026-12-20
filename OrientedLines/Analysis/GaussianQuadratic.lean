module

public import OrientedLines.Analysis.ReplacementStep
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Gaussian quadratic moment bounds -/

@[expose] public section

namespace OrientedLines
open MeasureTheory ProbabilityTheory
open scoped NNReal MatrixOrder

/-- The even moments through order eight of a standard Gaussian. -/
theorem standardGaussian_even_moments :
    (∫ x, x^2 ∂gaussianReal 0 1) = 1 ∧
    (∫ x, x^4 ∂gaussianReal 0 1) = 3 ∧
    (∫ x, x^6 ∂gaussianReal 0 1) = 15 ∧
    (∫ x, x^8 ∂gaussianReal 0 1) = 105 := by
  have h2 := integral_gaussian_pow_succ_succ 1 0
  have h4 := integral_gaussian_pow_succ_succ 1 2
  have h6 := integral_gaussian_pow_succ_succ 1 4
  have h8 := integral_gaussian_pow_succ_succ 1 6
  norm_num at h2 h4 h6 h8
  rw [h2] at h4
  norm_num at h4
  rw [h4] at h6
  norm_num at h6
  rw [h6] at h8
  norm_num at h8
  exact ⟨h2,h4,h6,h8⟩

/-- The centered square of a standard Gaussian has mean zero, variance two,
and fourth moment sixty. These are the moments used in (gaussquad). -/
theorem standardGaussian_centered_square_moments :
    (∫ x, x^2-1 ∂gaussianReal 0 1) = 0 ∧
    (∫ x, (x^2-1)^2 ∂gaussianReal 0 1) = 2 ∧
    (∫ x, (x^2-1)^4 ∂gaussianReal 0 1) = 60 := by
  obtain ⟨h2,h4,h6,h8⟩ := standardGaussian_even_moments
  have hi (k : ℕ) : Integrable (fun x : ℝ => x^k) (gaussianReal 0 1) := integrable_gaussian_pow 1 k
  have h1 : Integrable (fun _ : ℝ => (1:ℝ)) (gaussianReal 0 1) := integrable_const 1
  constructor
  · rw [integral_sub (hi 2) h1,h2,integral_const]
    simp
  constructor
  · have he : (fun x : ℝ => (x^2-1)^2) = fun x => x^4-2*x^2+1 := by funext x; ring
    rw [he]
    have h42 : Integrable (fun x : ℝ => x^4-2*x^2) (gaussianReal 0 1) := (hi 4).sub ((hi 2).const_mul 2)
    rw [integral_add h42 h1,
      integral_sub (hi 4) ((hi 2).const_mul 2),integral_const_mul,h4,h2,integral_const]
    norm_num
  · have he : (fun x : ℝ => (x^2-1)^4) = fun x => x^8-4*x^6+6*x^4-4*x^2+1 := by funext x; ring
    rw [he]
    have h86 : Integrable (fun x : ℝ => x^8-4*x^6) (gaussianReal 0 1) := (hi 8).sub ((hi 6).const_mul 4)
    have h864 : Integrable (fun x : ℝ => x^8-4*x^6+6*x^4) (gaussianReal 0 1) := h86.add ((hi 4).const_mul 6)
    have h8642 : Integrable (fun x : ℝ => x^8-4*x^6+6*x^4-4*x^2) (gaussianReal 0 1) := h864.sub ((hi 2).const_mul 4)
    rw [integral_add h8642 h1,
      integral_sub h864 ((hi 2).const_mul 4),
      integral_add h86 ((hi 4).const_mul 6),
      integral_sub (hi 8) ((hi 6).const_mul 4)]
    simp only [integral_const_mul,h8,h6,h4,h2,integral_const]
    norm_num

/-- All powers of a centered Gaussian square are integrable. -/
theorem integrable_gaussian_centered_square_pow (n : ℕ) :
    Integrable (fun x : ℝ => (x^2-1)^n) (gaussianReal 0 1) := by
  have hbound : ∀ x : ℝ, ‖(x^2-1)^n‖ ≤ (|x|^2+1)^n := by
    intro x
    rw [norm_pow,Real.norm_eq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    calc
      _ ≤ |x^2|+|1| := abs_sub _ _
      _ = _ := by rw [abs_of_nonneg (sq_nonneg x),sq_abs,abs_one]
  have hpoly : Integrable (fun x : ℝ => (|x|^2+1)^n) (gaussianReal 0 1) := by
    simp only [sq_abs]
    have hpoly' : ∀ k : ℕ, Integrable (fun x : ℝ => x^(2*k)) (gaussianReal 0 1) :=
      fun k => integrable_gaussian_pow 1 _
    simp_rw [add_pow,one_pow,mul_one,← pow_mul]
    exact integrable_finsetSum _ (fun k _ => (hpoly' k).mul_const _)
  exact hpoly.mono' (by fun_prop) (Filter.Eventually.of_forall hbound)
end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory Finset
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ι → Ω → ℝ} (hX : iIndepFun X μ) (hm : ∀ i, Measurable (X i))

include hX hm in
/-- All moments of a finite sum of independent variables with all moments are integrable. -/
theorem integrable_indep_sum_pow (hi : ∀ i n, Integrable (fun ω => X i ω^n) μ)
    (S : Finset ι) (n : ℕ) : Integrable (fun ω => (∑ i∈S, X i ω)^n) μ := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty => simp
  | insert i S hiS ih =>
    let Y := fun ω => ∑ j∈S, X j ω
    have hYm : Measurable Y := Finset.measurable_sum _ fun j _ => hm j
    have hInd : IndepFun Y (X i) μ := by
      have he : Y = ∑ j∈S, X j := by funext ω; simp [Y,Finset.sum_apply]
      rw [he]
      exact hX.indepFun_finsetSum_of_notMem hm hiS
    simp only [Finset.sum_insert hiS]
    simp_rw [add_pow]
    apply integrable_finsetSum
    intro k _
    have hh := (hInd.symm.comp (measurable_id.pow_const k) (measurable_id.pow_const (n-k))).integrable_mul (hi i k) (ih (n-k))
    exact hh.mul_const _

include hX hm in
/-- Exact second moment of the centered sum, using pairwise cancellation. -/
theorem integral_indep_sum_sq (hi : ∀ i n, Integrable (fun ω => X i ω^n) μ)
    (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (S : Finset ι) :
    (∫ ω, (∑ i∈S, X i ω)^2 ∂μ) = ∑ i∈S, ∫ ω, X i ω^2 ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hiS ih =>
    let Y := fun ω => ∑ j∈S, X j ω
    have hYm : Measurable Y := Finset.measurable_sum _ fun j _ => hm j
    have hInd : IndepFun (X i) Y μ := by
      have he : Y = ∑ j∈S, X j := by funext ω; simp [Y,Finset.sum_apply]
      rw [he]
      exact (hX.indepFun_finsetSum_of_notMem hm hiS).symm
    have hY (n : ℕ) : Integrable (fun ω => Y ω^n) μ := integrable_indep_sum_pow hX hm hi S n
    have hI : Integrable (fun ω => X i ω) μ := by simpa using hi i 1
    have hIY : Integrable Y μ := by simpa using hY 1
    have hc : Integrable (fun ω => X i ω*Y ω) μ := hInd.integrable_mul hI hIY
    have h0c := hInd.integral_fun_mul_eq_mul_integral (hm i).aestronglyMeasurable hYm.aestronglyMeasurable
    rw [h0 i,zero_mul] at h0c
    simp only [Finset.sum_insert hiS]
    change (∫ ω, (X i ω+Y ω)^2 ∂μ) = _
    rw [show (fun ω => (X i ω+Y ω)^2) = fun ω => X i ω^2+2*(X i ω*Y ω)+Y ω^2 by funext ω; ring]
    have hsum : Integrable (fun ω => X i ω^2+2*(X i ω*Y ω)) μ := (hi i 2).add (hc.const_mul 2)
    rw [integral_add hsum (hY 2),integral_add (hi i 2) (hc.const_mul 2),integral_const_mul,h0c,mul_zero,add_zero]
    exact congrArg (fun x => (∫ ω, X i ω^2 ∂μ)+x) ih

omit [IsProbabilityMeasure μ] in
/-- The mean of a finite sum of centered integrable variables is zero. -/
theorem integral_sum_centered (hi : ∀ i n, Integrable (fun ω => X i ω^n) μ)
    (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (S : Finset ι) :
    ∫ ω, (∑ i∈S, X i ω) ∂μ = 0 := by
  rw [integral_finsetSum _ (fun i _ => by simpa using hi i 1)]
  simp [h0]

include hX hm in
/-- Exact fourth moment of the centered sum. The expression uses the sum of the
individual fourth cumulants and three times the squared total variance. -/
theorem integral_indep_sum_four (hi : ∀ i n, Integrable (fun ω => X i ω^n) μ)
    (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (S : Finset ι) :
    (∫ ω, (∑ i∈S, X i ω)^4 ∂μ) =
      3*(∑ i∈S, ∫ ω, X i ω^2 ∂μ)^2+
        ∑ i∈S, ((∫ ω, X i ω^4 ∂μ)-3*(∫ ω, X i ω^2 ∂μ)^2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hiS ih =>
    let Y := fun ω => ∑ j∈S, X j ω
    have hYm : Measurable Y := Finset.measurable_sum _ fun j _ => hm j
    have hInd : IndepFun (X i) Y μ := by
      have he : Y = ∑ j∈S, X j := by funext ω; simp [Y,Finset.sum_apply]
      rw [he]
      exact (hX.indepFun_finsetSum_of_notMem hm hiS).symm
    have hY (n : ℕ) : Integrable (fun ω => Y ω^n) μ := integrable_indep_sum_pow hX hm hi S n
    have hI (k l : ℕ) : Integrable (fun ω => (X i ω)^k*(Y ω)^l) μ :=
      (hInd.comp (measurable_id.pow_const k) (measurable_id.pow_const l)).integrable_mul (hi i k) (hY l)
    have hprod (k l : ℕ) : ∫ ω, (X i ω)^k*(Y ω)^l ∂μ =
      (∫ ω, (X i ω)^k ∂μ)*(∫ ω, (Y ω)^l ∂μ) :=
      (hInd.comp (measurable_id.pow_const k) (measurable_id.pow_const l)).integral_fun_mul_eq_mul_integral
        ((hm i).pow_const k).aestronglyMeasurable (hYm.pow_const l).aestronglyMeasurable
    have h0Y : ∫ ω, Y ω ∂μ = 0 := integral_sum_centered hi h0 S
    have h31 : ∫ ω, (X i ω)^3*Y ω ∂μ = 0 := by have h := hprod 3 1; simpa [h0Y] using h
    have h13 : ∫ ω, X i ω*(Y ω)^3 ∂μ = 0 := by have h := hprod 1 3; simpa [h0 i] using h
    have h22 := hprod 2 2
    have h2Y : (∫ ω, Y ω^2 ∂μ) = ∑ j∈S, ∫ ω, X j ω^2 ∂μ :=
      integral_indep_sum_sq hX hm hi h0 S
    simp only [Finset.sum_insert hiS]
    change (∫ ω, (X i ω+Y ω)^4 ∂μ) = _
    let A := fun ω => X i ω^4
    let B := fun ω => 4*(X i ω^3*Y ω)
    let C := fun ω => 6*(X i ω^2*Y ω^2)
    let D := fun ω => 4*(X i ω*Y ω^3)
    let E := fun ω => Y ω^4
    have hA : Integrable A μ := hi i 4
    have hB : Integrable B μ := by simpa only [B,pow_one] using (hI 3 1).const_mul 4
    have hC : Integrable C μ := (hI 2 2).const_mul 6
    have hD : Integrable D μ := by simpa only [D,pow_one] using (hI 1 3).const_mul 4
    have hE : Integrable E μ := hY 4
    rw [show (fun ω => (X i ω+Y ω)^4) = fun ω => A ω+B ω+C ω+D ω+E ω by funext ω; dsimp [A,B,C,D,E]; ring]
    have hAB : Integrable (fun ω => A ω+B ω) μ := hA.add hB
    have hABC : Integrable (fun ω => A ω+B ω+C ω) μ := hAB.add hC
    have hABCD : Integrable (fun ω => A ω+B ω+C ω+D ω) μ := hABC.add hD
    rw [integral_add hABCD hE,integral_add hABC hD,integral_add hAB hC,integral_add hA hB]
    dsimp [A,B,C,D,E]
    rw [integral_const_mul,integral_const_mul,integral_const_mul,h31,h13,h22,h2Y]
    change (∫ ω, X i ω^4 ∂μ)+4*0+6*((∫ ω, X i ω^2 ∂μ)*(∑ j∈S, ∫ ω, X j ω^2 ∂μ))+4*0+
      (∫ ω, (∑ j∈S, X j ω)^4 ∂μ) = _
    rw [ih]
    ring
end OrientedLines
namespace OrientedLines
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal MatrixOrder
variable {ι : Type*} [Fintype ι]

/-- The product law of independent standard Gaussian variables. -/
noncomputable def standardGaussianLaw (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (standardGaussianLaw ι) := by unfold standardGaussianLaw; infer_instance

private theorem gaussian_eval_preserving (i : ι) :
    MeasurePreserving (fun x : ι → ℝ => x i) (standardGaussianLaw ι) (gaussianReal 0 1) :=
  measurePreserving_eval (μ := fun _ => gaussianReal 0 1) i

private theorem gaussian_eval_indep : iIndepFun (fun i (x : ι → ℝ) => x i) (standardGaussianLaw ι) :=
  iIndepFun_pi (X:=fun _ => id) (fun _ => aemeasurable_id)

/-- Exact weighted centered-square moments under the standard multivariate Gaussian law. -/
theorem integral_gaussian_weighted_square_moments (coeff : ι → ℝ) :
    (∫ x, (∑ i, coeff i*(x i^2-1)) ∂standardGaussianLaw ι) = 0 ∧
    (∫ x, (∑ i, coeff i*(x i^2-1))^2 ∂standardGaussianLaw ι) = 2*(∑ i, (coeff i)^2) ∧
    (∫ x, (∑ i, coeff i*(x i^2-1))^4 ∂standardGaussianLaw ι) =
      12*(∑ i, (coeff i)^2)^2+48*(∑ i, (coeff i)^4) := by
  classical
  let X : ι → (ι → ℝ) → ℝ := fun i x => coeff i*(x i^2-1)
  have hX : iIndepFun X (standardGaussianLaw ι) := by
    exact gaussian_eval_indep.comp (fun i x => coeff i*(x^2-1)) (fun _ => by fun_prop)
  have hm : ∀ i, Measurable (X i) := fun _ => by dsimp [X]; fun_prop
  have hi (i : ι) (n : ℕ) : Integrable (fun x => X i x^n) (standardGaussianLaw ι) := by
    have h : Integrable (fun x : ℝ => (coeff i)^n*(x^2-1)^n) (gaussianReal 0 1) :=
      (integrable_gaussian_centered_square_pow n).const_mul _
    have hh := (gaussian_eval_preserving i).integrable_comp_of_integrable h
    change Integrable (fun x => (coeff i*(x i^2-1))^n) (standardGaussianLaw ι)
    simp_rw [mul_pow]
    exact hh
  have hmoment (i : ι) (n : ℕ) :
      ∫ x, (X i x)^n ∂standardGaussianLaw ι =
        (coeff i)^n*∫ x, (x^2-1)^n ∂gaussianReal 0 1 := by
    simp only [X,mul_pow]
    rw [integral_const_mul]
    congr 1
    let f : ℝ → ℝ := fun x => (x^2-1)^n
    have hm : AEStronglyMeasurable f ((standardGaussianLaw ι).map (fun x => x i)) := by
      exact (show Measurable f by dsimp [f]; fun_prop).aestronglyMeasurable
    change (∫ x, f (x i) ∂standardGaussianLaw ι) = ∫ x, f x ∂gaussianReal 0 1
    rw [← integral_map (measurable_pi_apply i).aemeasurable hm,(gaussian_eval_preserving i).map_eq]
  obtain ⟨h0,h2,h4⟩ := standardGaussian_centered_square_moments
  have hmean (i : ι) : ∫ x, X i x ∂standardGaussianLaw ι = 0 := by
    simpa [h0] using hmoment i 1
  have hvar (i : ι) : ∫ x, (X i x)^2 ∂standardGaussianLaw ι = 2*(coeff i)^2 := by
    rw [hmoment,h2]; ring
  have hfour (i : ι) : ∫ x, (X i x)^4 ∂standardGaussianLaw ι = 60*(coeff i)^4 := by
    rw [hmoment,h4]; ring
  change (∫ x, ∑ i, X i x ∂standardGaussianLaw ι) = 0 ∧
    (∫ x, (∑ i, X i x)^2 ∂standardGaussianLaw ι) = _ ∧
    (∫ x, (∑ i, X i x)^4 ∂standardGaussianLaw ι) = _
  constructor
  · exact integral_sum_centered hi hmean _
  constructor
  · rw [integral_indep_sum_sq hX hm hi hmean]
    simp_rw [hvar,Finset.mul_sum]
  · rw [integral_indep_sum_four hX hm hi hmean]
    simp_rw [hvar,hfour]
    rw [← Finset.mul_sum]
    have he : (∑ i, (60*(coeff i)^4-3*(2*(coeff i)^2)^2)) = 48*(∑ i, (coeff i)^4) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he]
    ring
end OrientedLines
namespace OrientedLines
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal MatrixOrder
variable {ι : Type*} [Fintype ι]

private theorem integral_gaussian_eval_comp (i : ι) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f (x i) ∂standardGaussianLaw ι) = ∫ t, f t ∂gaussianReal 0 1 := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable,
    (gaussian_eval_preserving i).map_eq]

private theorem integrable_gaussian_eval_comp (i : ι) (f : ℝ → ℝ)
    (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x => f (x i)) (standardGaussianLaw ι) :=
  (gaussian_eval_preserving i).integrable_comp_of_integrable hf

/-- Exact mean, second moment and fourth moment of a linear Gaussian form. -/
theorem integral_gaussian_linear_moments (b : ι → ℝ) :
    (∫ x, (∑ i, b i*x i) ∂standardGaussianLaw ι) = 0 ∧
    (∫ x, (∑ i, b i*x i)^2 ∂standardGaussianLaw ι) = ∑ i, (b i)^2 ∧
    (∫ x, (∑ i, b i*x i)^4 ∂standardGaussianLaw ι) = 3*(∑ i, (b i)^2)^2 := by
  let X : ι → (ι → ℝ) → ℝ := fun i x => b i*x i
  have hX : iIndepFun X (standardGaussianLaw ι) :=
    gaussian_eval_indep.comp (fun i x => b i*x) (fun _ => by fun_prop)
  have hm : ∀ i, Measurable (X i) := fun _ => by dsimp [X]; fun_prop
  have hi (i : ι) (n : ℕ) : Integrable (fun x => X i x^n) (standardGaussianLaw ι) := by
    simp only [X,mul_pow]
    exact integrable_gaussian_eval_comp i _ ((integrable_gaussian_pow 1 n).const_mul _)
  have hpow (i : ι) (n : ℕ) : ∫ x, (X i x)^n ∂standardGaussianLaw ι =
      (b i)^n*∫ t, t^n ∂gaussianReal 0 1 := by
    simp only [X,mul_pow]
    rw [integral_const_mul,integral_gaussian_eval_comp i (fun t => t^n) (by fun_prop)]
  obtain ⟨h2,h4,_,_⟩ := standardGaussian_even_moments
  have hmean (i : ι) : ∫ x, X i x ∂standardGaussianLaw ι = 0 := by
    simpa [integral_id_gaussianReal] using hpow i 1
  have hvar (i : ι) : ∫ x, (X i x)^2 ∂standardGaussianLaw ι = (b i)^2 := by
    rw [hpow,h2,mul_one]
  have hfour (i : ι) : ∫ x, (X i x)^4 ∂standardGaussianLaw ι = 3*(b i)^4 := by
    rw [hpow,h4]; ring
  change (∫ x, ∑ i, X i x ∂standardGaussianLaw ι) = 0 ∧
    (∫ x, (∑ i, X i x)^2 ∂standardGaussianLaw ι) = _ ∧
    (∫ x, (∑ i, X i x)^4 ∂standardGaussianLaw ι) = _
  constructor
  · exact integral_sum_centered hi hmean _
  constructor
  · rw [integral_indep_sum_sq hX hm hi hmean]; simp_rw [hvar]
  · rw [integral_indep_sum_four hX hm hi hmean]; simp_rw [hvar,hfour]
    have he : (∑ i, (3*(b i)^4-3*((b i)^2)^2)) = 0 :=
      Finset.sum_eq_zero fun i _ => by ring
    rw [he,add_zero]

private theorem gaussian_eval_mixed_integrable (i j : ι) :
    Integrable (fun x : ι → ℝ => x i * (x j^2-1)) (standardGaussianLaw ι) := by
  classical
  by_cases h : i=j
  · subst j
    apply integrable_gaussian_eval_comp i (fun t => t*(t^2-1))
    have hfun : (fun t : ℝ => t*(t^2-1)) = fun t => t^3-t := by funext t; ring
    rw [hfun]
    exact (integrable_gaussian_pow 1 3).sub (by simpa using integrable_gaussian_pow 1 1)
  · have hI := (gaussian_eval_indep (ι:=ι)).indepFun h
    have hI' := hI.comp measurable_id (show Measurable (fun t : ℝ => t^2-1) by fun_prop)
    exact hI'.integrable_mul (integrable_gaussian_eval_comp i (fun t => t) (by simpa using integrable_gaussian_pow 1 1))
      (integrable_gaussian_eval_comp j _ (by simpa using integrable_gaussian_centered_square_pow 1))

private theorem integral_gaussian_eval_mixed (i j : ι) :
    ∫ x : ι → ℝ, x i*(x j^2-1) ∂standardGaussianLaw ι = 0 := by
  classical
  by_cases h : i=j
  · subst j
    rw [integral_gaussian_eval_comp i (fun t => t*(t^2-1)) (by fun_prop)]
    rw [show (fun t : ℝ => t*(t^2-1)) = fun t => t^3-t by funext t; ring,
      integral_sub (integrable_gaussian_pow 1 3) (by simpa using integrable_gaussian_pow 1 1)]
    have h3 := integral_gaussian_pow_succ_succ 1 1
    norm_num [integral_id_gaussianReal] at h3 ⊢
    exact h3
  · have hI := (gaussian_eval_indep (ι:=ι)).indepFun h
    have hI' := hI.comp measurable_id (show Measurable (fun t : ℝ => t^2-1) by fun_prop)
    have h := hI'.integral_fun_mul_eq_mul_integral
      (show AEStronglyMeasurable (fun x : ι → ℝ => x i) _ by exact (measurable_pi_apply i).aestronglyMeasurable)
      (show AEStronglyMeasurable (fun x : ι → ℝ => x j^2-1) _ by exact ((measurable_pi_apply j).pow_const 2 |>.sub measurable_const).aestronglyMeasurable)
    change (∫ x : ι → ℝ, x i*(x j^2-1) ∂standardGaussianLaw ι) = _ at h
    rw [h]
    change (∫ x, id (x i) ∂standardGaussianLaw ι) * (∫ x, (fun t : ℝ => t^2-1) (x j) ∂standardGaussianLaw ι) = _
    rw [integral_gaussian_eval_comp i id measurable_id]; simp [id_eq,integral_id_gaussianReal]

/-- The linear and centered diagonal quadratic Gaussian forms are orthogonal. -/
theorem integral_gaussian_linear_mul_square (b c : ι → ℝ) :
    ∫ x, (∑ i, b i*x i)*(∑ j, c j*(x j^2-1)) ∂standardGaussianLaw ι = 0 := by
  have hi (i j : ι) : Integrable (fun x : ι → ℝ => b i*x i*(c j*(x j^2-1))) (standardGaussianLaw ι) := by
    convert (gaussian_eval_mixed_integrable i j).const_mul (b i*c j) using 1
    funext x
    ring
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp_rw [integral_finsetSum _ fun j _ => hi _ j]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [show (fun x : ι → ℝ => b i*x i*(c j*(x j^2-1))) =
    fun x => (b i*c j)*(x i*(x j^2-1)) by funext x; ring,
    integral_const_mul,integral_gaussian_eval_mixed,mul_zero]
end OrientedLines
namespace OrientedLines
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal MatrixOrder
variable {ι : Type*} [Fintype ι]

theorem integrable_gaussian_linear_pow (b : ι → ℝ) (n : ℕ) :
    Integrable (fun x => (∑ i, b i*x i)^n) (standardGaussianLaw ι) := by
  let X : ι → (ι → ℝ) → ℝ := fun i x => b i*x i
  have hX : iIndepFun X (standardGaussianLaw ι) :=
    gaussian_eval_indep.comp (fun i x => b i*x) (fun _ => by fun_prop)
  have hm : ∀ i, Measurable (X i) := fun _ => by dsimp [X]; fun_prop
  have hi (i : ι) (n : ℕ) : Integrable (fun x => X i x^n) (standardGaussianLaw ι) := by
    simp only [X,mul_pow]
    exact integrable_gaussian_eval_comp i _ ((integrable_gaussian_pow 1 n).const_mul _)
  exact integrable_indep_sum_pow hX hm hi _ n

theorem integrable_gaussian_weighted_square_pow (c : ι → ℝ) (n : ℕ) :
    Integrable (fun x => (∑ i, c i*(x i^2-1))^n) (standardGaussianLaw ι) := by
  let X : ι → (ι → ℝ) → ℝ := fun i x => c i*(x i^2-1)
  have hX : iIndepFun X (standardGaussianLaw ι) :=
    gaussian_eval_indep.comp (fun i x => c i*(x^2-1)) (fun _ => by fun_prop)
  have hm : ∀ i, Measurable (X i) := fun _ => by dsimp [X]; fun_prop
  have hi (i : ι) (n : ℕ) : Integrable (fun x => X i x^n) (standardGaussianLaw ι) := by
    simp only [X,mul_pow]
    exact integrable_gaussian_eval_comp i _ ((integrable_gaussian_centered_square_pow n).const_mul _)
  exact integrable_indep_sum_pow hX hm hi _ n

/-- The fourth-moment comparison for a diagonal quadratic Gaussian polynomial.
The second moment is computed exactly, without cancellations being assumed. -/
theorem integral_gaussian_diagonal_quad_sq_four (a : ℝ) (b c : ι → ℝ) :
    let Q := fun x : ι → ℝ => a+(∑ i, b i*x i)+(∑ i, c i*(x i^2-1))
    (∫ x, (Q x)^2 ∂standardGaussianLaw ι) = a^2+(∑ i, (b i)^2)+2*(∑ i, (c i)^2) ∧
      (∫ x, (Q x)^4 ∂standardGaussianLaw ι) ≤
        405*(∫ x, (Q x)^2 ∂standardGaussianLaw ι)^2 := by
  dsimp only
  let μ := standardGaussianLaw ι
  let L := fun x : ι → ℝ => ∑ i, b i*x i
  let D := fun x : ι → ℝ => ∑ i, c i*(x i^2-1)
  let Q := fun x => a+L x+D x
  let B := ∑ i, (b i)^2
  let C := ∑ i, (c i)^2
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hL (n : ℕ) : Integrable (fun x => L x^n) μ := integrable_gaussian_linear_pow b n
  have hD (n : ℕ) : Integrable (fun x => D x^n) μ := integrable_gaussian_weighted_square_pow c n
  obtain ⟨hL0,hL2,hL4⟩ := integral_gaussian_linear_moments b
  obtain ⟨hD0,hD2,hD4⟩ := integral_gaussian_weighted_square_moments c
  change (∫ x, L x ∂μ) = 0 at hL0
  change (∫ x, D x ∂μ) = 0 at hD0
  change (∫ x, L x^2 ∂μ) = B at hL2
  change (∫ x, D x^2 ∂μ) = 2*C at hD2
  change (∫ x, L x^4 ∂μ) = 3*B^2 at hL4
  change (∫ x, D x^4 ∂μ) = 12*C^2+48*(∑ i, (c i)^4) at hD4
  have hLD : Integrable (fun x => L x*D x) μ := by
    have hmajor : Integrable (fun x => (L x^2+D x^2)/2) μ := ((hL 2).add (hD 2)).div_const 2
    refine hmajor.mono' (by dsimp [L,D]; fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    have h := sq_nonneg (|L x|-|D x|)
    rw [sub_sq,sq_abs,sq_abs] at h
    linarith
  have hLD0 : ∫ x, L x*D x ∂μ = 0 := integral_gaussian_linear_mul_square b c
  have hQ2 : ∫ x, Q x^2 ∂μ = a^2+B+2*C := by
    let F := fun x => a^2+L x^2+D x^2
    let G := fun x => 2*a*L x+2*a*D x+2*(L x*D x)
    have hF : Integrable F μ := ((integrable_const _).add (hL 2)).add (hD 2)
    have hLa : Integrable (fun x => 2*a*L x) μ := (show Integrable L μ by simpa using hL 1).const_mul _
    have hDa : Integrable (fun x => 2*a*D x) μ := (show Integrable D μ by simpa using hD 1).const_mul _
    have hG : Integrable G μ := (hLa.add hDa).add (hLD.const_mul 2)
    rw [show (fun x => Q x^2) = fun x => F x+G x by funext x; dsimp [Q,F,G]; ring,
      integral_add hF hG]
    have hFa : Integrable (fun x => a^2+L x^2) μ := (integrable_const _).add (hL 2)
    have hGa : Integrable (fun x => 2*a*L x+2*a*D x) μ := hLa.add hDa
    dsimp [F,G]
    rw [integral_add hFa (hD 2),integral_add (integrable_const _) (hL 2),
      integral_add hGa (hLD.const_mul 2),integral_add hLa hDa,
      integral_const_mul,integral_const_mul,integral_const_mul,hL0,hD0,hLD0,hL2,hD2,integral_const]
    simp
  change (∫ x, Q x^2 ∂μ) = a^2+B+2*C ∧ _
  refine ⟨hQ2,?_⟩
  change (∫ x, Q x^4 ∂μ) ≤ 405*(∫ x, Q x^2 ∂μ)^2
  rw [hQ2]
  have hpoint (x : ι → ℝ) : Q x^4 ≤ 27*(a^4+L x^4+D x^4) := by
    have h1 : Q x^2 ≤ 3*(a^2+L x^2+D x^2) := by
      dsimp [Q]
      nlinarith only [sq_nonneg (a-L x),sq_nonneg (a-D x),sq_nonneg (L x-D x)]
    have h2 : (a^2+L x^2+D x^2)^2 ≤ 3*(a^4+L x^4+D x^4) := by
      nlinarith only [sq_nonneg (a^2-L x^2),sq_nonneg (a^2-D x^2),sq_nonneg (L x^2-D x^2)]
    calc
      _ = (Q x^2)^2 := by ring
      _ ≤ (3*(a^2+L x^2+D x^2))^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = 9*(a^2+L x^2+D x^2)^2 := by ring
      _ ≤ _ := by linarith
  have hA : Integrable (fun x => a^4+L x^4) μ := (integrable_const _).add (hL 4)
  have hmajor : Integrable (fun x => 27*(a^4+L x^4+D x^4)) μ := (hA.add (hD 4)).const_mul _
  calc
    _ ≤ ∫ x, 27*(a^4+L x^4+D x^4) ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
        hmajor (Filter.Eventually.of_forall hpoint)
    _ = 27*(a^4+3*B^2+12*C^2+48*(∑ i, (c i)^4)) := by
      rw [integral_const_mul,integral_add hA (hD 4),integral_add (integrable_const _) (hL 4),hL4,hD4,integral_const]
      simp
      ring
    _ ≤ 27*(a^4+3*B^2+60*C^2) := by
      have hsq : ∑ i, (c i)^4 ≤ C^2 := by
        have h := Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (f:=fun i => (c i)^2) (fun _ _ => sq_nonneg _)
        simpa only [C,← pow_mul] using h
      linarith only [hsq]
    _ ≤ _ := by
      nlinarith only [sq_nonneg (a^2),sq_nonneg B,sq_nonneg C,
        mul_nonneg (sq_nonneg a) hB, mul_nonneg (sq_nonneg a) hC,mul_nonneg hB hC]
end OrientedLines
namespace OrientedLines
open MeasureTheory ProbabilityTheory Finset RealInnerProductSpace
open scoped NNReal MatrixOrder
variable {ι : Type*} [Fintype ι]

/-- Integrability of the fourth power of a diagonal Gaussian quadratic. -/
theorem integrable_gaussian_diagonal_quad_four (a : ℝ) (b c : ι → ℝ) :
    Integrable (fun x => (a+(∑ i, b i*x i)+(∑ i, c i*(x i^2-1)))^4) (standardGaussianLaw ι) := by
  let L := fun x : ι → ℝ => ∑ i, b i*x i
  let D := fun x : ι → ℝ => ∑ i, c i*(x i^2-1)
  let F := fun x => (a+L x+D x)^4
  have hL := integrable_gaussian_linear_pow b 4
  have hD := integrable_gaussian_weighted_square_pow c 4
  have hM : Integrable (fun x => 27*(a^4+L x^4+D x^4)) (standardGaussianLaw ι) :=
    (((integrable_const _).add hL).add hD).const_mul _
  refine hM.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  change ‖F x‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [F]; positivity)]
  have h1 : (a+L x+D x)^2 ≤ 3*(a^2+L x^2+D x^2) := by
    nlinarith only [sq_nonneg (a-L x),sq_nonneg (a-D x),sq_nonneg (L x-D x)]
  have h2 : (a^2+L x^2+D x^2)^2 ≤ 3*(a^4+L x^4+D x^4) := by
    nlinarith only [sq_nonneg (a^2-L x^2),sq_nonneg (a^2-D x^2),sq_nonneg (L x^2-D x^2)]
  dsimp [F]
  calc
    _ = ((a+L x+D x)^2)^2 := by ring
    _ ≤ (3*(a^2+L x^2+D x^2))^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 9*(a^2+L x^2+D x^2)^2 := by ring
    _ ≤ _ := by linarith

section GeneralQuadratic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem diagonalize_gaussian_quadratic (a : ℝ) (b : E →ₗ[ℝ] ℝ)
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) :
    ∃ (e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (a' : ℝ) (b' c' : Fin (Module.finrank ℝ E) → ℝ),
      ∀ x : Fin (Module.finrank ℝ E) → ℝ,
      a + b (∑ i, x i • e i) + ⟪∑ i, x i • e i,T (∑ i, x i • e i)⟫ =
        a'+(∑ i, b' i*x i)+(∑ i, c' i*(x i^2-1)) := by
  classical
  let e := hT.eigenvectorBasis (n:=Module.finrank ℝ E) rfl
  let c := hT.eigenvalues (n:=Module.finrank ℝ E) rfl
  refine ⟨e,a+∑ i, c i,fun i => b (e i),c,fun x => ?_⟩
  have hb : b (∑ i, x i • e i) = ∑ i, b (e i)*x i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm]
  have ht : T (∑ i, x i • e i) = ∑ i, (x i*c i) • e i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,show T (e i) = c i • e i from hT.apply_eigenvectorBasis rfl i,smul_smul]
  have horth : ∀ i j, ⟪e i,e j⟫ = if i=j then 1 else 0 :=
    orthonormal_iff_ite.mp e.orthonormal
  have hq : ⟪∑ i, x i • e i,T (∑ i, x i • e i)⟫ = ∑ i, c i*x i^2 := by
    rw [ht,sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    simp_rw [real_inner_smul_left,real_inner_smul_right,horth]
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  rw [hb,hq]
  simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
  ring

/-- The fourth-moment inequality of (gaussquad) for an arbitrary quadratic form
of a finite-dimensional standard Gaussian, obtained by orthogonal diagonalization. -/
theorem integral_stdGaussian_quad_four_le (a : ℝ) (b : E →ₗ[ℝ] ℝ)
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) :
    let Q := fun y : E => a+b y+⟪y,T y⟫
    (∫ y, (Q y)^4 ∂stdGaussian E) ≤ 405*(∫ y, (Q y)^2 ∂stdGaussian E)^2 := by
  dsimp only
  obtain ⟨e,a',b',c',he⟩ := diagonalize_gaussian_quadratic a b T hT
  let g := fun x : Fin (Module.finrank ℝ E) → ℝ => ∑ i, x i • e i
  have hg : Measurable g := by dsimp [g]; fun_prop
  let Q := fun y : E => a+b y+⟪y,T y⟫
  have hQ : Measurable Q := by
    have hb : Continuous b := b.continuous_of_finiteDimensional
    have ht : Continuous T := T.continuous_of_finiteDimensional
    exact (show Continuous Q by dsimp [Q]; fun_prop).measurable
  change (∫ y, (Q y)^4 ∂stdGaussian E) ≤ 405*(∫ y, (Q y)^2 ∂stdGaussian E)^2
  have hmap : stdGaussian E = (standardGaussianLaw (Fin (Module.finrank ℝ E))).map g :=
    stdGaussian_eq_map_pi_orthonormalBasis e
  rw [hmap,integral_map hg.aemeasurable (hQ.pow_const 4).aestronglyMeasurable,
    integral_map hg.aemeasurable (hQ.pow_const 2).aestronglyMeasurable]
  have he' : ∀ x, Q (g x) = a'+(∑ i, b' i*x i)+(∑ i, c' i*(x i^2-1)) := he
  simp_rw [he']
  exact (integral_gaussian_diagonal_quad_sq_four a' b' c').2

theorem integrable_stdGaussian_quad_four (a : ℝ) (b : E →ₗ[ℝ] ℝ)
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) :
    Integrable (fun y : E => (a+b y+⟪y,T y⟫)^4) (stdGaussian E) := by
  obtain ⟨e,a',b',c',he⟩ := diagonalize_gaussian_quadratic a b T hT
  let g := fun x : Fin (Module.finrank ℝ E) → ℝ => ∑ i, x i • e i
  have hg : Measurable g := by dsimp [g]; fun_prop
  let Q := fun y : E => a+b y+⟪y,T y⟫
  have hQ : Measurable Q := by
    have hb : Continuous b := b.continuous_of_finiteDimensional
    have ht : Continuous T := T.continuous_of_finiteDimensional
    exact (show Continuous Q by dsimp [Q]; fun_prop).measurable
  change Integrable (fun y => (Q y)^4) (stdGaussian E)
  have hmap : stdGaussian E = (standardGaussianLaw (Fin (Module.finrank ℝ E))).map g :=
    stdGaussian_eq_map_pi_orthonormalBasis e
  rw [hmap,integrable_map_measure (hQ.pow_const 4).aestronglyMeasurable hg.aemeasurable]
  have he' : ∀ x, Q (g x) = a'+(∑ i, b' i*x i)+(∑ i, c' i*(x i^2-1)) := he
  change Integrable (fun x => (Q (g x))^4) _
  simp_rw [he']
  exact integrable_gaussian_diagonal_quad_four a' b' c'
end GeneralQuadratic
end OrientedLines
namespace OrientedLines
open MeasureTheory ProbabilityTheory RealInnerProductSpace
open scoped NNReal MatrixOrder
section GeneralQuadratic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The mixed second moment in (gaussquad), for an arbitrary quadratic polynomial
and a linear form of a finite-dimensional standard Gaussian. -/
theorem integral_stdGaussian_linear_sq_mul_quad_sq_le (z : E →ₗ[ℝ] ℝ)
    (a : ℝ) (b : E →ₗ[ℝ] ℝ) (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) :
    let Q := fun y : E => a+b y+⟪y,T y⟫
    (∫ y, (z y)^2*(Q y)^2 ∂stdGaussian E) ≤
      405*(∫ y, (z y)^2 ∂stdGaussian E)*(∫ y, (Q y)^2 ∂stdGaussian E) := by
  dsimp only
  let μ := stdGaussian E
  let Q := fun y : E => a+b y+⟪y,T y⟫
  have hQ : Measurable Q := by
    have hb : Continuous b := b.continuous_of_finiteDimensional
    have ht : Continuous T := T.continuous_of_finiteDimensional
    exact (show Continuous Q by dsimp [Q]; fun_prop).measurable
  have hz : Measurable z := z.continuous_of_finiteDimensional.measurable
  have h0 : (0 : E →ₗ[ℝ] E).IsSymmetric := by intro x y; simp
  have hZ4 : Integrable (fun y => (z y)^4) μ := by
    simpa using integrable_stdGaussian_quad_four 0 z (0:E→ₗ[ℝ]E) h0
  have hQ4 : Integrable (fun y => (Q y)^4) μ := integrable_stdGaussian_quad_four a b T hT
  have hZ : MemLp (fun y => (z y)^2) 2 μ := (memLp_two_iff_integrable_sq (hz.pow_const 2).aestronglyMeasurable).2
    (by simpa only [← pow_mul] using hZ4)
  have hQ' : MemLp (fun y => (Q y)^2) 2 μ := (memLp_two_iff_integrable_sq (hQ.pow_const 2).aestronglyMeasurable).2
    (by simpa only [← pow_mul] using hQ4)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun y => sq_nonneg (z y))
    (Filter.Eventually.of_forall fun y => sq_nonneg (Q y))
    (by simpa using hZ) (by simpa using hQ')
  simp only [Real.rpow_two,← pow_mul, show (2:ℕ)*2=4 by decide, ← Real.sqrt_eq_rpow] at h
  have hZb : (∫ y, (z y)^4 ∂μ) ≤ 405*(∫ y, (z y)^2 ∂μ)^2 := by
    simpa using integral_stdGaussian_quad_four_le 0 z (0:E→ₗ[ℝ]E) h0
  have hQb : (∫ y, (Q y)^4 ∂μ) ≤ 405*(∫ y, (Q y)^2 ∂μ)^2 :=
    integral_stdGaussian_quad_four_le a b T hT
  let A := ∫ y, (z y)^2 ∂μ
  let B := ∫ y, (Q y)^2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  change _ ≤ 405*A*B
  calc
    _ ≤ Real.sqrt (∫ y, (z y)^4 ∂μ)*Real.sqrt (∫ y, (Q y)^4 ∂μ) := by
      simpa only [Real.sqrt_eq_rpow] using h
    _ ≤ Real.sqrt (405*A^2)*Real.sqrt (405*B^2) :=
      mul_le_mul (Real.sqrt_le_sqrt hZb) (Real.sqrt_le_sqrt hQb)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤405),Real.sqrt_mul (by norm_num : (0:ℝ)≤405),
        Real.sqrt_sq hA,Real.sqrt_sq hB]
      have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤405)
      nlinarith only [congrArg (fun x : ℝ => x*A*B) hs]

/-- A centered Gaussian given as a linear image of a standard Gaussian satisfies
both bounds in (gaussquad), including the case of singular covariance. -/
theorem gaussian_linear_image_quad_moments_le
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (A : E →ₗ[ℝ] F) (z : F →ₗ[ℝ] ℝ) (a : ℝ) (b : F →ₗ[ℝ] ℝ)
    (T : F →ₗ[ℝ] F) (hT : T.IsSymmetric) :
    let μ := (stdGaussian E).map A
    let Q := fun y : F => a+b y+⟪y,T y⟫
    (∫ y, (Q y)^4 ∂μ) ≤ 405*(∫ y, (Q y)^2 ∂μ)^2 ∧
      (∫ y, (z y)^2*(Q y)^2 ∂μ) ≤ 405*(∫ y, (z y)^2 ∂μ)*(∫ y, (Q y)^2 ∂μ) := by
  dsimp only
  let Q := fun y : F => a+b y+⟪y,T y⟫
  have hQ : Measurable Q := by
    have hb : Continuous b := b.continuous_of_finiteDimensional
    have ht : Continuous T := T.continuous_of_finiteDimensional
    exact (show Continuous Q by dsimp [Q]; fun_prop).measurable
  have hz : Measurable z := z.continuous_of_finiteDimensional.measurable
  have hA : Measurable A := A.continuous_of_finiteDimensional.measurable
  let S := A.adjoint.comp (T.comp A)
  have hS : S.IsSymmetric := by
    intro x y
    change ⟪A.adjoint (T (A x)),y⟫ = ⟪x,A.adjoint (T (A y))⟫
    rw [LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_right,hT]
  have hq (x : E) : Q (A x) = a+(b.comp A) x+⟪x,S x⟫ := by
    dsimp [Q,S]
    rw [LinearMap.adjoint_inner_right]
  change (∫ y, (Q y)^4 ∂(stdGaussian E).map A) ≤ 405*(∫ y, (Q y)^2 ∂(stdGaussian E).map A)^2 ∧
    (∫ y, (z y)^2*(Q y)^2 ∂(stdGaussian E).map A) ≤
      405*(∫ y, (z y)^2 ∂(stdGaussian E).map A)*(∫ y, (Q y)^2 ∂(stdGaussian E).map A)
  have hm : Measurable (fun y : F => z y^2*Q y^2) := (hz.pow_const 2).mul (hQ.pow_const 2)
  rw [integral_map hA.aemeasurable (hQ.pow_const 4).aestronglyMeasurable,
    integral_map hA.aemeasurable (hQ.pow_const 2).aestronglyMeasurable,
    integral_map hA.aemeasurable hm.aestronglyMeasurable,
    integral_map hA.aemeasurable (hz.pow_const 2).aestronglyMeasurable]
  simp_rw [hq]
  exact ⟨integral_stdGaussian_quad_four_le a (b.comp A) S hS,
    integral_stdGaussian_linear_sq_mul_quad_sq_le (z.comp A) a (b.comp A) S hS⟩
end GeneralQuadratic
end OrientedLines
namespace OrientedLines
open MeasureTheory ProbabilityTheory RealInnerProductSpace
open scoped NNReal MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Both moment estimates (gaussquad) for the multivariate centered Gaussian
measure of an arbitrary positive semidefinite covariance matrix. -/
theorem gaussquad (S : Matrix ι ι ℝ) (_hS : S.PosSemidef)
    (z : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) (a : ℝ)
    (b : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (hT : T.IsSymmetric) :
    let μ := multivariateGaussian 0 S
    let Q := fun y : EuclideanSpace ℝ ι => a+b y+⟪y,T y⟫
    (∫ y, (Q y)^4 ∂μ) ≤ 405*(∫ y, (Q y)^2 ∂μ)^2 ∧
      (∫ y, (z y)^2*(Q y)^2 ∂μ) ≤ 405*(∫ y, (z y)^2 ∂μ)*(∫ y, (Q y)^2 ∂μ) := by
  simpa only [multivariateGaussian,zero_add,ContinuousLinearMap.coe_coe] using
    gaussian_linear_image_quad_moments_le (Matrix.toEuclideanCLM (𝕜:=ℝ) (CFC.sqrt S)).toLinearMap z a b T hT
end OrientedLines
namespace OrientedLines
open MeasureTheory ProbabilityTheory RealInnerProductSpace
open scoped MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The covariance inequality for a Gaussian linear form and an affine vector,
tested against every deterministic vector. This is the matrix inequality used
for the squared projection error in Lemma 4.4. -/
theorem gaussquad_affine_vector (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (z : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) (c₀ : G)
    (C : EuclideanSpace ℝ ι →ₗ[ℝ] G) (v : G) :
    let μ := multivariateGaussian 0 S
    (∫ y, (z y)^2*⟪v,c₀+C y⟫^2 ∂μ) ≤
      405*(∫ y, (z y)^2 ∂μ)*(∫ y, ⟪v,c₀+C y⟫^2 ∂μ) := by
  let b := (innerSL ℝ v).toLinearMap.comp C
  have h := gaussquad S hS z ⟪v,c₀⟫ b 0 (by intro x y; simp)
  dsimp only at h ⊢
  simpa only [b, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    LinearMap.zero_apply, inner_zero_right, add_zero, inner_add_right] using h.2

end OrientedLines
namespace OrientedLines
open MeasureTheory ProbabilityTheory RealInnerProductSpace
open scoped MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The Gaussian projection covariance bound in the scalar-product order,
with a scalar bound on the mean square of the affine datum. -/
theorem gaussquad_affine_vector_le_norm (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (z : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) (c₀ : G)
    (C : EuclideanSpace ℝ ι →ₗ[ℝ] G) (v : G)
    (hc : Integrable (fun y => ‖c₀+C y‖^2) (multivariateGaussian 0 S)) :
    let μ := multivariateGaussian 0 S
    (∫ y, (z y)^2*⟪v,c₀+C y⟫^2 ∂μ) ≤
      405*(∫ y, (z y)^2 ∂μ)*(∫ y, ‖c₀+C y‖^2 ∂μ)*‖v‖^2 := by
  dsimp only
  have h := gaussquad_affine_vector S hS z c₀ C v
  dsimp only at h
  refine h.trans ?_
  have hbound :
      (∫ y, ⟪v,c₀+C y⟫^2 ∂multivariateGaussian 0 S) ≤
        ‖v‖^2*(∫ y, ‖c₀+C y‖^2 ∂multivariateGaussian 0 S) := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hc.const_mul _) (Filter.Eventually.of_forall fun y => ?_)
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v (c₀+C y)) 2
    simpa only [sq_abs,mul_pow] using h
  have hprod := mul_le_mul_of_nonneg_left hbound
    (show 0 ≤ 405*(∫ y, (z y)^2 ∂multivariateGaussian 0 S) by
      exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))
  exact hprod.trans_eq (by ring)

/-- Integrating the pointwise Gaussian covariance inequality against a separate
fine-field law gives the independent Gaussian projection estimate. The moment
of the fine potential enters only through its mean squared norm. -/
theorem gaussquad_affine_vector_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ₀ : Measure Ω) (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (z : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) (c₀ : G)
    (C : EuclideanSpace ℝ ι →ₗ[ℝ] G) (v : Ω → G)
    (hc : Integrable (fun y => ‖c₀+C y‖^2) (multivariateGaussian 0 S))
    (hv : Integrable (fun ω => ‖v ω‖^2) μ₀) :
    let μ := multivariateGaussian 0 S
    (∫ ω, (∫ y, (z y)^2*⟪v ω,c₀+C y⟫^2 ∂μ) ∂μ₀) ≤
      405*(∫ y, (z y)^2 ∂μ)*(∫ y, ‖c₀+C y‖^2 ∂μ)*(∫ ω, ‖v ω‖^2 ∂μ₀) := by
  dsimp only
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (hv.const_mul _) (Filter.Eventually.of_forall fun ω => ?_)
  exact gaussquad_affine_vector_le_norm S hS z c₀ C (v ω) hc

end OrientedLines
