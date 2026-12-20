module

public import Mathlib.Probability.Moments.Variance
public import OrientedLines.Analysis.TaylorBound
public import OrientedLines.Analysis.LoomisWhitney
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The replacement estimate `(ibp)`

Step 2 of Proposition 3.1 interpolates between the fine variables and a Gaussian vector of
the same covariance, and the estimate that drives the interpolation is `(ibp)`: for a
variable `ξ` supported in `[-1,1]` whose odd moments vanish, and a function `a` with three
derivatives,

`|𝐄[ξ a(ξ)] - 𝐄[ξ²] 𝐄[a'(ξ)]| ≤ (2/3) 𝐄[ξ⁴] ‖a'''‖_∞`.

The manuscript states it for a symmetric `ξ`, which is what makes the first and third
moments vanish; those two vanishings are all the proof uses, so they are the hypotheses
taken here. The proof is the manuscript's: expand `a` to third order and `a'` to first
order about the origin, so that the two main terms cancel against `𝐄[ξ²] a'(0)`, and bound
the two Taylor errors by `𝐄[ξ⁴]/6` and `𝐄[ξ²]²/2`; the bound `(𝐄[ξ²])² ≤ 𝐄[ξ⁴]`, which is
the nonnegativity of the variance of `ξ²`, combines them into `(2/3) 𝐄[ξ⁴]`.

## Main results

* `OrientedLines.sq_integral_sq_le_integral_pow_four`: `(𝐄[ξ²])² ≤ 𝐄[ξ⁴]`.
* `OrientedLines.abs_integral_mul_sub_le`: the estimate `(ibp)`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace OrientedLines

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- a function continuous on `[-1,1]` is integrable against a variable supported there: it is
bounded on the interval, and measurable along the variable through the restriction. -/
theorem integrable_comp_of_abs_le {ξ : Ω → ℝ} (hξ : Measurable ξ) (hb : ∀ ω, |ξ ω| ≤ 1)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-1:ℝ) 1)) :
    Integrable (fun ω => F (ξ ω)) μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hF
  have hr : Continuous ((Icc (-1:ℝ) 1).domRestrict F) :=
    continuousOn_iff_continuous_domRestrict.1 hF
  have hcod : Measurable fun ω => (⟨ξ ω, abs_le.1 (hb ω)⟩ : Icc (-1:ℝ) 1) := hξ.subtype_mk
  exact Integrable.of_bound ((hr.measurable.comp hcod).aestronglyMeasurable) C
    (Filter.Eventually.of_forall fun ω => hC _ (abs_le.1 (hb ω)))

/-- the square of the second moment is at most the fourth moment: the nonnegativity of the
variance of `ξ²`. -/
theorem sq_integral_sq_le_integral_pow_four {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hb : ∀ ω, |ξ ω| ≤ 1) :
    (∫ ω, ξ ω ^ 2 ∂μ) ^ 2 ≤ ∫ ω, ξ ω ^ 4 ∂μ := by
  have hmem : MemLp (fun ω => ξ ω ^ 2) 2 μ := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := fun x : ℝ => x ^ 2) (continuous_pow 2).continuousOn
    exact MemLp.of_bound (((continuous_pow 2).measurable.comp hξ).aestronglyMeasurable) C
      (Filter.Eventually.of_forall fun ω => hC _ (abs_le.1 (hb ω)))
  have hv := variance_nonneg (fun ω => ξ ω ^ 2) μ
  rw [variance_eq_sub hmem] at hv
  simp only [Pi.pow_apply] at hv
  have hfour : ∫ ω, (ξ ω ^ 2) ^ 2 ∂μ = ∫ ω, ξ ω ^ 4 ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    ring
  rw [hfour] at hv
  linarith

/-- **the replacement estimate `(ibp)`**. -/
theorem abs_integral_mul_sub_le {ξ : Ω → ℝ} (hξ : Measurable ξ) (hb : ∀ ω, |ξ ω| ≤ 1)
    (hodd1 : ∫ ω, ξ ω ∂μ = 0) (hodd3 : ∫ ω, ξ ω ^ 3 ∂μ = 0)
    {a a₁ a₂ a₃ : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt a (a₁ x) x)
    (h2 : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt a₁ (a₂ x) x)
    (h3 : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt a₂ (a₃ x) x)
    (hM : ∀ x ∈ Icc (-1:ℝ) 1, |a₃ x| ≤ M) :
    |(∫ ω, ξ ω * a (ξ ω) ∂μ) - (∫ ω, ξ ω ^ 2 ∂μ) * ∫ ω, a₁ (ξ ω) ∂μ|
      ≤ 2 / 3 * (∫ ω, ξ ω ^ 4 ∂μ) * M := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (by norm_num))
  have hmem : ∀ ω, ξ ω ∈ Icc (-1:ℝ) 1 := fun ω => abs_le.1 (hb ω)
  have hca : ContinuousOn a (Icc (-1:ℝ) 1) :=
    fun x hx => ((h1 x hx).differentiableAt.continuousAt).continuousWithinAt
  have hca1 : ContinuousOn a₁ (Icc (-1:ℝ) 1) :=
    fun x hx => ((h2 x hx).differentiableAt.continuousAt).continuousWithinAt
  set T : ℝ → ℝ := fun x => a 0 + a₁ 0 * x + a₂ 0 * x ^ 2 / 2 with hT
  set R : ℝ → ℝ := fun x => a x - T x with hR
  set R₁ : ℝ → ℝ := fun x => a₁ x - (a₁ 0 + a₂ 0 * x) with hR₁
  have hcR : ContinuousOn R (Icc (-1:ℝ) 1) := by
    rw [hR, hT]
    exact hca.sub (Continuous.continuousOn (by fun_prop))
  have hcR₁ : ContinuousOn R₁ (Icc (-1:ℝ) 1) := by
    rw [hR₁]
    exact hca1.sub (Continuous.continuousOn (by fun_prop))
  have hTay : ∀ x ∈ Icc (-1:ℝ) 1, |R x| ≤ M * |x| ^ 3 / 6 := abs_sub_taylor_le h1 h2 h3 hM
  have hTay₁ : ∀ x ∈ Icc (-1:ℝ) 1, |R₁ x| ≤ M * x ^ 2 / 2 := abs_sub_taylor_one_le h2 h3 hM
  -- integrability of every integrand in play
  have iξ : Integrable (fun ω => ξ ω) μ :=
    integrable_comp_of_abs_le hξ hb continuous_id.continuousOn
  have iξ2 : Integrable (fun ω => ξ ω ^ 2) μ :=
    integrable_comp_of_abs_le hξ hb (continuous_pow 2).continuousOn
  have iξ3 : Integrable (fun ω => ξ ω ^ 3) μ :=
    integrable_comp_of_abs_le hξ hb (continuous_pow 3).continuousOn
  have iξ4 : Integrable (fun ω => ξ ω ^ 4) μ :=
    integrable_comp_of_abs_le hξ hb (continuous_pow 4).continuousOn
  have iR : Integrable (fun ω => ξ ω * R (ξ ω)) μ :=
    integrable_comp_of_abs_le (F := fun x => x * R x) hξ hb
      (continuousOn_id.mul hcR)
  have iR₁ : Integrable (fun ω => R₁ (ξ ω)) μ := integrable_comp_of_abs_le hξ hb hcR₁
  have ia : Integrable (fun ω => ξ ω * a (ξ ω)) μ :=
    integrable_comp_of_abs_le (F := fun x => x * a x) hξ hb
      (continuousOn_id.mul hca)
  have ia1 : Integrable (fun ω => a₁ (ξ ω)) μ := integrable_comp_of_abs_le hξ hb hca1
  -- the first expansion
  have hsplit : (∫ ω, ξ ω * a (ξ ω) ∂μ)
      = a₁ 0 * (∫ ω, ξ ω ^ 2 ∂μ) + ∫ ω, ξ ω * R (ξ ω) ∂μ := by
    have hpt : ∀ ω, ξ ω * a (ξ ω)
        = (a 0 * ξ ω + a₁ 0 * ξ ω ^ 2 + a₂ 0 / 2 * ξ ω ^ 3) + ξ ω * R (ξ ω) := by
      intro ω; simp only [hR, hT]; ring
    have i12 : Integrable (fun ω => a 0 * ξ ω + a₁ 0 * ξ ω ^ 2) μ :=
      (iξ.const_mul (a 0)).add (iξ2.const_mul (a₁ 0))
    have i123 : Integrable
        (fun ω => a 0 * ξ ω + a₁ 0 * ξ ω ^ 2 + a₂ 0 / 2 * ξ ω ^ 3) μ :=
      i12.add (iξ3.const_mul (a₂ 0 / 2))
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add i123 iR, integral_add i12 (iξ3.const_mul (a₂ 0 / 2)),
      integral_add (iξ.const_mul (a 0)) (iξ2.const_mul (a₁ 0)),
      integral_const_mul (a 0), integral_const_mul (a₁ 0),
      integral_const_mul (a₂ 0 / 2), hodd1, hodd3]
    ring
  -- the second expansion
  have hsplit₁ : (∫ ω, a₁ (ξ ω) ∂μ) = a₁ 0 + ∫ ω, R₁ (ξ ω) ∂μ := by
    have hpt : ∀ ω, a₁ (ξ ω) = (a₁ 0 + a₂ 0 * ξ ω) + R₁ (ξ ω) := by
      intro ω; simp only [hR₁]; ring
    have ic : Integrable (fun _ : Ω => a₁ 0) μ := integrable_const _
    have i12 : Integrable (fun ω => a₁ 0 + a₂ 0 * ξ ω) μ := ic.add (iξ.const_mul (a₂ 0))
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add i12 iR₁, integral_add ic (iξ.const_mul (a₂ 0)),
      integral_const_mul (a₂ 0), hodd1, integral_const]
    simp
  -- the two main terms cancel
  have hkey : (∫ ω, ξ ω * a (ξ ω) ∂μ) - (∫ ω, ξ ω ^ 2 ∂μ) * ∫ ω, a₁ (ξ ω) ∂μ
      = (∫ ω, ξ ω * R (ξ ω) ∂μ) - (∫ ω, ξ ω ^ 2 ∂μ) * ∫ ω, R₁ (ξ ω) ∂μ := by
    rw [hsplit, hsplit₁]; ring
  -- the cubic error
  have hbdR : |∫ ω, ξ ω * R (ξ ω) ∂μ| ≤ M / 6 * ∫ ω, ξ ω ^ 4 ∂μ := by
    have hpt : ∀ ω, |ξ ω * R (ξ ω)| ≤ M / 6 * ξ ω ^ 4 := by
      intro ω
      have h := hTay _ (hmem ω)
      have habs : |ξ ω| ^ 4 = ξ ω ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      calc |ξ ω * R (ξ ω)| = |ξ ω| * |R (ξ ω)| := abs_mul _ _
        _ ≤ |ξ ω| * (M * |ξ ω| ^ 3 / 6) := by gcongr
        _ = M / 6 * |ξ ω| ^ 4 := by ring
        _ = M / 6 * ξ ω ^ 4 := by rw [habs]
    calc |∫ ω, ξ ω * R (ξ ω) ∂μ| ≤ ∫ ω, |ξ ω * R (ξ ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, M / 6 * ξ ω ^ 4 ∂μ :=
          integral_mono iR.abs (iξ4.const_mul _) hpt
      _ = M / 6 * ∫ ω, ξ ω ^ 4 ∂μ := integral_const_mul _ _
  -- the quadratic error
  have hbdR₁ : |∫ ω, R₁ (ξ ω) ∂μ| ≤ M / 2 * ∫ ω, ξ ω ^ 2 ∂μ := by
    have hpt : ∀ ω, |R₁ (ξ ω)| ≤ M / 2 * ξ ω ^ 2 := by
      intro ω
      have h := hTay₁ _ (hmem ω)
      calc |R₁ (ξ ω)| ≤ M * ξ ω ^ 2 / 2 := h
        _ = M / 2 * ξ ω ^ 2 := by ring
    calc |∫ ω, R₁ (ξ ω) ∂μ| ≤ ∫ ω, |R₁ (ξ ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, M / 2 * ξ ω ^ 2 ∂μ := integral_mono iR₁.abs (iξ2.const_mul _) hpt
      _ = M / 2 * ∫ ω, ξ ω ^ 2 ∂μ := integral_const_mul _ _
  -- assemble
  have hsq : (0:ℝ) ≤ ∫ ω, ξ ω ^ 2 ∂μ :=
    integral_nonneg fun ω => by positivity
  have hcs := sq_integral_sq_le_integral_pow_four (μ := μ) hξ hb
  rw [hkey]
  calc |(∫ ω, ξ ω * R (ξ ω) ∂μ) - (∫ ω, ξ ω ^ 2 ∂μ) * ∫ ω, R₁ (ξ ω) ∂μ|
      ≤ |∫ ω, ξ ω * R (ξ ω) ∂μ| + |(∫ ω, ξ ω ^ 2 ∂μ) * ∫ ω, R₁ (ξ ω) ∂μ| := abs_sub _ _
    _ = |∫ ω, ξ ω * R (ξ ω) ∂μ| + (∫ ω, ξ ω ^ 2 ∂μ) * |∫ ω, R₁ (ξ ω) ∂μ| := by
        rw [abs_mul, abs_of_nonneg hsq]
    _ ≤ M / 6 * (∫ ω, ξ ω ^ 4 ∂μ) + (∫ ω, ξ ω ^ 2 ∂μ) * (M / 2 * ∫ ω, ξ ω ^ 2 ∂μ) := by
        gcongr
    _ = M / 6 * (∫ ω, ξ ω ^ 4 ∂μ) + M / 2 * (∫ ω, ξ ω ^ 2 ∂μ) ^ 2 := by ring
    _ ≤ M / 6 * (∫ ω, ξ ω ^ 4 ∂μ) + M / 2 * (∫ ω, ξ ω ^ 4 ∂μ) := by gcongr
    _ = 2 / 3 * (∫ ω, ξ ω ^ 4 ∂μ) * M := by ring

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable (v : ℝ≥0)

/-- The derivative of the centered Gaussian moment-generating function. -/
theorem deriv_mgf_gaussian_centered (t : ℝ) :
    deriv (mgf id (gaussianReal 0 v)) t = (v:ℝ)*t*mgf id (gaussianReal 0 v) t := by
  rw [mgf_id_gaussianReal]
  have h : HasDerivAt (fun t : ℝ => 0*t+(v:ℝ)*t^2/2) ((v:ℝ)*t) t := by
    convert (((hasDerivAt_pow 2 t).const_mul (v:ℝ)).div_const 2).const_add 0 using 1 <;> try rfl
    · funext s; ring
    · norm_num; ring
  simpa only [mul_comm] using h.exp.deriv

theorem hasDerivAt_iteratedDeriv_gaussian (n : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv n (mgf id (gaussianReal 0 v)))
      (iteratedDeriv (n+1) (mgf id (gaussianReal 0 v)) t) t := by
  rw [iteratedDeriv_succ]
  exact (differentiableAt_iteratedDeriv_mgf (X := id) (μ := gaussianReal 0 v)
    (v := t) (by simp [integrableExpSet_id_gaussianReal]) n).hasDerivAt

/-- Recurrence for derivatives of the Gaussian moment-generating function,
obtained by differentiating f'=vtf. -/
theorem iteratedDeriv_mgf_gaussian_recurrence (n : ℕ) :
    iteratedDeriv (n+2) (mgf id (gaussianReal 0 v)) = fun t =>
      (v:ℝ)*(t*iteratedDeriv (n+1) (mgf id (gaussianReal 0 v)) t+
        ((n+1:ℕ):ℝ)*iteratedDeriv n (mgf id (gaussianReal 0 v)) t) := by
  let f := mgf id (gaussianReal 0 v)
  have hd (k : ℕ) (t : ℝ) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f t) t :=
    hasDerivAt_iteratedDeriv_gaussian v k t
  change iteratedDeriv (n+2) f = fun t =>
      (v:ℝ)*(t*iteratedDeriv (n+1) f t+((n+1:ℕ):ℝ)*iteratedDeriv n f t)
  induction n with
  | zero =>
    funext t
    have h1 : iteratedDeriv 1 f = fun t => (v:ℝ)*(t*f t) := by
      funext t
      rw [show (1:ℕ)=0+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero]
      exact (deriv_mgf_gaussian_centered v t).trans (by dsimp [f]; ring)
    have h := ((hasDerivAt_id t).mul (hd 0 t)).const_mul (v:ℝ)
    have hh : HasDerivAt (fun t => (v:ℝ)*(t*f t))
        ((v:ℝ)*(t*iteratedDeriv 1 f t+f t)) t := by
      convert h using 1 <;> try rfl
      simp only [iteratedDeriv_zero,id_eq,one_mul]
      ring
    calc
      iteratedDeriv (0+2) f t = deriv (iteratedDeriv 1 f) t := by
        rw [show (0+2:ℕ)=1+1 by decide,iteratedDeriv_succ]
      _ = deriv (fun t => (v:ℝ)*(t*f t)) t := congrArg (fun g => deriv g t) h1
      _ = _ := by rw [hh.deriv]; simp only [Nat.zero_add,Nat.cast_one,one_mul,iteratedDeriv_zero]
  | succ n ih =>
    funext t
    have h1 := (hasDerivAt_id t).mul (hd (n+1) t)
    have h2 := (hd n t).const_mul ((n+1:ℕ):ℝ)
    have h := (h1.add h2).const_mul (v:ℝ)
    have hh : HasDerivAt (fun t => (v:ℝ)*(t*iteratedDeriv (n+1) f t+
        ((n+1:ℕ):ℝ)*iteratedDeriv n f t))
        ((v:ℝ)*(t*iteratedDeriv (n+2) f t+((n+2:ℕ):ℝ)*iteratedDeriv (n+1) f t)) t := by
      convert h using 1 <;> try rfl
      simp only [id_eq,one_mul, Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
      ring
    calc
      iteratedDeriv (n.succ+2) f t = deriv (iteratedDeriv (n+2) f) t := by
        rw [show n.succ+2=n+2+1 by omega,iteratedDeriv_succ]
      _ = deriv (fun t => (v:ℝ)*(t*iteratedDeriv (n+1) f t+
          ((n+1:ℕ):ℝ)*iteratedDeriv n f t)) t := congrArg (fun g => deriv g t) ih
      _ = _ := by rw [hh.deriv]

/-- Gaussian moment integration by parts for monomials. -/
theorem integral_gaussian_pow_succ_succ (n : ℕ) :
    ∫ x, x^(n+2) ∂gaussianReal 0 v =
      ((n+1:ℕ):ℝ)*(v:ℝ)*∫ x, x^n ∂gaussianReal 0 v := by
  have h : 0 ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by simp
  have h1 := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v) h (n+2)
  have h2 := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v) h n
  change iteratedDeriv (n+2) (mgf id (gaussianReal 0 v)) 0 = _ at h1
  have hr := congrFun (iteratedDeriv_mgf_gaussian_recurrence v n) 0
  rw [h1,h2,zero_mul,zero_add] at hr
  simpa [mul_comm,mul_left_comm,mul_assoc] using hr

theorem integrable_gaussian_pow (n : ℕ) :
    Integrable (fun x : ℝ => x^n) (gaussianReal 0 v) := by
  have h : 0 ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by simp
  exact integrable_pow_of_mem_interior_integrableExpSet h n

/-- Integration by parts for an arbitrary finite polynomial, in coefficient form. -/
theorem integral_gaussian_poly_ibp (S : Finset ℕ) (c : ℕ → ℝ) :
    ∫ x, x*(∑ k ∈ S, c k*x^k) ∂gaussianReal 0 v =
      (v:ℝ)*∫ x, (∑ k ∈ S, c k*(k:ℝ)*x^(k-1)) ∂gaussianReal 0 v := by
  have hi (k : ℕ) : Integrable (fun x : ℝ => c k*x^(k+1)) (gaussianReal 0 v) :=
    (integrable_gaussian_pow v _).const_mul _
  have hj (k : ℕ) : Integrable (fun x : ℝ => c k*(k:ℝ)*x^(k-1)) (gaussianReal 0 v) :=
    (integrable_gaussian_pow v _).const_mul _
  have hleft : (fun x : ℝ => x*(∑ k ∈ S, c k*x^k)) = fun x => ∑ k ∈ S, c k*x^(k+1) := by
    funext x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
  rw [hleft,integral_finsetSum _ (fun k _ => hi k),integral_finsetSum _ (fun k _ => hj k),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_const_mul,integral_const_mul]
  cases k with
  | zero =>
    simp
  | succ k =>
    rw [show k.succ+1=k+2 by omega,integral_gaussian_pow_succ_succ v k]
    simp only [Nat.succ_sub_one,Nat.cast_succ]
    ring
end OrientedLines

namespace OrientedLines
open Set

/-- Four coarse coefficients in the zero-derivative remainder of
Proposition 3.1 contribute two powers of the largest coefficient. -/
theorem sum_abs_four_coeff_le {ι : Type*} (S : Finset ι) (a b c d : ι → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (ha : ∑ i ∈ S, (a i)^2 ≤ 1) (hb : ∑ i ∈ S, (b i)^2 ≤ 1)
    (hc : ∀ i ∈ S, |c i| ≤ ε) (hd : ∀ i ∈ S, |d i| ≤ ε) :
    ∑ i ∈ S, |a i*b i*c i*d i| ≤ ε^2 := by
  have hab := sum_mul_le_sqrt_mul_sqrt S (fun i => |a i|) (fun i => |b i|)
    (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
  simp only [sq_abs] at hab
  have hab' : ∑ i ∈ S, |a i| * |b i| ≤ 1 := hab.trans (by
    calc
      _ ≤ Real.sqrt 1*Real.sqrt 1 := mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by simp)
  calc
    _ ≤ ∑ i ∈ S, ε^2*(|a i| * |b i|) := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [abs_mul]
      calc
        _ ≤ |a i| * |b i| * ε * ε := by gcongr <;> first | exact hc i hi | exact hd i hi
        _ = _ := by ring
    _ = ε^2*(∑ i ∈ S, |a i| * |b i|) := by rw [Finset.mul_sum]
    _ ≤ ε^2*1 := mul_le_mul_of_nonneg_left hab' (sq_nonneg _)
    _ = _ := mul_one _

/-- Three coarse coefficients in the first-derivative remainder. -/
theorem sum_abs_three_coeff_response_le {ι : Type*} (S : Finset ι) (a b c D : ι → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (ha : ∑ i ∈ S, (a i)^2 ≤ 1)
    (hb : ∀ i ∈ S, |b i| ≤ ε) (hc : ∀ i ∈ S, |c i| ≤ ε) :
    ∑ i ∈ S, |a i*b i*c i*D i| ≤ ε^2*Real.sqrt (∑ i ∈ S, (D i)^2) := by
  have h := sum_mul_le_sqrt_mul_sqrt S (fun i => |a i|) (fun i => |D i|)
    (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
  simp only [sq_abs] at h
  have h' : ∑ i ∈ S, |a i| * |D i| ≤ Real.sqrt (∑ i ∈ S, (D i)^2) :=
    h.trans (by
      calc
        _ ≤ Real.sqrt 1*Real.sqrt (∑ i ∈ S, (D i)^2) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha) (Real.sqrt_nonneg _)
        _ = _ := by simp)
  calc
    _ ≤ ∑ i ∈ S, ε^2*(|a i| * |D i|) := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [abs_mul]
      calc
        _ ≤ |a i| * ε * ε * |D i| := by gcongr <;> first | exact hb i hi | exact hc i hi
        _ = _ := by ring
    _ = ε^2*(∑ i ∈ S, |a i| * |D i|) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (sq_nonneg _)

/-- The second-derivative remainder carries two largest-coefficient factors. -/
theorem sum_abs_two_coeff_response_le {ι : Type*} (S : Finset ι) (a b D : ι → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (ha : ∀ i ∈ S, |a i| ≤ ε) (hb : ∀ i ∈ S, |b i| ≤ ε) :
    ∑ i ∈ S, |a i*b i*D i| ≤ ε^2*(∑ i ∈ S, |D i|) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul,abs_mul,pow_two]
  gcongr <;> first | exact ha i hi | exact hb i hi

/-- The third-derivative remainder carries one largest-coefficient factor. -/
theorem sum_abs_one_coeff_response_le {ι : Type*} (S : Finset ι) (a D : ι → ℝ)
    {ε : ℝ} (ha : ∀ i ∈ S, |a i| ≤ ε) :
    ∑ i ∈ S, |a i*D i| ≤ ε*(∑ i ∈ S, |D i|) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ha i hi) (abs_nonneg _)

/-- The endpoint estimate used in Step 2 of Proposition 3.1. Substituting
t=s² removes the integrable t^{-1/2} singularity, so no differentiability
at either endpoint is required. -/
theorem abs_endpoint_sub_le_of_deriv_inv_sqrt {f : ℝ → ℝ} {C : ℝ}
    (_hC : 0 ≤ C) (hf : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo 0 1, DifferentiableAt ℝ f t)
    (hb : ∀ t ∈ Ioo 0 1, |deriv f t| ≤ C/Real.sqrt t) :
    |f 1-f 0| ≤ 2*C := by
  let g : ℝ → ℝ := fun s => f (s^2)
  have hmap : MapsTo (fun s : ℝ => s^2) (Icc 0 1) (Icc 0 1) := by
    intro s hs
    exact ⟨sq_nonneg _,pow_le_one₀ hs.1 hs.2⟩
  have hgc : ContinuousOn g (Icc 0 1) := hf.comp (continuous_pow 2).continuousOn hmap
  have hmap' (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : s^2 ∈ Ioo 0 1 :=
    ⟨sq_pos_of_pos hs.1,pow_lt_one₀ hs.1.le hs.2 (by decide)⟩
  have hg (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      HasDerivAt g (deriv f (s^2)*(2*s)) s := by
    have hp : HasDerivAt (fun t : ℝ => t^2) (2*s) s := by
      convert hasDerivAt_pow 2 s using 1 <;> try rfl
      norm_num
    have h := (hd (s^2) (hmap' s hs)).hasDerivAt.comp (h := fun t : ℝ => t^2) s hp
    exact h
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope g (fun s => deriv f (s^2)*(2*s))
    (by norm_num : (0:ℝ)<1) hgc hg
  have hs0 := hs.1
  have hbound := hb _ (hmap' s hs)
  rw [Real.sqrt_sq hs0.le] at hbound
  have hh : |deriv f (s^2)*(2*s)| ≤ 2*C := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*s)]
    calc
      _ ≤ (C/s)*(2*s) := mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = _ := by field_simp
  rw [h] at hh
  simpa [g] using hh
end OrientedLines
