module

public import OrientedLines.Model.EnvironmentProcess
public import OrientedLines.Model.Ergodicity

/-!
# The Dirichlet form of the environment process

The generator `𝒢` of the environment seen from the walker splits, by
`OrientedLines.envGenerator_eq`, into a symmetric part `-H` and an antisymmetric drift part.
Against a bounded measurable test function the drift part integrates to zero, so

`∫ f · 𝒢f = -½ ∑_i ∫ (τ_{e_i} f - f)²`.

This is the dissipativity of the generator used in Section 2.1 of the manuscript (the display
`(dirform)` at line 485): `𝒢` is non-positive on `L²(ℙ)`, and its Dirichlet form is the sum of
the squared discrete gradients along the three coordinate directions.

The two halves are proved separately: `OrientedLines.integral_drift_term` kills the drift part
by the translation invariance of the law recorded in
`OrientedLines.integral_drift_mul_translate`, and `OrientedLines.integral_mul_laplacian`
evaluates the symmetric part.

Together with the ergodicity of the translation action this gives the ergodicity of the
environment process (`OrientedLines.ae_eq_const_of_integral_mul_envGenerator_eq_zero`): a
bounded measurable `f` with `∫ f · 𝒢f = 0` has vanishing discrete gradients, hence is
invariant under the three unit translations, hence is almost everywhere constant.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace OrientedLines

noncomputable section

variable {dfix : ℕ}

/-- A bound `|f| ≤ C` forces `0 ≤ C`. -/
theorem zero_le_of_abs_le {f : Environment dfix → ℝ} {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) : 0 ≤ C :=
  le_trans (abs_nonneg _) (hC (fun _ _ => true))

/-- A backward translate inside a product may be turned into a forward one. -/
theorem integral_mul_translate_neg {f : Environment dfix → ℝ} (i : Axis) (hf : Measurable f) :
    ∫ ω, f ω * f (translate (-unitVec i) ω) ∂environmentLaw dfix
      = ∫ ω, f (translate (unitVec i) ω) * f ω ∂environmentLaw dfix := by
  have hgm : Measurable (fun ω : Environment dfix => f ω * f (translate (-unitVec i) ω)) :=
    hf.mul (hf.comp (measurable_translate (-unitVec i)))
  have h := integral_translate (dfix := dfix) (unitVec i) hgm
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  show f (translate (unitVec i) ω) * f (translate (-unitVec i) (translate (unitVec i) ω)) = _
  rw [translate_neg_translate]

/-- **The drift part of the generator does not contribute to the Dirichlet form.** -/
theorem integral_drift_term {f : Environment dfix → ℝ} {C : ℝ} (i : Axis) (hf : Measurable f)
    (hC : ∀ ω, |f ω| ≤ C) :
    ∫ ω, f ω * ((drift ω 0 i : ℝ) *
        (f (translate (unitVec i) ω) - f (translate (-unitVec i) ω))) ∂environmentLaw dfix = 0 := by
  have hC0 : 0 ≤ C := zero_le_of_abs_le hC
  have hdm : Measurable (fun ω : Environment dfix => (drift ω 0 i : ℝ)) :=
    Int.cast_continuous.measurable.comp (measurable_drift 0 i)
  have hdb : ∀ ω : Environment dfix, |(drift ω 0 i : ℝ)| ≤ 1 := by
    intro ω; rcases drift_eq ω 0 i with h | h | h <;> simp [h]
  have hgm : Measurable (fun ω : Environment dfix => f ω * f (translate (-unitVec i) ω)) :=
    hf.mul (hf.comp (measurable_translate (-unitVec i)))
  have hA : Measurable (fun ω : Environment dfix =>
      f ω * ((drift ω 0 i : ℝ) * f (translate (unitVec i) ω))) :=
    hf.mul (hdm.mul (hf.comp (measurable_translate (unitVec i))))
  have hB : Measurable (fun ω : Environment dfix =>
      (drift ω 0 i : ℝ) * (f ω * f (translate (-unitVec i) ω))) := hdm.mul hgm
  have hbdA : ∀ ω : Environment dfix,
      |f ω * ((drift ω 0 i : ℝ) * f (translate (unitVec i) ω))| ≤ C * (1 * C) := by
    intro ω
    rw [abs_mul, abs_mul]
    exact mul_le_mul (hC ω) (mul_le_mul (hdb ω) (hC _) (abs_nonneg _) zero_le_one)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC0
  have hbdB : ∀ ω : Environment dfix,
      |(drift ω 0 i : ℝ) * (f ω * f (translate (-unitVec i) ω))| ≤ 1 * (C * C) := by
    intro ω
    rw [abs_mul, abs_mul]
    exact mul_le_mul (hdb ω) (mul_le_mul (hC ω) (hC _) (abs_nonneg _) hC0)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
  have hsplit : ∫ ω, f ω * ((drift ω 0 i : ℝ) *
      (f (translate (unitVec i) ω) - f (translate (-unitVec i) ω))) ∂environmentLaw dfix
      = (∫ ω, f ω * ((drift ω 0 i : ℝ) * f (translate (unitVec i) ω)) ∂environmentLaw dfix)
        - ∫ ω, (drift ω 0 i : ℝ) * (f ω * f (translate (-unitVec i) ω))
            ∂environmentLaw dfix := by
    rw [← integral_sub (integrable_of_bounded hA hbdA) (integrable_of_bounded hB hbdB)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
  have hs : (spatialJump (i, true) : Lattice) = unitVec i := by simp [spatialJump, sgn]
  have h := integral_drift_mul_translate (dfix := dfix) i true hgm
  rw [hs] at h
  have hleft : ∫ ω, f ω * ((drift ω 0 i : ℝ) * f (translate (unitVec i) ω))
      ∂environmentLaw dfix
      = ∫ ω, (drift ω 0 i : ℝ) *
        ((fun ω => f ω * f (translate (-unitVec i) ω)) (translate (unitVec i) ω))
        ∂environmentLaw dfix := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    show _ = (drift ω 0 i : ℝ) *
      (f (translate (unitVec i) ω) * f (translate (-unitVec i) (translate (unitVec i) ω)))
    rw [translate_neg_translate]
    ring
  rw [hsplit, hleft, h, sub_self]

/-- The second moment of a bounded function is invariant under translations. -/
theorem integral_sq_translate {f : Environment dfix → ℝ} (x : Lattice) (hf : Measurable f) :
    ∫ ω, f (translate x ω) ^ 2 ∂environmentLaw dfix
      = ∫ ω, f ω ^ 2 ∂environmentLaw dfix :=
  integral_translate x (hf.pow_const 2)

/-- **The symmetric part of the generator gives the squared discrete gradients.** -/
theorem integral_mul_laplacian {f : Environment dfix → ℝ} {C : ℝ} (hf : Measurable f)
    (hC : ∀ ω, |f ω| ≤ C) :
    ∫ ω, f ω * laplacian f ω ∂environmentLaw dfix
      = (∑ i : Axis, ∫ ω, (f (translate (unitVec i) ω) - f ω) ^ 2 ∂environmentLaw dfix) / 2 := by
  have hC0 : 0 ≤ C := zero_le_of_abs_le hC
  have hsq : Integrable (fun ω : Environment dfix => f ω ^ 2) (environmentLaw dfix) :=
    integrable_of_bounded (hf.pow_const 2) (C := C * C) (fun ω => by
      rw [sq, abs_mul]; exact mul_le_mul (hC ω) (hC ω) (abs_nonneg _) hC0)
  have hcross : ∀ x : Lattice, Integrable
      (fun ω : Environment dfix => f ω * f (translate x ω)) (environmentLaw dfix) := by
    intro x
    exact integrable_of_bounded (hf.mul (hf.comp (measurable_translate x))) (C := C * C)
      (fun ω => by rw [abs_mul]; exact mul_le_mul (hC ω) (hC _) (abs_nonneg _) hC0)
  have hkey : ∀ i : Axis,
      ∫ ω, f ω * (2 * f ω - f (translate (unitVec i) ω) - f (translate (-unitVec i) ω))
        ∂environmentLaw dfix
      = ∫ ω, (f (translate (unitVec i) ω) - f ω) ^ 2 ∂environmentLaw dfix := by
    intro i
    have e1 : ∫ ω, f ω * (2 * f ω - f (translate (unitVec i) ω) - f (translate (-unitVec i) ω))
          ∂environmentLaw dfix
        = 2 * (∫ ω, f ω ^ 2 ∂environmentLaw dfix)
          - (∫ ω, f ω * f (translate (unitVec i) ω) ∂environmentLaw dfix)
          - ∫ ω, f ω * f (translate (-unitVec i) ω) ∂environmentLaw dfix := by
      have h1 : ∫ ω, (f ω * (2 * f ω) - f ω * f (translate (unitVec i) ω)
            - f ω * f (translate (-unitVec i) ω)) ∂environmentLaw dfix
          = (∫ ω, (f ω * (2 * f ω) - f ω * f (translate (unitVec i) ω)) ∂environmentLaw dfix)
            - ∫ ω, f ω * f (translate (-unitVec i) ω) ∂environmentLaw dfix :=
        integral_sub ((hsq.const_mul 2).congr
          (Filter.Eventually.of_forall fun ω => by ring) |>.sub (hcross (unitVec i)))
          (hcross (-unitVec i))
      have h2 : ∫ ω, (f ω * (2 * f ω) - f ω * f (translate (unitVec i) ω)) ∂environmentLaw dfix
          = (∫ ω, f ω * (2 * f ω) ∂environmentLaw dfix)
            - ∫ ω, f ω * f (translate (unitVec i) ω) ∂environmentLaw dfix :=
        integral_sub ((hsq.const_mul 2).congr
          (Filter.Eventually.of_forall fun ω => by ring)) (hcross (unitVec i))
      have h3 : ∫ ω, f ω * (2 * f ω) ∂environmentLaw dfix
          = 2 * ∫ ω, f ω ^ 2 ∂environmentLaw dfix := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
      calc _ = ∫ ω, (f ω * (2 * f ω) - f ω * f (translate (unitVec i) ω)
            - f ω * f (translate (-unitVec i) ω)) ∂environmentLaw dfix :=
            integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
        _ = _ := by rw [h1, h2, h3]
    have e2 : ∫ ω, f ω * f (translate (-unitVec i) ω) ∂environmentLaw dfix
        = ∫ ω, f ω * f (translate (unitVec i) ω) ∂environmentLaw dfix := by
      rw [integral_mul_translate_neg i hf]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
    have e3 : ∫ ω, (f (translate (unitVec i) ω) - f ω) ^ 2 ∂environmentLaw dfix
        = 2 * (∫ ω, f ω ^ 2 ∂environmentLaw dfix)
          - 2 * ∫ ω, f ω * f (translate (unitVec i) ω) ∂environmentLaw dfix := by
      have hexp : ∀ ω : Environment dfix, (f (translate (unitVec i) ω) - f ω) ^ 2
          = f (translate (unitVec i) ω) ^ 2 + f ω ^ 2
            - 2 * (f ω * f (translate (unitVec i) ω)) := by intro ω; ring
      have hint1 : Integrable (fun ω : Environment dfix => f (translate (unitVec i) ω) ^ 2)
          (environmentLaw dfix) :=
        integrable_of_bounded ((hf.comp (measurable_translate (unitVec i))).pow_const 2)
          (C := C * C) (fun ω => by
            rw [sq, abs_mul]; exact mul_le_mul (hC _) (hC _) (abs_nonneg _) hC0)
      have hadd : Integrable
          (fun ω : Environment dfix => f (translate (unitVec i) ω) ^ 2 + f ω ^ 2)
          (environmentLaw dfix) := hint1.add hsq
      have hstep : ∫ ω, (f (translate (unitVec i) ω) ^ 2 + f ω ^ 2
            - 2 * (f ω * f (translate (unitVec i) ω))) ∂environmentLaw dfix
          = (∫ ω, (f (translate (unitVec i) ω) ^ 2 + f ω ^ 2) ∂environmentLaw dfix)
            - ∫ ω, 2 * (f ω * f (translate (unitVec i) ω)) ∂environmentLaw dfix :=
        integral_sub hadd ((hcross (unitVec i)).const_mul 2)
      have hstep2 : ∫ ω, (f (translate (unitVec i) ω) ^ 2 + f ω ^ 2) ∂environmentLaw dfix
          = (∫ ω, f (translate (unitVec i) ω) ^ 2 ∂environmentLaw dfix)
            + ∫ ω, f ω ^ 2 ∂environmentLaw dfix := integral_add hint1 hsq
      rw [integral_congr_ae (Filter.Eventually.of_forall hexp), hstep, hstep2,
        integral_sq_translate (unitVec i) hf, integral_const_mul]
      ring
    rw [e1, e2, e3]
    ring
  have hre : ∀ ω : Environment dfix, f ω * laplacian f ω
      = (∑ i : Axis, f ω *
          (2 * f ω - f (translate (unitVec i) ω) - f (translate (-unitVec i) ω))) / 2 := by
    intro ω
    unfold laplacian
    rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hre), integral_div, integral_finsetSum]
  · congr 1
    exact Finset.sum_congr rfl fun i _ => hkey i
  · intro i _
    exact (integrable_of_bounded (hf.mul (((hf.const_mul 2).sub
      (hf.comp (measurable_translate (unitVec i)))).sub
      (hf.comp (measurable_translate (-unitVec i))))) (C := C * (4 * C))
      (fun ω => by
        rw [abs_mul]
        refine mul_le_mul (hC ω) ?_ (abs_nonneg _) hC0
        have h1 := abs_le.mp (hC ω)
        have h2 := abs_le.mp (hC (translate (unitVec i) ω))
        have h3 := abs_le.mp (hC (translate (-unitVec i) ω))
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]))

/-- Each summand of `f · Hf` is integrable when `f` is bounded. -/
theorem integrable_mul_laplacian_term {f : Environment dfix → ℝ} {C : ℝ} (i : Axis)
    (hf : Measurable f) (hC : ∀ ω, |f ω| ≤ C) :
    Integrable (fun ω : Environment dfix => f ω *
      (2 * f ω - f (translate (unitVec i) ω) - f (translate (-unitVec i) ω)))
      (environmentLaw dfix) := by
  have hC0 : 0 ≤ C := zero_le_of_abs_le hC
  refine integrable_of_bounded (hf.mul (((hf.const_mul 2).sub
    (hf.comp (measurable_translate (unitVec i)))).sub
    (hf.comp (measurable_translate (-unitVec i))))) (C := C * (4 * C)) (fun ω => ?_)
  rw [abs_mul]
  refine mul_le_mul (hC ω) ?_ (abs_nonneg _) hC0
  have h1 := abs_le.mp (hC ω)
  have h2 := abs_le.mp (hC (translate (unitVec i) ω))
  have h3 := abs_le.mp (hC (translate (-unitVec i) ω))
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- Each summand of the drift part of `f · 𝒢f` is integrable when `f` is bounded. -/
theorem integrable_drift_term {f : Environment dfix → ℝ} {C : ℝ} (i : Axis)
    (hf : Measurable f) (hC : ∀ ω, |f ω| ≤ C) :
    Integrable (fun ω : Environment dfix => f ω * ((drift ω 0 i : ℝ) *
      (f (translate (unitVec i) ω) - f (translate (-unitVec i) ω)))) (environmentLaw dfix) := by
  have hC0 : 0 ≤ C := zero_le_of_abs_le hC
  have hdm : Measurable (fun ω : Environment dfix => (drift ω 0 i : ℝ)) :=
    Int.cast_continuous.measurable.comp (measurable_drift 0 i)
  have hdb : ∀ ω : Environment dfix, |(drift ω 0 i : ℝ)| ≤ 1 := by
    intro ω; rcases drift_eq ω 0 i with h | h | h <;> simp [h]
  refine integrable_of_bounded (hf.mul (hdm.mul ((hf.comp (measurable_translate (unitVec i))).sub
    (hf.comp (measurable_translate (-unitVec i)))))) (C := C * (1 * (2 * C))) (fun ω => ?_)
  rw [abs_mul, abs_mul]
  refine mul_le_mul (hC ω) (mul_le_mul (hdb ω) ?_ (abs_nonneg _) zero_le_one)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC0
  have h2 := abs_le.mp (hC (translate (unitVec i) ω))
  have h3 := abs_le.mp (hC (translate (-unitVec i) ω))
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- **The Dirichlet form of the environment process.** For every bounded measurable `f`,

`∫ f · 𝒢f dℙ = -½ ∑_i ∫ (τ_{e_i} f - f)² dℙ`.

In particular `𝒢` is non-positive, which is the dissipativity used in Section 2.1 of the
manuscript (the display `(dirform)` at line 485). -/
theorem integral_mul_envGenerator {f : Environment dfix → ℝ} {C : ℝ} (hf : Measurable f)
    (hC : ∀ ω, |f ω| ≤ C) :
    ∫ ω, f ω * envGenerator f ω ∂environmentLaw dfix
      = -((∑ i : Axis, ∫ ω, (f (translate (unitVec i) ω) - f ω) ^ 2
          ∂environmentLaw dfix) / 2) := by
  have hlapre : ∀ ω : Environment dfix, f ω * laplacian f ω
      = (∑ i : Axis, f ω *
          (2 * f ω - f (translate (unitVec i) ω) - f (translate (-unitVec i) ω))) / 2 := by
    intro ω
    unfold laplacian
    rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hlapint : Integrable (fun ω : Environment dfix => f ω * laplacian f ω)
      (environmentLaw dfix) := by
    rw [show (fun ω : Environment dfix => f ω * laplacian f ω)
        = fun ω : Environment dfix => (∑ i : Axis, f ω *
          (2 * f ω - f (translate (unitVec i) ω) - f (translate (-unitVec i) ω))) / 2 from
      funext hlapre]
    exact (integrable_finsetSum _ fun i _ => integrable_mul_laplacian_term i hf hC).div_const 2
  have hdint : Integrable (fun ω : Environment dfix => (∑ i : Axis, f ω * ((drift ω 0 i : ℝ) *
      (f (translate (unitVec i) ω) - f (translate (-unitVec i) ω)))) / 2)
      (environmentLaw dfix) :=
    (integrable_finsetSum _ fun i _ => integrable_drift_term i hf hC).div_const 2
  have hre : ∀ ω : Environment dfix, f ω * envGenerator f ω
      = -(f ω * laplacian f ω)
        + (∑ i : Axis, f ω * ((drift ω 0 i : ℝ) *
            (f (translate (unitVec i) ω) - f (translate (-unitVec i) ω)))) / 2 := by
    intro ω
    rw [envGenerator_eq f ω, mul_add]
    congr 1
    · ring
    · rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
  calc ∫ ω, f ω * envGenerator f ω ∂environmentLaw dfix
      = ∫ ω, (-(f ω * laplacian f ω)
          + (∑ i : Axis, f ω * ((drift ω 0 i : ℝ) *
              (f (translate (unitVec i) ω) - f (translate (-unitVec i) ω)))) / 2)
          ∂environmentLaw dfix :=
        integral_congr_ae (Filter.Eventually.of_forall hre)
    _ = (∫ ω, -(f ω * laplacian f ω) ∂environmentLaw dfix)
        + ∫ ω, (∑ i : Axis, f ω * ((drift ω 0 i : ℝ) *
            (f (translate (unitVec i) ω) - f (translate (-unitVec i) ω)))) / 2
            ∂environmentLaw dfix := integral_add hlapint.neg hdint
    _ = -(∫ ω, f ω * laplacian f ω ∂environmentLaw dfix)
        + (∑ i : Axis, ∫ ω, f ω * ((drift ω 0 i : ℝ) *
            (f (translate (unitVec i) ω) - f (translate (-unitVec i) ω)))
            ∂environmentLaw dfix) / 2 := by
        rw [integral_neg, integral_div, integral_finsetSum]
        exact fun i _ => integrable_drift_term i hf hC
    _ = -((∑ i : Axis, ∫ ω, (f (translate (unitVec i) ω) - f ω) ^ 2
          ∂environmentLaw dfix) / 2) + 0 := by
        rw [integral_mul_laplacian hf hC,
          Finset.sum_congr rfl (fun i _ => integral_drift_term i hf hC),
          Finset.sum_const_zero, zero_div]
    _ = _ := by ring

/-- `𝒢` is non-positive against bounded measurable test functions. -/
theorem integral_mul_envGenerator_nonpos {f : Environment dfix → ℝ} {C : ℝ} (hf : Measurable f)
    (hC : ∀ ω, |f ω| ≤ C) :
    ∫ ω, f ω * envGenerator f ω ∂environmentLaw dfix ≤ 0 := by
  rw [integral_mul_envGenerator hf hC, neg_nonpos]
  refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (by norm_num)
  exact integral_nonneg fun ω => sq_nonneg _

/-- Each discrete gradient of a bounded measurable function vanishes when its Dirichlet form
does. -/
theorem ae_eq_comp_translate_of_integral_mul_envGenerator_eq_zero {f : Environment dfix → ℝ}
    {C : ℝ} (hf : Measurable f) (hC : ∀ ω, |f ω| ≤ C)
    (h : ∫ ω, f ω * envGenerator f ω ∂environmentLaw dfix = 0) (i : Axis) :
    (fun ω => f (translate (unitVec i) ω)) =ᵐ[environmentLaw dfix] f := by
  have hC0 : 0 ≤ C := zero_le_of_abs_le hC
  have hsum : (∑ i : Axis, ∫ ω, (f (translate (unitVec i) ω) - f ω) ^ 2
      ∂environmentLaw dfix) = 0 := by
    have hid := integral_mul_envGenerator hf hC
    rw [h] at hid
    have h2 : ((∑ i : Axis, ∫ ω, (f (translate (unitVec i) ω) - f ω) ^ 2
        ∂environmentLaw dfix) / 2) = 0 := by linarith [hid]
    linarith [h2]
  have hnonneg : ∀ j : Axis, 0 ≤ ∫ ω, (f (translate (unitVec j) ω) - f ω) ^ 2
      ∂environmentLaw dfix := fun j => integral_nonneg fun ω => sq_nonneg _
  have hzero : ∫ ω, (f (translate (unitVec i) ω) - f ω) ^ 2 ∂environmentLaw dfix = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).1 hsum i (Finset.mem_univ i)
  have hint : Integrable
      (fun ω : Environment dfix => (f (translate (unitVec i) ω) - f ω) ^ 2)
      (environmentLaw dfix) := by
    refine integrable_of_bounded (((hf.comp (measurable_translate (unitVec i))).sub
      hf).pow_const 2) (C := (2 * C) ^ 2) (fun ω => ?_)
    have h2 := abs_le.mp (hC (translate (unitVec i) ω))
    have h3 := abs_le.mp (hC ω)
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [h2.1, h2.2, h3.1, h3.2, sq_nonneg (f (translate (unitVec i) ω) - f ω)]
  have hsq : (fun ω : Environment dfix => (f (translate (unitVec i) ω) - f ω) ^ 2)
      =ᵐ[environmentLaw dfix] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun ω => sq_nonneg (f (translate (unitVec i) ω) - f ω)) hint).1 hzero
  refine hsq.mono fun ω hω => ?_
  have hz : (f (translate (unitVec i) ω) - f ω) ^ 2 = 0 := hω
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hz
  linarith [this]

/-- **Ergodicity of the environment process.** A bounded measurable function whose Dirichlet
form vanishes is almost everywhere constant: its three discrete gradients vanish, so it is
almost invariant under the lattice translations, and the translation action is ergodic
(`OrientedLines.exists_ae_eq_const_of_ae_translationInvariant`). This is the ergodicity of
the environment seen from the walker used in Section 2.1 of the manuscript. -/
theorem ae_eq_const_of_integral_mul_envGenerator_eq_zero {f : Environment dfix → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ ω, |f ω| ≤ C)
    (h : ∫ ω, f ω * envGenerator f ω ∂environmentLaw dfix = 0) :
    ∃ c : ℝ, f =ᵐ[environmentLaw dfix] Function.const (Environment dfix) c :=
  exists_ae_eq_const_of_ae_translationInvariant hf
    (ae_eq_comp_translate_of_integral_mul_envGenerator_eq_zero hf hC h)

/-- **A bounded measurable function annihilated by the generator is almost everywhere
constant.** This is the form in which Section 2.1 of the manuscript concludes the ergodicity
of the stationary environment process: a fixed point of the semigroup satisfies `𝒢f = 0`, and
then the Dirichlet form forces `f` to be constant. -/
theorem ae_eq_const_of_envGenerator_eq_zero {f : Environment dfix → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ ω, |f ω| ≤ C)
    (h : envGenerator f =ᵐ[environmentLaw dfix] 0) :
    ∃ c : ℝ, f =ᵐ[environmentLaw dfix] Function.const (Environment dfix) c := by
  refine ae_eq_const_of_integral_mul_envGenerator_eq_zero hf hC ?_
  have hzero : (fun ω => f ω * envGenerator f ω) =ᵐ[environmentLaw dfix] 0 := by
    refine h.mono fun ω hω => ?_
    show f ω * envGenerator f ω = 0
    rw [show envGenerator f ω = 0 from hω, mul_zero]
  rw [integral_congr_ae hzero]
  simp

end

end OrientedLines
