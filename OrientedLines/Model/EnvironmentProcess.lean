module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OrientedLines.Model.JumpChainKernel
public import OrientedLines.Model.Translation

/-!
# The environment seen from the walker

The environment seen from the walker is `τ_{X(t)} ω`. Its generator on functions of the
environment is `𝒢 f = ∑_k p_k (τ_k f - f)`, where `k` runs over the six nearest-neighbour
directions and `p_{±e_i} = (1 ± φ_i)/2` are the jump rates at the origin.

We prove the identity `(envgen)` of Section 2.4,

`𝒢 f = -H f + ½ ∑_i φ_i (τ_{e_i} f - τ_{-e_i} f)`,
`H f = ½ ∑_i (2 f - τ_{e_i} f - τ_{-e_i} f)`,

and that the law `ℙ` of the environment is invariant for the environment process, which is
the statement `𝔼[𝒢 f] = 0` of `(dirform)`. The proof uses two facts: `ℙ` is invariant
under the lattice translations, and each orientation is constant along its own line, so
that `φ_i ∘ τ_{±e_i} = φ_i`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace OrientedLines

noncomputable section

variable {dfix : ℕ}

@[simp] theorem transverse_add_zsmul_unitVec (i : Axis) (x : Lattice) (n : ℤ) :
    transverse i (x + n • unitVec i) = transverse i x := by
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · subst hj; simp [transverse]
  · simp [transverse, unitVec, hj]

@[simp] theorem drift_add_zsmul_unitVec (ω : Environment dfix) (x : Lattice) (i : Axis) (n : ℤ) :
    drift ω (x + n • unitVec i) i = drift ω x i := by
  unfold drift
  split_ifs with h
  · rw [transverse_add_zsmul_unitVec]
  · rfl

@[simp] theorem drift_translate_spatialJump (ω : Environment dfix) (i : Axis) (b : Bool) :
    drift (translate (spatialJump (i, b)) ω) 0 i = drift ω 0 i := by
  rw [drift_translate]
  simpa [spatialJump] using drift_add_zsmul_unitVec ω 0 i (sgn b)

noncomputable def envGenerator (f : Environment dfix → ℝ) (ω : Environment dfix) : ℝ :=
  ∑ c : Choice, jumpRate ω 0 c * (f (translate (spatialJump c) ω) - f ω)
noncomputable def laplacian (f : Environment dfix → ℝ) (ω : Environment dfix) : ℝ :=
  (∑ i : Axis, (2 * f ω - f (translate (unitVec i) ω) - f (translate (-unitVec i) ω))) / 2

theorem envGenerator_eq (f : Environment dfix → ℝ) (ω : Environment dfix) :
    envGenerator f ω =
      -laplacian f ω +
        (∑ i : Axis, ((drift ω 0 i : ℝ) * f (translate (unitVec i) ω)
          - (drift ω 0 i : ℝ) * f (translate (-unitVec i) ω))) / 2 := by
  unfold envGenerator laplacian
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, jumpRate, spatialJump, sgn, Finset.sum_div,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_num [one_zsmul]
  ring

theorem integral_translate (x : Lattice) {f : Environment dfix → ℝ} (hf : Measurable f) :
    ∫ ω, f (translate x ω) ∂environmentLaw dfix = ∫ ω, f ω ∂environmentLaw dfix := by
  conv_rhs => rw [← (measurePreserving_translate (dfix := dfix) x).map_eq]
  exact (integral_map (measurable_translate x).aemeasurable hf.aestronglyMeasurable).symm

theorem integrable_of_bounded {f : Environment dfix → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ ω, |f ω| ≤ C) : Integrable f (environmentLaw dfix) := by
  refine Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => ?_)
  simpa [Real.norm_eq_abs] using hC ω

theorem integral_drift_mul_translate (i : Axis) (b : Bool) {f : Environment dfix → ℝ}
    (hf : Measurable f) :
    ∫ ω, (drift ω 0 i : ℝ) * f (translate (spatialJump (i, b)) ω) ∂environmentLaw dfix =
      ∫ ω, (drift ω 0 i : ℝ) * f ω ∂environmentLaw dfix := by
  have hmul : Measurable (fun ω : Environment dfix => (drift ω 0 i : ℝ) * f ω) :=
    (Int.cast_continuous.measurable.comp (measurable_drift 0 i)).mul hf
  rw [← integral_translate (spatialJump (i, b)) hmul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
    simp only [drift_translate_spatialJump])

/-- The generator of a bounded measurable function is integrable. -/
theorem integrable_envGenerator {f : Environment dfix → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ ω, |f ω| ≤ C) :
    Integrable (envGenerator f) (environmentLaw dfix) := by
  unfold envGenerator
  refine integrable_finsetSum _ fun c _ => ?_
  refine integrable_of_bounded ((measurable_jumpRate 0 c).mul
    ((hf.comp (measurable_translate (spatialJump c))).sub hf)) (C := 1 * (2 * |C|))
    (fun ω => ?_)
  rw [abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one
  · rw [abs_of_nonneg (jumpRate_nonneg ω 0 c)]
    exact jumpRate_le_one ω 0 c
  · have h1 := abs_le.mp ((hC (translate (spatialJump c) ω)).trans (le_abs_self C))
    have h2 := abs_le.mp ((hC ω).trans (le_abs_self C))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The law of the environment is invariant for the environment process:** `𝔼[𝒢 f] = 0`
for every bounded measurable `f`. This is `(dirform)` of Section 2.1 for the line
environments, stated at line 485 of the manuscript. -/
theorem integral_envGenerator_eq_zero {f : Environment dfix → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ ω, |f ω| ≤ C) : ∫ ω, envGenerator f ω ∂environmentLaw dfix = 0 := by
  have hint : Integrable f (environmentLaw dfix) := integrable_of_bounded hf hC
  have hintT (x : Lattice) : Integrable (fun ω => f (translate x ω)) (environmentLaw dfix) :=
    integrable_of_bounded (hf.comp (measurable_translate x)) (fun ω => hC _)
  have hdrift (i : Axis) : Measurable (fun ω : Environment dfix => (drift ω 0 i : ℝ)) :=
    Int.cast_continuous.measurable.comp (measurable_drift 0 i)
  have hdb (i : Axis) (ω : Environment dfix) : |(drift ω 0 i : ℝ)| ≤ 1 := by
    rcases drift_eq ω 0 i with h | h | h <;> simp [h]
  have hintD (i : Axis) (x : Lattice) :
      Integrable (fun ω => (drift ω 0 i : ℝ) * f (translate x ω)) (environmentLaw dfix) :=
    integrable_of_bounded ((hdrift i).mul (hf.comp (measurable_translate x)))
      (C := 1 * |C|) (fun ω => by
        rw [abs_mul]
        exact mul_le_mul (hdb i ω) ((hC _).trans (le_abs_self C)) (abs_nonneg _) zero_le_one)
  have hlapInt (i : Axis) : Integrable
      (fun ω => 2 * f ω - f (translate (unitVec i) ω) - f (translate (-unitVec i) ω))
      (environmentLaw dfix) :=
    ((hint.const_mul 2).sub (hintT (unitVec i))).sub (hintT (-unitVec i))
  have hsumInt (i : Axis) : Integrable
      (fun ω => (drift ω 0 i : ℝ) * f (translate (unitVec i) ω)
        - (drift ω 0 i : ℝ) * f (translate (-unitVec i) ω)) (environmentLaw dfix) :=
    (hintD i (unitVec i)).sub (hintD i (-unitVec i))
  have hlap : ∫ ω, laplacian f ω ∂environmentLaw dfix = 0 := by
    unfold laplacian
    rw [integral_div, integral_finsetSum _ (fun i _ => hlapInt i)]
    have hz : ∀ i : Axis,
        ∫ ω, (2 * f ω - f (translate (unitVec i) ω) - f (translate (-unitVec i) ω))
          ∂environmentLaw dfix = 0 := by
      intro i
      have e1 : ∫ ω, (2 * f ω - f (translate (unitVec i) ω) - f (translate (-unitVec i) ω))
            ∂environmentLaw dfix
          = (∫ ω, (2 * f ω - f (translate (unitVec i) ω)) ∂environmentLaw dfix)
            - ∫ ω, f (translate (-unitVec i) ω) ∂environmentLaw dfix :=
        integral_sub ((hint.const_mul 2).sub (hintT (unitVec i))) (hintT (-unitVec i))
      have e2 : ∫ ω, (2 * f ω - f (translate (unitVec i) ω)) ∂environmentLaw dfix
          = (∫ ω, 2 * f ω ∂environmentLaw dfix)
            - ∫ ω, f (translate (unitVec i) ω) ∂environmentLaw dfix :=
        integral_sub (hint.const_mul 2) (hintT (unitVec i))
      rw [e1, e2, integral_const_mul, integral_translate (unitVec i) hf,
        integral_translate (-unitVec i) hf]
      ring
    simp [hz]
  rw [integral_congr_ae (Filter.Eventually.of_forall (envGenerator_eq f)),
    integral_add (by simpa using (Integrable.neg (by
      unfold laplacian
      exact (integrable_finsetSum _ (fun i _ => hlapInt i)).div_const 2)))
      ((integrable_finsetSum _ (fun i _ => hsumInt i)).div_const 2),
    integral_neg, hlap, integral_div, integral_finsetSum _ (fun i _ => hsumInt i)]
  have hzero : ∀ i : Axis,
      ∫ ω, ((drift ω 0 i : ℝ) * f (translate (unitVec i) ω)
        - (drift ω 0 i : ℝ) * f (translate (-unitVec i) ω)) ∂environmentLaw dfix = 0 := by
    intro i
    have e : ∫ ω, ((drift ω 0 i : ℝ) * f (translate (unitVec i) ω)
          - (drift ω 0 i : ℝ) * f (translate (-unitVec i) ω)) ∂environmentLaw dfix
        = (∫ ω, (drift ω 0 i : ℝ) * f (translate (unitVec i) ω) ∂environmentLaw dfix)
          - ∫ ω, (drift ω 0 i : ℝ) * f (translate (-unitVec i) ω) ∂environmentLaw dfix :=
      integral_sub (hintD i (unitVec i)) (hintD i (-unitVec i))
    have ha : ∫ ω, (drift ω 0 i : ℝ) * f (translate (unitVec i) ω) ∂environmentLaw dfix
        = ∫ ω, (drift ω 0 i : ℝ) * f ω ∂environmentLaw dfix := by
      simpa [spatialJump, sgn] using integral_drift_mul_translate i true hf
    have hb : ∫ ω, (drift ω 0 i : ℝ) * f (translate (-unitVec i) ω) ∂environmentLaw dfix
        = ∫ ω, (drift ω 0 i : ℝ) * f ω ∂environmentLaw dfix := by
      simpa [spatialJump, sgn] using integral_drift_mul_translate i false hf
    rw [e, ha, hb, sub_self]
  simp [hzero]

end

end OrientedLines
