module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# The characters of a torus

Section 2.4 of the manuscript builds random fields from multipliers on the transverse torus.
The multipliers are expanded in the characters of that torus, so this module records the
characters of `(ℝ/Tℤ)^n` and proves them orthonormal in `L²` for the Haar probability
measure: the integral of a character is one at the zero frequency and zero otherwise, by
Fubini and the one-dimensional computation of Mathlib.

## Main results

* `OrientedLines.Analysis.integral_torusChar`: the integral of a character.
* `OrientedLines.Analysis.orthonormal_torusCharLp`: the characters are orthonormal.
* `OrientedLines.Analysis.torusCoeff`: the Fourier coefficients of an `L²` function, square
  summable by Bessel's inequality.
-/

@[expose] public section

open MeasureTheory Finset AddCircle
open scoped ENNReal

namespace OrientedLines.Analysis

variable {T : ℝ} [hT : Fact (0 < T)] {n : ℕ}

/-- the integral of a character of the circle -/
theorem integral_fourier (k : ℤ) :
    ∫ x, fourier k x ∂(haarAddCircle : Measure (AddCircle T)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    have hone : (fun x : AddCircle T => fourier 0 x) = fun _ => (1 : ℂ) :=
      funext fun x => fourier_zero
    rw [hone, integral_const]
    simp
  · rw [if_neg hk]
    exact integral_eq_zero_of_add_right_eq_neg
      (μ := (haarAddCircle : Measure (AddCircle T)))
      (fourier_add_half_inv_index hk hT.elim)

/-- the Haar probability measure of the torus `(ℝ/Tℤ)^n` -/
noncomputable def torusMeasure (n : ℕ) (T : ℝ) [Fact (0 < T)] :
    Measure (Fin n → AddCircle T) :=
  Measure.pi fun _ => haarAddCircle

instance : IsProbabilityMeasure (torusMeasure n T) := by
  unfold torusMeasure
  infer_instance

/-- the character of a frequency vector -/
noncomputable def torusChar (m : Fin n → ℤ) (θ : Fin n → AddCircle T) : ℂ :=
  ∏ j, fourier (m j) (θ j)

omit hT in
theorem continuous_torusChar (m : Fin n → ℤ) : Continuous (torusChar (T := T) m) :=
  continuous_finsetProd _ fun j _ => (map_continuous (fourier (m j))).comp (continuous_apply j)

omit hT in
theorem norm_torusChar (m : Fin n → ℤ) (θ : Fin n → AddCircle T) : ‖torusChar m θ‖ = 1 := by
  unfold torusChar
  rw [norm_prod]
  exact Finset.prod_eq_one fun j _ => Circle.norm_coe _

/-- **the integral of a character of the torus.** -/
theorem integral_torusChar (m : Fin n → ℤ) :
    ∫ θ, torusChar m θ ∂(torusMeasure n T) = if m = 0 then 1 else 0 := by
  classical
  unfold torusChar torusMeasure
  rw [integral_fintype_prod_eq_prod (fun (j : Fin n) (x : AddCircle T) => fourier (m j) x)]
  rw [Finset.prod_congr rfl fun j _ => integral_fourier (m j)]
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [if_neg hm]
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra h
      exact hm (funext fun j => not_not.1 (not_exists.1 h j))
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

omit hT in
theorem torusChar_conj_mul (m m' : Fin n → ℤ) (θ : Fin n → AddCircle T) :
    (starRingEnd ℂ) (torusChar m θ) * torusChar m' θ = torusChar (m' - m) θ := by
  unfold torusChar
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← fourier_neg, ← fourier_add]
  congr 1
  simp only [Pi.sub_apply]
  ring

theorem memLp_torusChar (m : Fin n → ℤ) (p : ℝ≥0∞) :
    MemLp (torusChar (T := T) m) p (torusMeasure n T) := by
  refine memLp_top_of_bound (continuous_torusChar m).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun θ => ?_) |>.mono_exponent le_top
  rw [norm_torusChar]

/-- the character as an element of `L²` -/
noncomputable def torusCharLp (m : Fin n → ℤ) : Lp ℂ 2 (torusMeasure n T) :=
  (memLp_torusChar m 2).toLp _

/-- **the characters of the torus are orthonormal.** -/
theorem orthonormal_torusCharLp : Orthonormal ℂ (torusCharLp (n := n) (T := T)) := by
  classical
  rw [orthonormal_iff_ite]
  intro m m'
  rw [L2.inner_def]
  have hcongr : ∫ θ, (inner ℂ ((↑(torusCharLp (T := T) m) : (Fin n → AddCircle T) → ℂ) θ)
        ((↑(torusCharLp (T := T) m') : (Fin n → AddCircle T) → ℂ) θ))
        ∂(torusMeasure n T)
      = ∫ θ, torusChar (m' - m) θ ∂(torusMeasure n T) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_torusChar (T := T) m 2).coeFn_toLp,
      (memLp_torusChar (T := T) m' 2).coeFn_toLp] with θ h1 h2
    simp only [torusCharLp, RCLike.inner_apply] at h1 h2 ⊢
    rw [h1, h2, mul_comm, torusChar_conj_mul]
  rw [hcongr, integral_torusChar]
  by_cases hmm : m = m'
  · subst hmm
    simp
  · rw [if_neg hmm, if_neg (by simpa [sub_eq_zero, eq_comm] using hmm)]

/-- **the Fourier coefficients** of a square-integrable function on the torus. They are square
summable by Bessel's inequality, so no completeness of the character family is needed. -/
noncomputable def torusCoeff (f : Lp ℂ 2 (torusMeasure n T)) :
    lp (fun _ : (Fin n → ℤ) => ℂ) 2 :=
  ⟨fun k => inner ℂ (torusCharLp k) f, memℓp_gen (by
    have hsum := (orthonormal_torusCharLp (n := n) (T := T)).inner_products_summable (x := f)
    refine hsum.congr fun k => ?_
    rw [show ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) by simp, Real.rpow_natCast])⟩

@[simp] theorem torusCoeff_apply (f : Lp ℂ 2 (torusMeasure n T)) (k : Fin n → ℤ) :
    torusCoeff f k = inner ℂ (torusCharLp k) f :=
  rfl

theorem torusCoeff_add (f g : Lp ℂ 2 (torusMeasure n T)) :
    torusCoeff (f + g) = torusCoeff f + torusCoeff g := by
  ext k
  simp [inner_add_right]

theorem torusCoeff_smul (c : ℂ) (f : Lp ℂ 2 (torusMeasure n T)) :
    torusCoeff (c • f) = c • torusCoeff f := by
  ext k
  simp [inner_smul_right]

/-- the Fourier coefficients as a linear map -/
noncomputable def torusCoeffHom (n : ℕ) (T : ℝ) [Fact (0 < T)] :
    Lp ℂ 2 (torusMeasure n T) →ₗ[ℂ] lp (fun _ : (Fin n → ℤ) => ℂ) 2 where
  toFun := torusCoeff
  map_add' := torusCoeff_add
  map_smul' c f := by simpa using torusCoeff_smul c f

@[simp] theorem torusCoeffHom_apply (f : Lp ℂ 2 (torusMeasure n T)) :
    torusCoeffHom n T f = torusCoeff f :=
  rfl

/-- **the coefficients of a character** are the corresponding unit vector. -/
theorem torusCoeff_torusCharLp [DecidableEq (Fin n → ℤ)] (k : Fin n → ℤ) :
    torusCoeff (torusCharLp (T := T) k) = lp.single 2 k 1 := by
  ext k'
  rw [torusCoeff_apply, orthonormal_iff_ite.1 (orthonormal_torusCharLp (T := T)) k' k]
  by_cases h : k' = k
  · subst h
    simp
  · rw [if_neg h, lp.single_apply]
    exact (Pi.single_eq_of_ne (M := fun _ : Fin n → ℤ => ℂ) h (1 : ℂ)).symm

end OrientedLines.Analysis
