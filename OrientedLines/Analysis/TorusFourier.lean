module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Unique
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
* `OrientedLines.Analysis.norm_torusCoeff_le`: Bessel's inequality itself.
* `OrientedLines.Analysis.torusCoeff_charMul`: multiplying a multiplier by a character shifts
  its coefficients, which is the Fourier side of a translation of the environment.
-/

@[expose] public section

open MeasureTheory Finset AddCircle
open scoped ENNReal

namespace OrientedLines.Analysis

variable {T : ℝ} [hT : Fact (0 < T)] {ι : Type*} [Fintype ι]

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
noncomputable def torusMeasure (ι : Type*) [Fintype ι] (T : ℝ) [Fact (0 < T)] :
    Measure (ι → AddCircle T) :=
  Measure.pi fun _ => haarAddCircle

instance : IsProbabilityMeasure (torusMeasure ι T) := by
  unfold torusMeasure
  infer_instance

/-- the character of a frequency vector -/
noncomputable def torusChar (m : ι → ℤ) (θ : ι → AddCircle T) : ℂ :=
  ∏ j, fourier (m j) (θ j)

omit hT in
theorem continuous_torusChar (m : ι → ℤ) : Continuous (torusChar (T := T) m) :=
  continuous_finsetProd _ fun j _ => (map_continuous (fourier (m j))).comp (continuous_apply j)

omit hT in
theorem norm_torusChar (m : ι → ℤ) (θ : ι → AddCircle T) : ‖torusChar m θ‖ = 1 := by
  unfold torusChar
  rw [norm_prod]
  exact Finset.prod_eq_one fun j _ => Circle.norm_coe _

/-- **the integral of a character of the torus.** -/
theorem integral_torusChar (m : ι → ℤ) :
    ∫ θ, torusChar m θ ∂(torusMeasure ι T) = if m = 0 then 1 else 0 := by
  classical
  unfold torusChar torusMeasure
  rw [integral_fintype_prod_eq_prod (fun (j : ι) (x : AddCircle T) => fourier (m j) x)]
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
theorem torusChar_conj_mul (m m' : ι → ℤ) (θ : ι → AddCircle T) :
    (starRingEnd ℂ) (torusChar m θ) * torusChar m' θ = torusChar (m' - m) θ := by
  unfold torusChar
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← fourier_neg, ← fourier_add]
  congr 1
  simp only [Pi.sub_apply]
  abel_nf

theorem memLp_torusChar (m : ι → ℤ) (p : ℝ≥0∞) :
    MemLp (torusChar (T := T) m) p (torusMeasure ι T) := by
  refine memLp_top_of_bound (continuous_torusChar m).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun θ => ?_) |>.mono_exponent le_top
  rw [norm_torusChar]

/-- the character as an element of `L²` -/
noncomputable def torusCharLp (m : ι → ℤ) : Lp ℂ 2 (torusMeasure ι T) :=
  (memLp_torusChar m 2).toLp _

/-- **the characters of the torus are orthonormal.** -/
theorem orthonormal_torusCharLp : Orthonormal ℂ (torusCharLp (ι := ι) (T := T)) := by
  classical
  rw [orthonormal_iff_ite]
  intro m m'
  rw [L2.inner_def]
  have hcongr : ∫ θ, (inner ℂ ((↑(torusCharLp (T := T) m) : (ι → AddCircle T) → ℂ) θ)
        ((↑(torusCharLp (T := T) m') : (ι → AddCircle T) → ℂ) θ))
        ∂(torusMeasure ι T)
      = ∫ θ, torusChar (m' - m) θ ∂(torusMeasure ι T) := by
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
noncomputable def torusCoeff (f : Lp ℂ 2 (torusMeasure ι T)) :
    lp (fun _ : (ι → ℤ) => ℂ) 2 :=
  ⟨fun k => inner ℂ (torusCharLp k) f, memℓp_gen (by
    have hsum := (orthonormal_torusCharLp (ι := ι) (T := T)).inner_products_summable (x := f)
    refine hsum.congr fun k => ?_
    rw [show ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) by simp, Real.rpow_natCast])⟩

@[simp] theorem torusCoeff_apply (f : Lp ℂ 2 (torusMeasure ι T)) (k : ι → ℤ) :
    torusCoeff f k = inner ℂ (torusCharLp k) f :=
  rfl

theorem torusCoeff_add (f g : Lp ℂ 2 (torusMeasure ι T)) :
    torusCoeff (f + g) = torusCoeff f + torusCoeff g := by
  ext k
  simp [inner_add_right]

theorem torusCoeff_smul (c : ℂ) (f : Lp ℂ 2 (torusMeasure ι T)) :
    torusCoeff (c • f) = c • torusCoeff f := by
  ext k
  simp [inner_smul_right]

/-- the Fourier coefficients as a linear map -/
noncomputable def torusCoeffHom (ι : Type*) [Fintype ι] (T : ℝ) [Fact (0 < T)] :
    Lp ℂ 2 (torusMeasure ι T) →ₗ[ℂ] lp (fun _ : (ι → ℤ) => ℂ) 2 where
  toFun := torusCoeff
  map_add' := torusCoeff_add
  map_smul' c f := by simpa using torusCoeff_smul c f

@[simp] theorem torusCoeffHom_apply (f : Lp ℂ 2 (torusMeasure ι T)) :
    torusCoeffHom ι T f = torusCoeff f :=
  rfl

/-- **the coefficients of a character** are the corresponding unit vector. -/
theorem torusCoeff_torusCharLp [DecidableEq (ι → ℤ)] (k : ι → ℤ) :
    torusCoeff (torusCharLp (T := T) k) = lp.single 2 k 1 := by
  ext k'
  rw [torusCoeff_apply, orthonormal_iff_ite.1 (orthonormal_torusCharLp (T := T)) k' k]
  by_cases h : k' = k
  · subst h
    simp
  · rw [if_neg h, lp.single_apply]
    exact (Pi.single_eq_of_ne (M := fun _ : ι → ℤ => ℂ) h (1 : ℂ)).symm

/-- **Bessel's inequality**: the coefficients of a multiplier have at most its norm. This is
the direction the variance bounds of the manuscript need, and it needs no completeness of the
character family. -/
theorem norm_torusCoeff_le (f : Lp ℂ 2 (torusMeasure ι T)) : ‖torusCoeff f‖ ≤ ‖f‖ := by
  have hsq : ‖torusCoeff f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have hb := (orthonormal_torusCharLp (ι := ι) (T := T)).tsum_inner_products_le (x := f)
    have hnorm : ‖torusCoeff f‖ ^ (2 : ℝ) = ∑' k : ι → ℤ, ‖torusCoeff f k‖ ^ (2 : ℝ) := by
      simpa using lp.norm_rpow_eq_tsum (by norm_num) (torusCoeff f)
    have hcast : ∀ x : ℝ, 0 ≤ x → x ^ (2 : ℝ) = x ^ (2 : ℕ) := fun x _ => by
      rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← hcast _ (norm_nonneg _), hnorm]
    refine le_trans (le_of_eq (tsum_congr fun k => ?_)) hb
    rw [hcast _ (norm_nonneg _), torusCoeff_apply]
  have hle := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hle

/-! ### Multiplication by a character -/

omit hT in
@[simp] theorem torusChar_zero (θ : ι → AddCircle T) : torusChar (0 : ι → ℤ) θ = 1 := by
  unfold torusChar
  exact Finset.prod_eq_one fun j _ => by rw [Pi.zero_apply, fourier_zero]

omit hT in
theorem torusChar_neg (m : ι → ℤ) (θ : ι → AddCircle T) :
    torusChar (-m) θ = (starRingEnd ℂ) (torusChar m θ) := by
  unfold torusChar
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.neg_apply, fourier_neg]

/-- **multiplication by a character**, which on the random fields of §2.4 is a translation of
the environment. -/
noncomputable def charMul (z : ι → ℤ) (m : Lp ℂ 2 (torusMeasure ι T)) :
    Lp ℂ 2 (torusMeasure ι T) :=
  ((Lp.memLp m).mul (memLp_torusChar (T := T) z ∞) (r := 2)).toLp _

theorem coeFn_charMul (z : ι → ℤ) (m : Lp ℂ 2 (torusMeasure ι T)) :
    ↑(charMul z m) =ᵐ[torusMeasure ι T] fun θ => torusChar z θ * (m : (ι → AddCircle T) → ℂ) θ :=
  MemLp.coeFn_toLp _

/-- **multiplying by a character shifts the coefficients.** -/
theorem torusCoeff_charMul (z k : ι → ℤ) (m : Lp ℂ 2 (torusMeasure ι T)) :
    torusCoeff (charMul z m) k = torusCoeff m (k - z) := by
  rw [torusCoeff_apply, torusCoeff_apply, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_torusChar (T := T) k 2).coeFn_toLp,
    (memLp_torusChar (T := T) (k - z) 2).coeFn_toLp,
    coeFn_charMul (T := T) z m] with θ h1 h2 h3
  simp only [torusCharLp, RCLike.inner_apply] at h1 h2 ⊢
  rw [h1, h2, h3]
  rw [mul_comm (torusChar z θ) _, mul_assoc, mul_comm _ ((starRingEnd ℂ) (torusChar k θ)),
    torusChar_conj_mul, show z - k = -(k - z) by abel, torusChar_neg]

omit hT in
theorem torusChar_single [DecidableEq ι] (k : ι) (θ : ι → AddCircle T) :
    torusChar (Pi.single k 1) θ = fourier 1 (θ k) := by
  unfold torusChar
  rw [Finset.prod_eq_single k (fun j _ hj => by
      rw [Pi.single_eq_of_ne hj, fourier_zero]) (fun hk => absurd (Finset.mem_univ k) hk)]
  rw [Pi.single_eq_same]

/-- the multiplier of the field after one step along an axis: the manuscript's factor
`e^{iθ_j}`. -/
theorem coeFn_charMul_single [DecidableEq ι] (k : ι) (m : Lp ℂ 2 (torusMeasure ι T)) :
    ↑(charMul (Pi.single k 1) m)
      =ᵐ[torusMeasure ι T] fun θ => fourier 1 (θ k) * (m : (ι → AddCircle T) → ℂ) θ := by
  filter_upwards [coeFn_charMul (T := T) (Pi.single k 1) m] with θ hθ
  rw [hθ, torusChar_single]

@[simp] theorem torusCoeff_zero : torusCoeff (0 : Lp ℂ 2 (torusMeasure ι T)) = 0 :=
  map_zero (torusCoeffHom ι T)

@[simp] theorem charMul_zero (m : Lp ℂ 2 (torusMeasure ι T)) : charMul 0 m = m := by
  refine Lp.ext ?_
  filter_upwards [coeFn_charMul (T := T) 0 m] with θ hθ
  rw [hθ, torusChar_zero, one_mul]

/-! ### Completeness and Parseval's identity

The density argument adapts Mathlib's `span_mFourierLp_closure_eq_top`
(`Mathlib/Analysis/Fourier/AddCircleMulti.lean`, David Loeffler, Apache-2.0)
from the unit torus to the manuscript's arbitrary positive period.
-/

open Set Algebra Submodule in
private noncomputable def torusCharMap (m : ι → ℤ) : C(ι → AddCircle T, ℂ) :=
  ⟨torusChar m, continuous_torusChar m⟩

open Set Algebra Submodule in
private noncomputable def torusCharAlgebra : StarSubalgebra ℂ C(ι → AddCircle T, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range (torusCharMap (ι := ι) (T := T)))
  star_mem' := by
    change Algebra.adjoin ℂ (range (torusCharMap (ι := ι) (T := T))) ≤
      star (Algebra.adjoin ℂ (range (torusCharMap (ι := ι) (T := T))))
    refine adjoin_le ?_
    rintro _ ⟨m, rfl⟩
    refine subset_adjoin ⟨-m, ?_⟩
    ext1 θ
    exact torusChar_neg m θ

open Set Algebra Submodule in
omit hT in
private theorem torusCharAlgebra_toSubmodule :
    (torusCharAlgebra (ι := ι) (T := T)).toSubalgebra.toSubmodule =
      span ℂ (range (torusCharMap (ι := ι) (T := T))) := by
  change (Algebra.adjoin ℂ (range (torusCharMap (ι := ι) (T := T)))).toSubmodule = _
  apply adjoin_eq_span_of_subset
  refine .trans (fun x ↦ Submonoid.closure_induction (fun _ ↦ id) ⟨0, ?_⟩ ?_) subset_span
  · ext θ
    exact torusChar_zero θ
  · rintro _ _ _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    refine ⟨m + n, ?_⟩
    ext θ
    change torusChar (m + n) θ = torusChar m θ * torusChar n θ
    simp only [torusChar, Pi.add_apply, fourier_add, ← Finset.prod_mul_distrib]

private theorem torusCharAlgebra_separatesPoints :
    (torusCharAlgebra (ι := ι) (T := T)).SeparatesPoints := by
  classical
  intro x y hxy
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
  refine ⟨torusCharMap (Pi.single j 1), ?_, ?_⟩
  · refine ⟨torusCharMap (Pi.single j 1), ?_, rfl⟩
    change torusCharMap (Pi.single j 1) ∈
      Algebra.adjoin ℂ (Set.range (torusCharMap (ι := ι) (T := T)))
    exact Algebra.subset_adjoin ⟨Pi.single j 1, rfl⟩
  change torusChar (Pi.single j 1) x ≠ torusChar (Pi.single j 1) y
  rw [torusChar_single, torusChar_single, fourier_one, fourier_one]
  exact fun h => hj (injective_toCircle hT.elim.ne' (Circle.coe_injective h))

open Set Submodule in
private theorem span_torusCharMap_closure_eq_top :
    (span ℂ (range (torusCharMap (ι := ι) (T := T)))).topologicalClosure = ⊤ := by
  rw [← torusCharAlgebra_toSubmodule]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      torusCharAlgebra_separatesPoints)

private theorem toLp_torusCharMap (m : ι → ℤ) :
    ContinuousMap.toLp (E := ℂ) 2 (torusMeasure ι T) ℂ (torusCharMap m) =
      torusCharLp m := by
  refine Lp.ext ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (torusMeasure ι T) (torusCharMap m),
    (memLp_torusChar (T := T) m 2).coeFn_toLp] with θ h₁ h₂
  exact h₁.trans h₂.symm

open Set Submodule in
/-- The Fourier characters span a dense subspace of the torus's `L²` space. -/
theorem span_torusCharLp_closure_eq_top :
    (span ℂ (range (torusCharLp (ι := ι) (T := T)))).topologicalClosure = ⊤ := by
  have hd : DenseRange (ContinuousMap.toLp (E := ℂ) 2 (torusMeasure ι T) ℂ) :=
    ContinuousMap.toLp_denseRange ℂ (torusMeasure ι T) ℂ (by simp)
  simpa only [map_span, ContinuousLinearMap.coe_coe, ← range_comp, Function.comp_def,
    toLp_torusCharMap] using
      hd.topologicalClosure_map_submodule (span_torusCharMap_closure_eq_top (ι := ι) (T := T))

/-- Parseval's identity for the Fourier coefficients already used in the line fields. -/
theorem norm_torusCoeff_eq (f : Lp ℂ 2 (torusMeasure ι T)) : ‖torusCoeff f‖ = ‖f‖ := by
  let B : HilbertBasis (ι → ℤ) ℂ (Lp ℂ 2 (torusMeasure ι T)) :=
    HilbertBasis.mk orthonormal_torusCharLp (span_torusCharLp_closure_eq_top (ι := ι) (T := T)).ge
  have hB : ⇑B = torusCharLp (ι := ι) (T := T) := HilbertBasis.coe_mk _ _
  have h : B.repr f = torusCoeff f := by
    ext k
    rw [B.repr_apply_apply, torusCoeff_apply, show B k = torusCharLp k from congrFun hB k]
  rw [← h, B.repr.norm_map]

/-- Negation preserves Haar probability on the torus. -/
theorem measurePreserving_neg_torus :
    MeasurePreserving (fun θ : ι → AddCircle T => -θ) (torusMeasure ι T) (torusMeasure ι T) :=
  measurePreserving_pi (fun _ : ι => (haarAddCircle : Measure (AddCircle T)))
    (fun _ : ι => (haarAddCircle : Measure (AddCircle T)))
    (fun _ => Measure.measurePreserving_neg (haarAddCircle : Measure (AddCircle T)))

omit hT in
theorem torusChar_neg_arg (m : ι → ℤ) (θ : ι → AddCircle T) :
    torusChar m (-θ) = (starRingEnd ℂ) (torusChar m θ) := by
  rw [← torusChar_neg]
  unfold torusChar
  apply Finset.prod_congr rfl
  intro j _
  simp only [Pi.neg_apply, fourier_apply, smul_neg, neg_smul]

/-- A multiplier satisfying the Fourier conjugation symmetry has real Fourier coefficients. -/
theorem torusCoeff_im_eq_zero {f : (ι → AddCircle T) → ℂ}
    (hf : MemLp f 2 (torusMeasure ι T))
    (hs : ∀ θ, f (-θ) = (starRingEnd ℂ) (f θ)) (k : ι → ℤ) :
    (torusCoeff (hf.toLp f) k).im = 0 := by
  have hcoeff : torusCoeff (hf.toLp f) k =
      ∫ θ, f θ * (starRingEnd ℂ) (torusChar k θ) ∂torusMeasure ι T := by
    rw [torusCoeff_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, (memLp_torusChar k 2).coeFn_toLp] with θ h₁ h₂
    rw [RCLike.inner_apply, h₁]
    rw [torusCharLp, h₂]
  rw [hcoeff, ← Complex.conj_eq_iff_im, ← integral_conj]
  calc
    _ = ∫ θ, f (-θ) * (starRingEnd ℂ) (torusChar k (-θ)) ∂torusMeasure ι T := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun θ => by dsimp; rw [map_mul, hs, torusChar_neg_arg]
    _ = _ := (measurePreserving_neg_torus (ι := ι) (T := T)).integral_comp
      (MeasurableEquiv.neg (ι → AddCircle T)).measurableEmbedding
      (fun θ => f θ * (starRingEnd ℂ) (torusChar k θ))

end OrientedLines.Analysis
