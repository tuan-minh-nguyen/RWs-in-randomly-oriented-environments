module

public import OrientedLines.Model.MultiplierSquareMixing

/-! # Fourier coefficients of real line fields

The actual Fourier line coefficients, their support bound, and the
covariance identity for disjoint Fourier supports.
-/

@[expose] public section

open MeasureTheory Set OrientedLines.Analysis
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines

variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)] (i : OrientedAxis dfix)

noncomputable def multiplierLineCoeffs
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    lp (fun _ : LineIndex dfix => ℝ) 2 :=
  (realPartLp_sliceField_eq_lineField (i := i) (torusCoeff m)).choose

theorem lineField_multiplierLineCoeffs
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    lineField dfix (multiplierLineCoeffs i m) = realPartLp (multiplierField i m) :=
  (realPartLp_sliceField_eq_lineField (i := i) (torusCoeff m)).choose_spec.symm

theorem inner_lineLp_lineField (a : lp (fun _ : LineIndex dfix => ℝ) 2) (b : LineIndex dfix) :
    ⟪lineLp b,lineField dfix a⟫ = a b := by
  classical
  rw [← lineField_single b, inner_lineField, lp.inner_single_left]
  simp

private theorem realPart_smul_line (z : ℂ) (k : LineIndex dfix) :
    realPartLp (z • lineLpC k) = z.re • lineLp k := by
  apply Lp.ext
  filter_upwards [coeFn_realPartLp (z • lineLpC k), Lp.coeFn_smul z (lineLpC k),
    Lp.coeFn_smul z.re (lineLp k), (memLp_lineVarC k 2).coeFn_toLp,
    (memLp_lineVar k 2).coeFn_toLp] with ω h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, Pi.smul_apply, Pi.smul_apply, lineLpC, h₄, lineLp, h₅]
  simp [lineVarC, Complex.mul_re]

private theorem hasSum_multiplierLineExpansion
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) (b : LineIndex dfix) :
    HasSum (fun k : TorusIndex i.1 => (torusCoeff m k).re * (if b = sliceIndex i k then 1 else 0))
      (multiplierLineCoeffs i m b) := by
  classical
  have h := realPartLp.hasSum (hasSum_multiplierField (i := i) m)
  simp only [realPart_smul_line] at h
  have hs := (innerSL ℝ (lineLp b)).hasSum h
  simp only [innerSL_apply_apply, real_inner_smul_right, inner_lineLp] at hs
  rw [← lineField_multiplierLineCoeffs, inner_lineLp_lineField] at hs
  exact hs

theorem multiplierLineCoeffs_slice
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) (k : TorusIndex i.1) :
    multiplierLineCoeffs i m (sliceIndex i k) = (torusCoeff m k).re := by
  classical
  apply (hasSum_multiplierLineExpansion i m (sliceIndex i k)).unique
  convert hasSum_ite_eq k (torusCoeff m k).re using 1
  funext l
  by_cases h : k = l
  · subst l
    simp
  · have hh : sliceIndex i k ≠ sliceIndex i l := fun he => h (injective_sliceIndex i he)
    simp [hh, Ne.symm h]

theorem multiplierLineCoeffs_off_slice
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) {b : LineIndex dfix}
    (hb : b ∉ range (sliceIndex i)) : multiplierLineCoeffs i m b = 0 := by
  classical
  apply (hasSum_multiplierLineExpansion i m b).unique
  convert (hasSum_zero : HasSum (fun _ : TorusIndex i.1 => (0:ℝ)) 0) using 1
  funext k
  have h : b ≠ sliceIndex i k := fun he => hb ⟨k,he.symm⟩
  simp [h]

theorem norm_multiplierLineCoeffs (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    ‖multiplierLineCoeffs i m‖ = ‖realPartLp (multiplierField i m)‖ := by
  rw [← lineField_multiplierLineCoeffs, (lineField dfix).norm_map]

theorem inner_torusCoeff_eq {ι : Type*} [Fintype ι] (f g : Lp ℂ 2 (torusMeasure ι T)) :
    inner ℂ (torusCoeff f) (torusCoeff g) = inner ℂ f g := by
  let A : Lp ℂ 2 (torusMeasure ι T) →ₗᵢ[ℂ] lp (fun _ : ι → ℤ => ℂ) 2 :=
    ⟨torusCoeffHom _ _, norm_torusCoeff_eq⟩
  exact A.inner_map_map f g

theorem inner_multiplierLineCoeffs_eq
    (m n : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (hm : ∀ᵐ ω ∂environmentLaw dfix, (multiplierField i m ω).im = 0)
    (hn : ∀ᵐ ω ∂environmentLaw dfix, (multiplierField i n ω).im = 0) :
    ⟪multiplierLineCoeffs i m,multiplierLineCoeffs i n⟫ = (inner ℂ m n).re := by
  rw [← inner_lineField, lineField_multiplierLineCoeffs, lineField_multiplierLineCoeffs,
    inner_complex_realPart _ _ hm hn, inner_multiplierField, inner_torusCoeff_eq]

theorem inner_multiplierLineCoeffs_disjoint
    (m n : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (hm : ∀ᵐ ω ∂environmentLaw dfix, (multiplierField i m ω).im = 0)
    (hn : ∀ᵐ ω ∂environmentLaw dfix, (multiplierField i n ω).im = 0)
    (h : ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} T, m θ = 0 ∨ n θ = 0) :
    ⟪multiplierLineCoeffs i m,multiplierLineCoeffs i n⟫ = 0 := by
  rw [inner_multiplierLineCoeffs_eq i m n hm hn, L2.inner_def]
  have hz : (∫ θ, inner ℂ (m θ) (n θ) ∂torusMeasure {j : Axis // j ≠ i.1} T) = 0 := by
    rw [integral_congr_ae (g := fun _ => 0) ?_, integral_zero]
    filter_upwards [h] with θ hθ
    rcases hθ with hθ | hθ <;> simp [hθ]
  rw [hz]
  rfl

theorem inner_multiplierLineCoeffs_other_axis (j : OrientedAxis dfix) (hij : i ≠ j)
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (n : Lp ℂ 2 (torusMeasure {k : Axis // k ≠ j.1} T)) :
    ⟪multiplierLineCoeffs i m,multiplierLineCoeffs j n⟫ = 0 := by
  rw [lp.inner_eq_tsum]
  trans ∑' b : LineIndex dfix, (0:ℝ)
  swap
  · simp
  apply tsum_congr
  intro b
  by_cases hb : b ∈ range (sliceIndex i)
  · obtain ⟨k,rfl⟩ := hb
    have hf : sliceIndex i k ∉ range (sliceIndex j) := by
      rintro ⟨l,hl⟩
      exact hij (congrArg Sigma.fst hl).symm
    rw [multiplierLineCoeffs_off_slice j n hf, inner_zero_right]
  · rw [multiplierLineCoeffs_off_slice i m hb, inner_zero_left]

end OrientedLines

namespace OrientedLines.Analysis
variable {ι : Type*} [Fintype ι] {T : ℝ} [Fact (0 < T)]

theorem torusCoeff_norm_le_of_support (m : Lp ℂ 2 (torusMeasure ι T))
    {S : Set (ι → AddCircle T)} (hS : MeasurableSet S)
    (hm : ∀ᵐ θ ∂torusMeasure ι T, θ ∉ S → m θ = 0) (k : ι → ℤ) :
    ‖torusCoeff m k‖ ≤ Real.sqrt ((torusMeasure ι T).real S) * ‖m‖ := by
  let μ := torusMeasure ι T
  let f := S.indicator (torusChar k)
  have hf : MemLp f 2 μ := by
    apply (memLp_torusChar k 2).indicator hS
  let g := hf.toLp f
  have heq : inner ℂ (torusCharLp k) m = inner ℂ g m := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_torusChar k 2).coeFn_toLp, hf.coeFn_toLp, hm] with θ hθ hg hz
    change torusCharLp k θ = torusChar k θ at hθ
    change g θ = f θ at hg
    rw [hθ,hg]
    by_cases h : θ ∈ S
    · rw [show f θ = torusChar k θ from indicator_of_mem h _]
    · rw [hz h, inner_zero_right, inner_zero_right]
  have hnorm : ‖g‖ = Real.sqrt (μ.real S) := by
    have hs : ‖g‖^2 = μ.real S := by
      apply Complex.ofReal_injective
      calc
        ((‖g‖^2 : ℝ):ℂ) = inner ℂ g g := by
          rw [Complex.ofReal_pow]
          exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g).symm
        _ = ∫ θ, ((S.indicator (fun _ => (1:ℝ)) θ : ℝ):ℂ) ∂μ := by
          rw [L2.inner_def]
          apply integral_congr_ae
          filter_upwards [hf.coeFn_toLp] with θ hθ
          change g θ = f θ at hθ
          rw [hθ]
          by_cases h : θ ∈ S
          · rw [show f θ = torusChar k θ from indicator_of_mem h _, indicator_of_mem h]
            rw [inner_self_eq_norm_sq_to_K, norm_torusChar]
            norm_num
          · rw [show f θ = 0 from indicator_of_notMem h _, indicator_of_notMem h]
            simp
        _ = _ := by rw [integral_complex_ofReal, integral_indicator hS, integral_const]; simp
    rw [← Real.sqrt_sq (norm_nonneg g), hs]
  rw [torusCoeff_apply,heq,← hnorm]
  exact norm_inner_le_norm _ _

theorem cutLp_coeff_real {σ : ι → ℝ} (K : Cutoff σ T)
    (hK : ∀ θ, -θ ∈ K.set ↔ θ ∈ K.set) (j : ι) (k : ι → ℤ) :
    (torusCoeff (cutLp K j) k).im = 0 := by
  apply torusCoeff_im_eq_zero
  intro θ
  by_cases hθ : θ ∈ K.set
  · rw [cutMul, indicator_of_mem ((hK θ).2 hθ), cutMul, indicator_of_mem hθ, denom_neg]
    have hh : fourier (T := T) 1 ((-θ) j) = (starRingEnd ℂ) (fourier 1 (θ j)) := by
      rw [Pi.neg_apply,fourier_apply,smul_neg,fourier_neg']
    rw [hh]
    simp
  · rw [cutMul, indicator_of_notMem (mt (hK θ).1 hθ), cutMul, indicator_of_notMem hθ]
    simp

end OrientedLines.Analysis
