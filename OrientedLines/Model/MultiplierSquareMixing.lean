module

public import OrientedLines.Model.MultiplierField
public import OrientedLines.Model.LineSquareCovariance
import OrientedLines.Analysis.FourierEnergy

/-!
# Spatial correlation of a squared real multiplier field

For variance bounds, the diagonal correction in the Rademacher fourth
moment is nonpositive. The remaining term is controlled by Parseval
for the squared Fourier multiplier.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set OrientedLines.Analysis
open scoped ENNReal NNReal
namespace OrientedLines

variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)] (i : OrientedAxis dfix)

private theorem multiplier_square_memLp (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    {B : ℝ} (hm : ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} T, ‖m θ‖ ≤ B) :
    MemLp (fun θ => ((‖m θ‖ ^ 2 : ℝ) : ℂ)) 2 (torusMeasure {j : Axis // j ≠ i.1} T) := by
  have h : AEStronglyMeasurable (fun θ => ((‖m θ‖ ^ 2 : ℝ) : ℂ))
      (torusMeasure {j : Axis // j ≠ i.1} T) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (by
      change AEStronglyMeasurable ((fun θ => ‖m θ‖) ^ (2 : ℕ)) _
      exact (Lp.aestronglyMeasurable m).norm.pow _)
  refine MemLp.of_bound h (B ^ 2) ?_
  filter_upwards [hm] with θ hθ
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hθ 2

theorem inner_complex_realPart (f g : Lp ℂ 2 (environmentLaw dfix))
    (hf : ∀ᵐ ω ∂environmentLaw dfix, (f ω).im = 0)
    (hg : ∀ᵐ ω ∂environmentLaw dfix, (g ω).im = 0) :
    inner ℝ (realPartLp f) (realPartLp g) = (inner ℂ f g).re := by
  rw [L2.inner_def, L2.inner_def]
  have h := integral_re (L2.integrable_inner (𝕜 := ℂ) f g)
  change (∫ ω, (inner ℂ (f ω) (g ω)).re ∂environmentLaw dfix) =
    (∫ ω, inner ℂ (f ω) (g ω) ∂environmentLaw dfix).re at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [coeFn_realPartLp f, coeFn_realPartLp g, hf, hg] with ω h₁ h₂ h₃ h₄
  rw [Real.inner_apply, h₁, h₂]
  simp [RCLike.inner_apply, Complex.mul_re, h₃, h₄, mul_comm]

theorem ae_im_translateLpC (x : Lattice) (f : Lp ℂ 2 (environmentLaw dfix))
    (hf : ∀ᵐ ω ∂environmentLaw dfix, (f ω).im = 0) :
    ∀ᵐ ω ∂environmentLaw dfix, (translateLpC x f ω).im = 0 := by
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_translate x),
    (measurePreserving_translate (dfix := dfix) x).quasiMeasurePreserving.ae hf]
      with ω h₁ h₂
  change translateLpC x f ω = f (translate x ω) at h₁
  rw [h₁]
  exact h₂

private theorem torusCoeff_sq_norm (m P : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (hP : P =ᵐ[torusMeasure {j : Axis // j ≠ i.1} T] fun θ => ((‖m θ‖ ^ 2 : ℝ) : ℂ))
    (k : TorusIndex i.1) :
    torusCoeff P k = inner ℂ (charMul k m) m := by
  rw [torusCoeff_apply, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hP, (memLp_torusChar (T := T) k 2).coeFn_toLp, coeFn_charMul k m]
      with θ h₁ h₂ h₃
  change torusCharLp k θ = torusChar k θ at h₂
  simp only [RCLike.inner_apply, h₁, h₂, h₃, map_mul]
  have hnorm := Complex.mul_conj (m θ)
  rw [Complex.normSq_eq_norm_sq] at hnorm
  rw [← hnorm]
  ring

private theorem inner_multiplierField_translate_eq_integral
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) (x : Lattice) :
    inner ℂ (translateLpC x (multiplierField i m)) (multiplierField i m) =
      inner ℂ (charMul (transversePart i.1 x) m) m := by
  rw [translateLpC_multiplierField, inner_multiplierField]
  let E := Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)
  let F := lp (fun _ : TorusIndex i.1 => ℂ) 2
  let A : E →ₗᵢ[ℂ] F := ⟨torusCoeffHom _ _ , norm_torusCoeff_eq⟩
  exact A.inner_map_map _ _

theorem inner_multiplierField_translate_eq_integral'
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) (x : Lattice) :
    inner ℂ (multiplierField i m) (translateLpC x (multiplierField i m)) =
      inner ℂ m (charMul (transversePart i.1 x) m) := by
  rw [← inner_conj_symm, inner_multiplierField_translate_eq_integral, inner_conj_symm]

theorem norm_torusLp_sq (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    ‖m‖ ^ 2 = ∫ θ, ‖m θ‖ ^ 2 ∂torusMeasure {j : Axis // j ≠ i.1} T := by
  apply Complex.ofReal_injective
  calc
    ((‖m‖ ^ 2 : ℝ) : ℂ) = inner ℂ m m := by
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) m).symm
    _ = _ := by
      rw [L2.inner_def, ← integral_complex_ofReal]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun θ => by
        change inner ℂ (m θ) (m θ) = ((‖m θ‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.ofReal_pow]
        exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (m θ)

/-- The spatial correlation of a real multiplier field is square summable
over its transverse plane, with the sharp dependence on the multiplier
supremum. No truncation of the scenery is involved. -/
theorem summable_multiplierField_real_correlation_sq
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (hreal : ∀ᵐ ω ∂environmentLaw dfix, (multiplierField i m ω).im = 0)
    {B : ℝ} (_hB : 0 ≤ B) (hm : ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} T, ‖m θ‖ ≤ B) :
    let g := realPartLp (multiplierField i m)
    let c := fun k : TorusIndex i.1 =>
      inner ℝ (transLp ((transverseEquiv i.1).symm k).1 g) g
    Summable (fun k => c k ^ 2) ∧ (∑' k, c k ^ 2) ≤ B ^ 2 * ‖g‖ ^ 2 := by
  let μ := torusMeasure {j : Axis // j ≠ i.1} T
  let g := realPartLp (multiplierField i m)
  let c := fun k : TorusIndex i.1 => inner ℝ (transLp ((transverseEquiv i.1).symm k).1 g) g
  let hP := multiplier_square_memLp i m hm
  let P : Lp ℂ 2 μ := hP.toLp _
  have hp : P =ᵐ[μ] fun θ => ((‖m θ‖ ^ 2 : ℝ) : ℂ) := hP.coeFn_toLp
  have hcoef (k : TorusIndex i.1) : c k = (torusCoeff P k).re := by
    let x := ((transverseEquiv i.1).symm k).1
    have hx : transversePart i.1 x = k := (transverseEquiv i.1).apply_symm_apply k
    change inner ℝ (transLp x g) g = _
    rw [← realPartLp_translate, inner_complex_realPart _
      _ (ae_im_translateLpC x _ hreal) hreal,
      inner_multiplierField_translate_eq_integral, hx, torusCoeff_sq_norm i m P hp]
  have hsum : HasSum (fun k => ‖torusCoeff P k‖ ^ 2) (‖torusCoeff P‖ ^ 2) := by
    have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (torusCoeff P)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hpoint (k : TorusIndex i.1) : c k ^ 2 ≤ ‖torusCoeff P k‖ ^ 2 := by
    rw [hcoef k, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have hs : Summable (fun k => c k ^ 2) := hsum.summable.of_nonneg_of_le
    (fun k => sq_nonneg _) hpoint
  refine ⟨hs, ?_⟩
  apply (hs.tsum_le_tsum hpoint hsum.summable).trans
  rw [hsum.tsum_eq, norm_torusCoeff_eq, norm_realPartLp_eq _ hreal, norm_multiplierField_eq,
    norm_torusLp_sq i P, norm_torusLp_sq i m, ← integral_const_mul]
  have hPi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable P)).mp (Lp.memLp P)
  have hmi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable m)).mp (Lp.memLp m)
  apply integral_mono_ae hPi (hmi.const_mul _)
  filter_upwards [hp, hm] with θ hθ hb
  rw [hθ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two (‖m θ‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb _) (sq_nonneg _)

/-- The square covariance is bounded above by twice the squared linear
correlation. No absolute value of the square covariance is needed for
the variance of an accumulated bracket. -/
theorem covariance_realMultiplierSquare_le
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) (x : Lattice) :
    let g := realPartLp (multiplierField i m)
    cov[fun ω => (transLp x g) ω ^ 2, fun ω => g ω ^ 2; environmentLaw dfix] ≤
      2 * inner ℝ (transLp x g) g ^ 2 := by
  let g := realPartLp (multiplierField i m)
  obtain ⟨a, ha⟩ := realPartLp_sliceField_eq_lineField (i := i) (torusCoeff m)
  obtain ⟨b, hb⟩ := realPartLp_sliceField_eq_lineField (i := i)
    (torusCoeff (charMul (transversePart i.1 x) m))
  have ha' : g = lineField dfix a := ha
  have hb' : transLp x g = lineField dfix b := by
    rw [← realPartLp_translate, translateLpC_multiplierField]
    exact hb
  change cov[fun ω => (transLp x g) ω ^ 2, fun ω => g ω ^ 2; environmentLaw dfix] ≤ _
  have hInner : inner ℝ (transLp x g) g = inner ℝ b a := by
    rw [hb', ha', inner_lineField]
  rw [hInner, hb', ha', covariance_lineField_sq]
  have h : 0 ≤ ∑' k, (b k * a k) ^ 2 := tsum_nonneg fun k => sq_nonneg _
  linarith

local instance mixingPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem denom_on_cutoff_lower
    {R : ℝ} (hR : 1 ≤ R) {θ : {j : Axis // j ≠ i.1} → AddCircle (2 * Real.pi)}
    (hθ : θ ∈ (ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ i.1} => by norm_num :
        ∀ _ : {j : Axis // j ≠ i.1}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le hR))).set) :
    2 / Real.pi ^ 2 * R⁻¹ ^ 2 ≤ denom (fun _ => (1 / 2 : ℝ)) θ := by
  let x := fun j => (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (θ j) : ℝ)
  have hx (j : {j : Axis // j ≠ i.1}) : |x j| ≤ Real.pi := by
    have H := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (θ j)).2
    change -Real.pi < x j ∧ x j ≤ -Real.pi + 2 * Real.pi at H
    exact abs_le.mpr ⟨H.1.le, by linarith only [H.2]⟩
  have hθ' : (fun j => (x j : AddCircle (2 * Real.pi))) = θ := funext fun _ =>
    AddCircle.coe_equivIoc
  have hsum : R⁻¹ ^ 2 ≤ ∑ j, x j ^ 2 := by
    rw [ballComplCutoff_set] at hθ
    change R⁻¹ ^ 2 ≤ ∑ j, ‖θ j‖ ^ 2 at hθ
    have hnorm (j : {j : Axis // j ≠ i.1}) : ‖θ j‖ = |x j| := by
      rw [← congrFun hθ' j]
      apply (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).2
      simpa [abs_of_pos (show 0 < 2 * Real.pi by positivity)] using hx j
    simpa only [hnorm, sq_abs] using hθ
  rw [← hθ', denom_half_coe]
  apply (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    linarith only [Real.cos_le_one_sub_mul_cos_sq (hx j)]

private theorem aebound_corrector_gradient_multiplier (j : {j : Axis // j ≠ i.1})
    {R : ℝ} (hR : 1 ≤ R) :
    let K := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ i.1} => by norm_num :
        ∀ _ : {j : Axis // j ≠ i.1}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le hR))
    let m := (-2 : ℂ) • cutLp K j
    ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} (2 * Real.pi), ‖m θ‖ ≤ Real.pi * R := by
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : {j : Axis // j ≠ i.1} => by norm_num :
      ∀ _ : {j : Axis // j ≠ i.1}, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  let m := (-2 : ℂ) • cutLp K j
  have hcoeff : cutLp K j =ᵐ[torusMeasure {j : Axis // j ≠ i.1} (2 * Real.pi)]
      cutMul (fun _ => (1 / 2 : ℝ)) K.set j := MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_smul (-2 : ℂ) (cutLp K j), hcoeff] with θ h₁ h₂
  change ‖m θ‖ ≤ Real.pi * R
  rw [show m θ = (-2 : ℂ) • cutLp K j θ from h₁, h₂]
  by_cases hθ : θ ∈ K.set
  · let D := denom (fun _ => (1 / 2 : ℝ)) θ
    have hD : 0 < D := lt_of_lt_of_le (by positivity) (denom_on_cutoff_lower i hR hθ)
    have hterm : ‖1 - fourier 1 (θ j)‖ ^ 2 ≤ 2 * D := by
      have H : (1 / 2 : ℝ) * ‖1 - fourier 1 (θ j)‖ ^ 2 ≤ D :=
        Finset.single_le_sum (f := fun k => (1 / 2 : ℝ) * ‖1 - fourier 1 (θ k)‖ ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ j)
      linarith only [H]
    have hratio : 2 / D ≤ (Real.pi * R) ^ 2 := by
      rw [div_le_iff₀ hD]
      have h := mul_le_mul_of_nonneg_left (denom_on_cutoff_lower i hR hθ)
        (sq_nonneg (Real.pi * R))
      change (Real.pi * R) ^ 2 * (2 / Real.pi ^ 2 * R⁻¹ ^ 2) ≤ _ at h
      rwa [show (Real.pi * R) ^ 2 * (2 / Real.pi ^ 2 * R⁻¹ ^ 2) = 2 by
        field_simp [Real.pi_pos.ne', (zero_lt_one.trans_le hR).ne']] at h
    rw [cutMul, indicator_of_mem hθ, smul_eq_mul]
    change ‖(-2 : ℂ) * ((↑(1 / 2 : ℝ) : ℂ) * (1 - fourier 1 (θ j)) / (D : ℂ))‖ ≤ _
    rw [← mul_div_assoc, ← mul_assoc, show (-2 : ℂ) * (↑(1 / 2 : ℝ) : ℂ) = -1 by norm_num,
      neg_one_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
    have hq : ‖1 - fourier 1 (θ j)‖ ^ 2 / D ^ 2 ≤ 2 / D := by
      rw [div_le_div_iff₀ (by positivity) hD]
      nlinarith only [mul_le_mul_of_nonneg_right hterm hD.le]
    exact le_of_sq_le_sq (by rw [div_pow]; exact hq.trans hratio) (by positivity)
  · rw [cutMul, indicator_of_notMem hθ, smul_zero, norm_zero]
    positivity

private theorem multiplierSquare_profile
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (hreal : ∀ᵐ ω ∂environmentLaw dfix, (multiplierField i m ω).im = 0)
    {B : ℝ} (hB : 0 ≤ B) (hm : ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} T, ‖m θ‖ ≤ B) :
    let g := realPartLp (multiplierField i m)
    let c := fun k : TorusIndex i.1 =>
      2 * inner ℝ (transLp ((transverseEquiv i.1).symm k).1 g) g ^ 2
    Summable c ∧ (∑' k, c k) ≤ 2 * B ^ 2 * ‖g‖ ^ 2 ∧
      ∀ k, cov[fun ω => (transLp ((transverseEquiv i.1).symm k).1 g) ω ^ 2,
        fun ω => g ω ^ 2; environmentLaw dfix] ≤ c k := by
  let g := realPartLp (multiplierField i m)
  let c (k : TorusIndex i.1) := inner ℝ (transLp ((transverseEquiv i.1).symm k).1 g) g ^ 2
  have hS := summable_multiplierField_real_correlation_sq i m hreal hB hm
  change Summable (fun k => 2 * c k) ∧ (∑' k, 2 * c k) ≤ _ ∧ _
  refine ⟨hS.1.mul_left 2, ?_, ?_⟩
  · rw [tsum_mul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left hS.2 (by norm_num)
  · intro k
    exact covariance_realMultiplierSquare_le i m ((transverseEquiv i.1).symm k).1

/-- The squared gradient of the one-direction cutoff corrector has a
summable upper covariance profile of order (R^2) times the gradient energy.
The signed square covariance need not itself be nonnegative. -/
theorem cutoffGradient_squareCovariance_profile (j : {j : Axis // j ≠ i.1})
    {R : ℝ} (hR : 1 ≤ R) :
    let K := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ i.1} => by norm_num :
        ∀ _ : {j : Axis // j ≠ i.1}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le hR))
    let u := realFourierCorrector i K
    let g := transLp (unitVec j.1) u - u
    let c := fun k : TorusIndex i.1 =>
      2 * inner ℝ (transLp ((transverseEquiv i.1).symm k).1 g) g ^ 2
    Summable c ∧ (∑' k, c k) ≤ 2 * (Real.pi * R) ^ 2 * ‖g‖ ^ 2 ∧
      ∀ k, cov[fun ω => (transLp ((transverseEquiv i.1).symm k).1 g) ω ^ 2,
        fun ω => g ω ^ 2; environmentLaw dfix] ≤ c k := by
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : {j : Axis // j ≠ i.1} => by norm_num :
      ∀ _ : {j : Axis // j ≠ i.1}, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  let u := realFourierCorrector i K
  let g := transLp (unitVec j.1) u - u
  let m := (-2 : ℂ) • cutLp K j
  have hF : fieldGrad j.1 (fourierCorrector i K) = multiplierField i m := by
    rw [fieldGrad_fourierCorrector K j.2]
    exact (multiplierField_smul (-2 : ℂ) (cutLp K j)).symm
  have hg : g = realPartLp (multiplierField i m) := by
    rw [← hF, realPartLp_fieldGrad]
    rfl
  have hK : ∀ θ, -θ ∈ K.set ↔ θ ∈ K.set := ballComplCutoff_neg_mem _ _
  have hreal := ae_im_fieldGrad_eq_zero j.1 _ (ae_im_fourierCorrector_eq_zero K hK)
  rw [hF] at hreal
  have hm := aebound_corrector_gradient_multiplier i j hR
  have hprof := multiplierSquare_profile i m hreal (B := Real.pi * R) (by positivity) hm
  let c (k : TorusIndex i.1) := 2 * inner ℝ (transLp ((transverseEquiv i.1).symm k).1 g) g ^ 2
  change Summable c ∧ (∑' k, c k) ≤ 2 * (Real.pi * R) ^ 2 * ‖g‖ ^ 2 ∧
    ∀ k, cov[fun ω => (transLp ((transverseEquiv i.1).symm k).1 g) ω ^ 2,
      fun ω => g ω ^ 2; environmentLaw dfix] ≤ c k
  simpa only [c, hg] using hprof

end OrientedLines
