module

public import OrientedLines.Model.TransverseSceneryAverages
public import OrientedLines.Model.MultiplierSquareMixing
import OrientedLines.Analysis.PoissonPairPolynomial

/-!
# Spectral averages of a linear scenery along the transverse walk

A multiplier with a squared norm divisible by the transverse symbol
has an additive second moment bounded by a constant times the number
of steps and the remaining multiplier energy.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set Filter OrientedLines.Analysis
open scoped ENNReal NNReal
namespace OrientedLines

local instance markSpectralPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private abbrev Free := {j : Axis // j ≠ 0}
private abbrev Torus := Free → AddCircle (2 * Real.pi)
private noncomputable abbrev μT := torusMeasure Free (2 * Real.pi)
private noncomputable abbrev symbol (θ : Torus) : ℝ :=
  denom (fun _ => (1 / 2 : ℝ)) θ
private noncomputable abbrev stepSymbol (θ : Torus) : ℝ := 1 - symbol θ / 3

private theorem inner_transverse_realMultiplier
    (m : Lp ℂ 2 μT) (k : TorusIndex 0)
    (hreal : ∀ᵐ ω ∂environmentLaw 1,
      (multiplierField (⟨0, by decide⟩ : OrientedAxis 1) m ω).im = 0) :
    let g := realPartLp (multiplierField (⟨0, by decide⟩ : OrientedAxis 1) m)
    inner ℝ (transLp (liftMarkPlane k) g) g =
      (∫ θ, torusChar k θ * ((‖m θ‖ ^ 2 : ℝ) : ℂ) ∂μT).re := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let x := liftMarkPlane k
  let F := multiplierField i m
  let g := realPartLp F
  change inner ℝ (transLp x g) g = _
  rw [real_inner_comm, ← realPartLp_translate,
    inner_complex_realPart F _ hreal (ae_im_translateLpC x F hreal),
    inner_multiplierField_translate_eq_integral' i m x, transversePart_liftMarkPlane, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [coeFn_charMul k m] with θ hθ
  simp only [RCLike.inner_apply, hθ]
  have h := Complex.mul_conj (m θ)
  rw [Complex.normSq_eq_norm_sq] at h
  rw [← h]
  ring

theorem integral_markPlane_char (n : ℕ) (θ : {j : Axis // j ≠ 0} → AddCircle (2 * Real.pi)) :
    (∫ p, torusChar (markPlaneState p n) θ ∂markLaw) = ((1 - denom (fun _ => (1 / 2 : ℝ)) θ / 3 : ℝ) : ℂ) ^ n := by
  have h := integral_transverseMarkChar n θ
  have he (p : ℕ → TransverseMark) :
      markPlaneState p n = fun j : Free => ∑ k ∈ Finset.range n, transverseMarkJump (p k) j.1 := by
    funext j
    simp [markPlaneState, transversePart, Finset.sum_apply]
  simp_rw [he]
  simpa only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_ofNat] using h

private theorem measurable_mark_state_char (n : ℕ) :
    Measurable (fun p : (ℕ → TransverseMark) × Torus =>
      torusChar (markPlaneState p.1 n) p.2) := by
  let A : TorusIndex 0 × Torus → ℂ := fun q => torusChar q.1 q.2
  let V : (ℕ → TransverseMark) × Torus → TorusIndex 0 × Torus :=
    fun p => (markPlaneState p.1 n, p.2)
  have ha : Measurable A :=
    measurable_from_prod_countable_right fun x => (continuous_torusChar x).measurable
  have hv : Measurable V := ((measurable_markPlaneState n).comp measurable_fst).prodMk measurable_snd
  change Measurable (A ∘ V)
  exact ha.comp hv

private theorem integral_markScenery_mul_fourier
    (m : Lp ℂ 2 μT)
    (hreal : ∀ᵐ ω ∂environmentLaw 1,
      (multiplierField (⟨0, by decide⟩ : OrientedAxis 1) m ω).im = 0)
    (k n : ℕ) :
    let g := realPartLp (multiplierField (⟨0, by decide⟩ : OrientedAxis 1) m)
    (∫ p, markScenery g k p * markScenery g (k+n) p ∂(environmentLaw 1).prod markLaw) =
      ∫ θ, stepSymbol θ ^ n * ‖m θ‖ ^ 2 ∂μT := by
  let g := realPartLp (multiplierField (⟨0, by decide⟩ : OrientedAxis 1) m)
  change (∫ p, markScenery g k p * markScenery g (k+n) p ∂(environmentLaw 1).prod markLaw) = _
  rw [integral_markScenery_mul]
  have hh (p : ℕ → TransverseMark) :
      inner ℝ (transLp (liftMarkPlane (markPlaneState p n)) g) g =
        (∫ θ, torusChar (markPlaneState p n) θ * ((‖m θ‖ ^ 2 : ℝ) : ℂ) ∂μT).re :=
    inner_transverse_realMultiplier m (markPlaneState p n) hreal
  simp_rw [hh]
  let F (p : (ℕ → TransverseMark) × Torus) : ℂ :=
    torusChar (markPlaneState p.1 n) p.2 * ((‖m p.2‖ ^ 2 : ℝ) : ℂ)
  have hM := measurable_mark_state_char n
  have hi₀ : Integrable (fun θ => ‖m θ‖ ^ 2) μT :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable m)).mp (Lp.memLp m)
  have hi : Integrable F (markLaw.prod μT) := by
    refine (hi₀.comp_snd markLaw).mono' (hM.aestronglyMeasurable.mul ?_) ?_
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hi₀.comp_snd markLaw).aestronglyMeasurable
    · exact Eventually.of_forall fun p => by
        dsimp only [F]
        rw [norm_mul, norm_torusChar, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _)]
  have hRe : (∫ p, (∫ θ, F (p, θ) ∂μT).re ∂markLaw) =
      (∫ p, ∫ θ, F (p, θ) ∂μT ∂markLaw).re :=
    integral_re hi.integral_prod_left
  change (∫ p, (∫ θ, F (p, θ) ∂μT).re ∂markLaw) = _
  rw [hRe, ← integral_prod F hi, integral_prod_symm F hi]
  have hθ (θ : Torus) :
      (∫ p, F (p, θ) ∂markLaw) = ((stepSymbol θ ^ n * ‖m θ‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [F]
    rw [integral_mul_const, integral_markPlane_char, Complex.ofReal_mul, Complex.ofReal_pow]
    simp only [Complex.ofReal_pow]
  simp_rw [hθ]
  rw [integral_complex_ofReal, Complex.ofReal_re]

private theorem symbol_le_six_mul_one_sub_abs (θ : Torus) :
    symbol θ ≤ 6 * (1 - |stepSymbol θ|) := by
  have h := transverse_denom_bounds θ
  by_cases hs : 0 ≤ stepSymbol θ
  · rw [abs_of_nonneg hs]
    dsimp [stepSymbol, symbol] at *
    linarith only [h.1]
  · rw [abs_of_nonpos (le_of_not_ge hs)]
    dsimp [stepSymbol, symbol] at *
    linarith only [h.2]

private theorem mul_geom_abs_step_bound (θ : Torus) (n : ℕ) :
    symbol θ * (∑ k ∈ Finset.range n, |stepSymbol θ| ^ (k + 1)) ≤ 6 := by
  let w := |stepSymbol θ|
  have hw : 0 ≤ w := abs_nonneg _
  have hS := symbol_le_six_mul_one_sub_abs θ
  have hw1 : w ≤ 1 := by
    change symbol θ ≤ 6 * (1 - w) at hS
    have h := (transverse_denom_bounds θ).1
    linarith only [h, hS]
  change symbol θ * (∑ k ∈ Finset.range n, w ^ (k + 1)) ≤ 6
  calc
    _ ≤ symbol θ * (∑ k ∈ Finset.range n, w ^ k) := by
      apply mul_le_mul_of_nonneg_left _ (transverse_denom_bounds θ).1
      apply Finset.sum_le_sum
      intro k _
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hw _) hw1
    _ ≤ (6 * (1 - w)) * (∑ k ∈ Finset.range n, w ^ k) :=
      mul_le_mul_of_nonneg_right (symbol_le_six_mul_one_sub_abs θ)
        (Finset.sum_nonneg fun _ _ => pow_nonneg hw _)
    _ = 6 * (1 - w ^ n) := by
      rw [mul_assoc, mul_comm (1 - w), geom_sum_mul_neg]
    _ ≤ _ := by nlinarith only [pow_nonneg hw n]

private theorem abs_step_le_one (θ : Torus) : |stepSymbol θ| ≤ 1 := by
  have h := transverse_denom_bounds θ
  apply abs_le.mpr
  constructor <;> dsimp [stepSymbol, symbol] <;> linarith only [h.1, h.2]

private theorem markScenery_pair_fourier
    (m : Lp ℂ 2 μT)
    (hreal : ∀ᵐ ω ∂environmentLaw 1,
      (multiplierField (⟨0, by decide⟩ : OrientedAxis 1) m ω).im = 0)
    (k l : ℕ) :
    let g := realPartLp (multiplierField (⟨0, by decide⟩ : OrientedAxis 1) m)
    (∫ p, markScenery g k p * markScenery g l p ∂(environmentLaw 1).prod markLaw) =
      ∫ θ, (if k = l then (1 : ℝ) else stepSymbol θ ^ (max k l - min k l)) *
        ‖m θ‖ ^ 2 ∂μT := by
  rcases lt_trichotomy k l with h | rfl | h
  · simpa only [Nat.add_sub_of_le h.le, if_neg h.ne, max_eq_right h.le, min_eq_left h.le]
      using integral_markScenery_mul_fourier m hreal k (l-k)
  · simpa only [add_zero, if_true, pow_zero]
      using integral_markScenery_mul_fourier m hreal k 0
  · simpa only [Nat.add_sub_of_le h.le, if_neg h.ne', max_eq_left h.le, min_eq_right h.le,
      mul_comm (markScenery _ l _)] using integral_markScenery_mul_fourier m hreal l (k-l)

/-- Exact second moment of the sum of linear scenery observations along the
transverse path, expressed through the powers of the original step symbol. -/
theorem integral_markScenery_sum_sq_fourier
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ 0} (2 * Real.pi)))
    (hreal : ∀ᵐ ω ∂environmentLaw 1,
      (multiplierField (⟨0, by decide⟩ : OrientedAxis 1) m ω).im = 0) (N : ℕ) :
    let g := realPartLp (multiplierField (⟨0, by decide⟩ : OrientedAxis 1) m)
    (∫ p, (∑ k ∈ Finset.range N, markScenery g k p) ^ 2 ∂(environmentLaw 1).prod markLaw) =
      ∫ θ, ((N : ℝ) + 2 * (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range k,
        (1 - denom (fun _ => (1 / 2 : ℝ)) θ / 3) ^ (l+1))) * ‖m θ‖ ^ 2
          ∂torusMeasure {j : Axis // j ≠ 0} (2 * Real.pi) := by
  let g := realPartLp (multiplierField (⟨0, by decide⟩ : OrientedAxis 1) m)
  let W (k l : ℕ) (θ : Torus) : ℝ :=
    if k = l then 1 else stepSymbol θ ^ (max k l - min k l)
  have hI (k l : ℕ) : Integrable (fun p => markScenery g k p * markScenery g l p)
      ((environmentLaw 1).prod markLaw) := (memLp_markScenery g k).integrable_mul (memLp_markScenery g l)
  have hmi : Integrable (fun θ => ‖m θ‖ ^ 2) μT :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable m)).mp (Lp.memLp m)
  have hW (k l : ℕ) : Integrable (fun θ => W k l θ * ‖m θ‖ ^ 2) μT := by
    have hm : Measurable (W k l) := by
      classical
      by_cases h : k = l
      · simp [W, h]
      · have hstep : Continuous stepSymbol :=
          continuous_const.sub ((continuous_denom _).div_const 3)
        simpa only [W, h, if_false] using hstep.measurable.pow_const (max k l - min k l)
    refine hmi.mono' (hm.aestronglyMeasurable.mul hmi.aestronglyMeasurable)
      (Eventually.of_forall fun θ => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    apply mul_le_of_le_one_left (sq_nonneg _)
    classical
    by_cases h : k = l
    · simp [W, h]
    · simp only [W, h, if_false, norm_pow, Real.norm_eq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_step_le_one θ) _).trans_eq (one_pow _)
  change (∫ p, (∑ k ∈ Finset.range N, markScenery g k p) ^ 2 ∂_) = _
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hI k l]
  simp_rw [integral_finsetSum _ fun l _ => hI _ l]
  have hp (k l : ℕ) : (∫ p, markScenery g k p * markScenery g l p
      ∂(environmentLaw 1).prod markLaw) = ∫ θ, W k l θ * ‖m θ‖ ^ 2 ∂μT :=
    markScenery_pair_fourier m hreal k l
  simp_rw [hp, ← integral_finsetSum _ fun l _ => hW _ l, ← integral_finsetSum _
    fun k _ => integrable_finsetSum _ fun l _ => hW k l, ← Finset.sum_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun θ => by
    change (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, W k l θ) * ‖m θ‖ ^ 2 = _
    unfold W
    rw [sum_lag N 1 (fun d => stepSymbol θ ^ d), mul_one]
    simp only [stepSymbol, symbol, pow_two]

/-- A linear scenery with squared multiplier bounded by a constant times the
transverse symbol times a remaining square-integrable multiplier. Its time
sum has variance bounded uniformly in the cutoff by the remaining energy. -/
theorem integral_markScenery_sum_sq_spectral_le
    (m u : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ 0} (2 * Real.pi)))
    (hreal : ∀ᵐ ω ∂environmentLaw 1,
      (multiplierField (⟨0, by decide⟩ : OrientedAxis 1) m ω).im = 0)
    {D : ℝ} (hD : 0 ≤ D)
    (hdom : ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ 0} (2 * Real.pi),
      ‖m θ‖ ^ 2 ≤ D * denom (fun _ => (1 / 2 : ℝ)) θ * ‖u θ‖ ^ 2) (N : ℕ) :
    let g := realPartLp (multiplierField (⟨0, by decide⟩ : OrientedAxis 1) m)
    (∫ p, (∑ k ∈ Finset.range N, markScenery g k p) ^ 2 ∂(environmentLaw 1).prod markLaw) ≤
      16 * N * D * ‖u‖ ^ 2 := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let g := realPartLp (multiplierField i m)
  let W (θ : Torus) := (N : ℝ) + 2 * (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range k,
    stepSymbol θ ^ (l+1))
  change (∫ p, (∑ k ∈ Finset.range N, markScenery g k p) ^ 2 ∂_) ≤ _
  rw [integral_markScenery_sum_sq_fourier m hreal N, norm_torusLp_sq i u, ← integral_const_mul]
  change (∫ θ, W θ * ‖m θ‖ ^ 2 ∂μT) ≤ _
  have hm : Integrable (fun θ => ‖m θ‖ ^ 2) μT :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable m)).mp (Lp.memLp m)
  have hu : Integrable (fun θ => ‖u θ‖ ^ 2) μT :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hW : Measurable W :=
    measurable_const.add ((Finset.measurable_sum _ fun k _ =>
      Finset.measurable_sum _ fun l _ =>
        (continuous_const.sub ((continuous_denom _).div_const 3)).measurable.pow_const _).const_mul _)
  have hWi : Integrable (fun θ => W θ * ‖m θ‖ ^ 2) μT := by
    let B : ℝ := N + 2 * (N : ℝ) ^ 2
    refine (hm.const_mul B).mono' (hW.aestronglyMeasurable.mul hm.aestronglyMeasurable)
      (Eventually.of_forall fun θ => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      ‖W θ‖ ≤ (N : ℝ) + 2 * ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range k, (1 : ℝ) := by
        calc
          _ ≤ N + 2 * ‖∑ k ∈ Finset.range N, ∑ l ∈ Finset.range k, stepSymbol θ ^ (l+1)‖ := by
            have h := norm_add_le (N : ℝ)
              (2 * ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range k, stepSymbol θ ^ (l+1))
            simpa [W, norm_mul] using h
          _ ≤ _ := by
            gcongr
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_))
            rw [norm_pow, Real.norm_eq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (abs_step_le_one θ) _).trans_eq (one_pow _)
      _ ≤ B := by
        simp only [B, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [pow_two]
        have h := Finset.sum_le_sum (s := Finset.range N) (f := fun k : ℕ => (k : ℝ))
          (g := fun _ => (N : ℝ)) (fun k hk => by exact_mod_cast (Finset.mem_range.1 hk).le)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
        linarith only [h]
  apply integral_mono_ae hWi (hu.const_mul _)
  filter_upwards [hdom] with θ hθ
  let V := D * ‖u θ‖ ^ 2
  let w := |stepSymbol θ|
  have hV : 0 ≤ V := mul_nonneg hD (sq_nonneg _)
  have hw : 0 ≤ w := abs_nonneg _
  have hv : ‖m θ‖ ^ 2 ≤ symbol θ * V := by
    simpa [V, symbol, mul_assoc, mul_left_comm] using hθ
  have hl (k : ℕ) (_ : k ∈ Finset.range N) :
      (∑ l ∈ Finset.range k, stepSymbol θ ^ (l+1)) * ‖m θ‖ ^ 2 ≤ 6 * V := by
    have hp (l : ℕ) : stepSymbol θ ^ (l+1) ≤ w ^ (l+1) := le_trans (le_abs_self _)
      (by rw [abs_pow])
    have hn := Finset.sum_nonneg (s := Finset.range k) fun l _ => pow_nonneg hw (l+1)
    calc
      _ ≤ (∑ l ∈ Finset.range k, w ^ (l+1)) * ‖m θ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun l _ => hp l) (sq_nonneg _)
      _ ≤ (∑ l ∈ Finset.range k, w ^ (l+1)) * (symbol θ * V) :=
        mul_le_mul_of_nonneg_left hv hn
      _ = (symbol θ * (∑ l ∈ Finset.range k, w ^ (l+1))) * V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_geom_abs_step_bound θ k) hV
  have hn : ‖m θ‖ ^ 2 ≤ 4 * V := hv.trans
    (mul_le_mul_of_nonneg_right (transverse_denom_bounds θ).2 hV)
  have hsum := Finset.sum_le_sum hl
  simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  dsimp only [W, V] at *
  nlinarith only [hsum, mul_le_mul_of_nonneg_left hn (show 0 ≤ (N : ℝ) by positivity)]

end OrientedLines
