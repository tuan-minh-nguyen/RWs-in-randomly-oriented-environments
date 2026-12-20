module

public import OrientedLines.Model.SubGaussian
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.Holder

/-!
# Squares of Rademacher scenery sums

The fourth moment counts the three pairings, subtracting the two extra
counts when all four indices coincide. In the covariance of two squares,
the pairing within each square cancels.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology
namespace OrientedLines

variable {dfix : ℕ}

private theorem integral_lineVar_four_distinct
    (a b c d : LineIndex dfix) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (∫ ω, lineVar a ω * lineVar b ω * lineVar c ω * lineVar d ω ∂environmentLaw dfix) = 0 := by
  let f : Fin 4 → LineIndex dfix := ![a,b,c,d]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]
  have h := ((iIndepFun_lineVar dfix).precomp (g := f) hf).integral_fun_prod_eq_prod_integral
    (fun j => (measurable_lineVar (f j)).aestronglyMeasurable)
  simpa [Fin.prod_univ_succ, f, mul_assoc, integral_lineVar] using h

/-- Exact fourth mixed moment of independent symmetric line signs. -/
theorem integral_lineVar_four (a b c d : LineIndex dfix) :
    (∫ ω, lineVar a ω * lineVar b ω * lineVar c ω * lineVar d ω ∂environmentLaw dfix) =
      (if a = b ∧ c = d then (1 : ℝ) else 0) +
        (if a = c ∧ b = d then 1 else 0) + (if a = d ∧ b = c then 1 else 0) -
        (if a = b ∧ a = c ∧ a = d then 2 else 0) := by
  classical
  by_cases hab : a = b
  · subst b
    simp only [lineVar_sq, one_mul, integral_lineVar_mul, true_and]
    by_cases hac : a = c <;> by_cases had : a = d <;> (simp_all; try norm_num)
  · by_cases hac : a = c
    · subst c
      have h (ω : Environment dfix) :
          lineVar a ω * lineVar b ω * lineVar a ω * lineVar d ω =
            lineVar b ω * lineVar d ω := by
        linear_combination lineVar b ω * lineVar d ω * lineVar_sq a ω
      simp_rw [h]
      rw [integral_lineVar_mul]
      simp [hab, Ne.symm hab]
    · by_cases had : a = d
      · subst d
        have h (ω : Environment dfix) :
            lineVar a ω * lineVar b ω * lineVar c ω * lineVar a ω =
              lineVar b ω * lineVar c ω := by
          linear_combination lineVar b ω * lineVar c ω * lineVar_sq a ω
        simp_rw [h]
        rw [integral_lineVar_mul]
        simp [hab, hac]
      · by_cases hbc : b = c
        · subst c
          have h (ω : Environment dfix) :
              lineVar a ω * lineVar b ω * lineVar b ω * lineVar d ω =
                lineVar a ω * lineVar d ω := by
            linear_combination lineVar a ω * lineVar d ω * lineVar_sq b ω
          simp_rw [h]
          rw [integral_lineVar_mul]
          simp [hab, had]
        · by_cases hbd : b = d
          · subst d
            have h (ω : Environment dfix) :
                lineVar a ω * lineVar b ω * lineVar c ω * lineVar b ω =
                  lineVar a ω * lineVar c ω := by
              linear_combination lineVar a ω * lineVar c ω * lineVar_sq b ω
            simp_rw [h]
            rw [integral_lineVar_mul]
            simp [hab, hac]
          · by_cases hcd : c = d
            · subst d
              have h (ω : Environment dfix) :
                  lineVar a ω * lineVar b ω * lineVar c ω * lineVar c ω =
                    lineVar a ω * lineVar b ω := by
                linear_combination lineVar a ω * lineVar b ω * lineVar_sq c ω
              simp_rw [h]
              rw [integral_lineVar_mul]
              simp [hab, hac]
            · rw [integral_lineVar_four_distinct a b c d hab hac had hbc hbd hcd]
              simp [hab, hac, had]

private noncomputable def finiteLineSum (S : Finset (LineIndex dfix))
    (a : LineIndex dfix → ℝ) (ω : Environment dfix) : ℝ :=
  ∑ k ∈ S, a k * lineVar k ω

private theorem measurable_finiteLineSum (S : Finset (LineIndex dfix)) (a : LineIndex dfix → ℝ) :
    Measurable (finiteLineSum S a) :=
  Finset.measurable_sum _ fun k _ => (measurable_lineVar k).const_mul (a k)

private theorem norm_finiteLineSum_le (S : Finset (LineIndex dfix))
    (a : LineIndex dfix → ℝ) (ω : Environment dfix) :
    ‖finiteLineSum S a ω‖ ≤ ∑ k ∈ S, ‖a k‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_lineVar_le k ω)

private theorem integrable_lineVar_pair (k l : LineIndex dfix) :
    Integrable (fun ω => lineVar k ω * lineVar l ω) (environmentLaw dfix) :=
  (memLp_lineVar k 2).integrable_mul (memLp_lineVar l 2)

private theorem integrable_lineVar_quad (k l r s : LineIndex dfix) :
    Integrable (fun ω => lineVar k ω * lineVar l ω * lineVar r ω * lineVar s ω)
      (environmentLaw dfix) := by
  have hm : Measurable (fun ω => lineVar k ω * lineVar l ω * lineVar r ω * lineVar s ω) :=
    (((measurable_lineVar k).mul (measurable_lineVar l)).mul (measurable_lineVar r)).mul
      (measurable_lineVar s)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
  simp only [norm_mul]
  exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (abs_lineVar_le k ω) (norm_nonneg _)
    (abs_lineVar_le l ω)) (norm_nonneg _) (abs_lineVar_le r ω)) (norm_nonneg _) (abs_lineVar_le s ω)

private theorem integral_finiteLineSum_sq (S : Finset (LineIndex dfix))
    (a : LineIndex dfix → ℝ) :
    (∫ ω, finiteLineSum S a ω ^ 2 ∂environmentLaw dfix) = ∑ k ∈ S, a k ^ 2 := by
  classical
  let F (k l : LineIndex dfix) (ω : Environment dfix) :=
    (a k * a l) * (lineVar k ω * lineVar l ω)
  have hI (k l : LineIndex dfix) : Integrable (F k l) (environmentLaw dfix) :=
    (integrable_lineVar_pair k l).const_mul _
  have h (ω : Environment dfix) :
      finiteLineSum S a ω ^ 2 = ∑ k ∈ S, ∑ l ∈ S, F k l ω := by
    rw [finiteLineSum, pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by dsimp [F]; ring
  simp_rw [h]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hI k l]
  simp_rw [integral_finsetSum _ fun l _ => hI _ l, F, integral_const_mul, integral_lineVar_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_eq_single_of_mem k hk]
  · simp [pow_two]
  · intro l _ hl
    simp [Ne.symm hl]

private theorem integral_finiteLineSum_sq_mul_sq (S : Finset (LineIndex dfix))
    (a b : LineIndex dfix → ℝ) :
    (∫ ω, finiteLineSum S a ω ^ 2 * finiteLineSum S b ω ^ 2 ∂environmentLaw dfix) =
      (∑ k ∈ S, a k ^ 2) * (∑ k ∈ S, b k ^ 2) +
        2 * (∑ k ∈ S, a k * b k) ^ 2 - 2 * ∑ k ∈ S, (a k * b k) ^ 2 := by
  classical
  let F (k l r s : LineIndex dfix) (ω : Environment dfix) :=
    (a k * a l * b r * b s) * (lineVar k ω * lineVar l ω * lineVar r ω * lineVar s ω)
  have hI (k l r s : LineIndex dfix) : Integrable (F k l r s) (environmentLaw dfix) :=
    (integrable_lineVar_quad k l r s).const_mul _
  have h (ω : Environment dfix) :
      finiteLineSum S a ω ^ 2 * finiteLineSum S b ω ^ 2 =
        ∑ k ∈ S, ∑ l ∈ S, ∑ r ∈ S, ∑ s ∈ S, F k l r s ω := by
    rw [finiteLineSum, finiteLineSum, pow_two, pow_two, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by dsimp [F]; ring
  simp_rw [h]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hI k l r s]
  simp_rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun r _ =>
    integrable_finsetSum _ fun s _ => hI _ l r s]
  simp_rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hI _ _ r s,
    integral_finsetSum _ fun s _ => hI _ _ _ s, F, integral_const_mul, integral_lineVar_four]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have pair₁ (k : LineIndex dfix) (hk : k ∈ S) :
      (∑ l ∈ S, ∑ r ∈ S, ∑ s ∈ S, (a k * a l * b r * b s) *
        (if k = l ∧ r = s then (1 : ℝ) else 0)) = a k ^ 2 * ∑ r ∈ S, b r ^ 2 := by
    rw [Finset.sum_eq_single_of_mem k hk]
    · simp only [true_and]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.sum_eq_single_of_mem r hr]
      · simp [pow_two, mul_assoc]
      · intro s _ hs; simp [Ne.symm hs]
    · intro l _ hl; simp [Ne.symm hl]
  have pair₂ (k : LineIndex dfix) (hk : k ∈ S) :
      (∑ l ∈ S, ∑ r ∈ S, ∑ s ∈ S, (a k * a l * b r * b s) *
        (if k = r ∧ l = s then (1 : ℝ) else 0)) =
        (a k * b k) * ∑ l ∈ S, a l * b l := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.sum_eq_single_of_mem k hk]
    · simp only [true_and]
      rw [Finset.sum_eq_single_of_mem l hl]
      · simp only [mul_one, if_true]; ring
      · intro s _ hs; simp [Ne.symm hs]
    · intro r _ hr; simp [Ne.symm hr]
  have pair₃ (k : LineIndex dfix) (hk : k ∈ S) :
      (∑ l ∈ S, ∑ r ∈ S, ∑ s ∈ S, (a k * a l * b r * b s) *
        (if k = s ∧ l = r then (1 : ℝ) else 0)) =
        (a k * b k) * ∑ l ∈ S, a l * b l := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.sum_eq_single_of_mem l hl]
    · simp only [and_true]
      rw [Finset.sum_eq_single_of_mem k hk]
      · simp only [if_true, mul_one]; ring
      · intro s _ hs; simp [Ne.symm hs]
    · intro r _ hr; simp [Ne.symm hr]
  have diag (k : LineIndex dfix) (hk : k ∈ S) :
      (∑ l ∈ S, ∑ r ∈ S, ∑ s ∈ S, (a k * a l * b r * b s) *
        (if k = l ∧ k = r ∧ k = s then (2 : ℝ) else 0)) = 2 * (a k * b k) ^ 2 := by
    rw [Finset.sum_eq_single_of_mem k hk]
    · simp only [true_and]
      rw [Finset.sum_eq_single_of_mem k hk]
      · simp only [true_and]
        rw [Finset.sum_eq_single_of_mem k hk]
        · simp only [if_true]; ring
        · intro s _ hs; simp [Ne.symm hs]
      · intro r _ hr; simp [Ne.symm hr]
    · intro l _ hl; simp [Ne.symm hl]
  rw [Finset.sum_congr rfl pair₁, Finset.sum_congr rfl pair₂, Finset.sum_congr rfl pair₃,
    Finset.sum_congr rfl diag, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Exact covariance of the squares of two finite scenery sums. Its upper
bound by twice the squared coefficient inner product does not involve the
support size. -/
theorem covariance_finiteLineSum_sq (S : Finset (LineIndex dfix)) (a b : LineIndex dfix → ℝ) :
    cov[fun ω => (∑ k ∈ S, a k * lineVar k ω) ^ 2,
      fun ω => (∑ k ∈ S, b k * lineVar k ω) ^ 2; environmentLaw dfix] =
      2 * (∑ k ∈ S, a k * b k) ^ 2 - 2 * ∑ k ∈ S, (a k * b k) ^ 2 := by
  have h (c : LineIndex dfix → ℝ) :
      MemLp (fun ω => finiteLineSum S c ω ^ 2) 2 (environmentLaw dfix) := by
    refine MemLp.of_bound ((measurable_finiteLineSum S c).pow_const 2).aestronglyMeasurable
      ((∑ k ∈ S, ‖c k‖) ^ 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_finiteLineSum_le S c ω) _
  change cov[fun ω => finiteLineSum S a ω ^ 2, fun ω => finiteLineSum S b ω ^ 2;
    environmentLaw dfix] = _
  rw [covariance_eq_sub (h a) (h b)]
  simp only [Pi.mul_apply]
  rw [integral_finiteLineSum_sq_mul_sq, integral_finiteLineSum_sq,
    integral_finiteLineSum_sq]
  ring

private abbrev LineCoeffs (dfix : ℕ) := lp (fun _ : LineIndex dfix => ℝ) 2

private theorem memLp_four_lineField (a : LineCoeffs dfix) :
    MemLp (lineField dfix a) 4 (environmentLaw dfix) :=
  (hasSubgaussianMGF_lineField a).memLp 4

private noncomputable def lineFieldFour (a : LineCoeffs dfix) : Lp ℝ 4 (environmentLaw dfix) :=
  (memLp_four_lineField a).toLp _

private theorem ae_lineFieldFour (a : LineCoeffs dfix) :
    lineFieldFour a =ᵐ[environmentLaw dfix] lineField dfix a :=
  (memLp_four_lineField a).coeFn_toLp

private noncomputable def lineFieldFourₗ : LineCoeffs dfix →ₗ[ℝ] Lp ℝ 4 (environmentLaw dfix) where
  toFun := lineFieldFour
  map_add' a b := by
    apply Lp.ext
    filter_upwards [ae_lineFieldFour (a + b), ae_lineFieldFour a, ae_lineFieldFour b,
      Lp.coeFn_add (lineFieldFour a) (lineFieldFour b),
      Lp.coeFn_add (lineField dfix a) (lineField dfix b)] with ω h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, map_add, h₅]
    exact congrArg₂ (· + ·) h₂.symm h₃.symm
  map_smul' r a := by
    apply Lp.ext
    filter_upwards [ae_lineFieldFour (r • a), ae_lineFieldFour a,
      Lp.coeFn_smul r (lineFieldFour a), Lp.coeFn_smul r (lineField dfix a)] with ω h₁ h₂ h₃ h₄
    change lineFieldFour (r • a) ω = (r • lineFieldFour a) ω
    rw [h₁, h₃]
    rw [show lineField dfix (r • a) = r • lineField dfix a from map_smul _ _ _]
    rw [h₄]
    change r • lineField dfix a ω = r • lineFieldFour a ω
    rw [h₂]

private theorem norm_lineFieldFour (a : LineCoeffs dfix) :
    ‖lineFieldFour a‖ = (∫ ω, |lineField dfix a ω| ^ 4 ∂environmentLaw dfix) ^ (1 / 4 : ℝ) := by
  rw [lineFieldFour, Lp.norm_toLp,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by finiteness), ← ENNReal.toReal_rpow]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω => pow_nonneg (abs_nonneg _) _)
    (by
      change AEStronglyMeasurable ((fun ω => |lineField dfix a ω|) ^ (4 : ℕ)) _
      simpa only [Real.norm_eq_abs] using (Lp.aestronglyMeasurable (lineField dfix a)).norm.pow (4 : ℕ))]
  congr 1
  apply lintegral_congr
  intro ω
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ENNReal.rpow_natCast,
    ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]

private local instance fact_one_le_four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private noncomputable def lineFieldFourL : LineCoeffs dfix →L[ℝ] Lp ℝ 4 (environmentLaw dfix) :=
  (lineFieldFourₗ (dfix := dfix)).mkContinuous ((2 * Real.exp (1 / 2) * 24) ^ (1 / 4 : ℝ)) (by
    intro a
    by_cases h : a = 0
    · simp only [h, map_zero, norm_zero, mul_zero, le_refl]
    change ‖lineFieldFour a‖ ≤ _
    rw [norm_lineFieldFour]
    have hh := integral_abs_lineField_pow_le h 4
    norm_num at hh
    apply (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hh (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num [Real.rpow_one])

private local instance holder_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩

private noncomputable def lineFieldSquare (a : LineCoeffs dfix) : Lp ℝ 2 (environmentLaw dfix) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (environmentLaw dfix) 4 4 2
    (lineFieldFourL a) (lineFieldFourL a)

private theorem continuous_lineFieldSquare :
    Continuous (lineFieldSquare (dfix := dfix)) :=
  (((ContinuousLinearMap.mul ℝ ℝ).holderL (environmentLaw dfix) 4 4 2).continuous.comp
    (lineFieldFourL (dfix := dfix)).continuous).clm_apply (lineFieldFourL (dfix := dfix)).continuous

private theorem ae_lineFieldSquare (a : LineCoeffs dfix) :
    lineFieldSquare a =ᵐ[environmentLaw dfix] fun ω => lineField dfix a ω ^ 2 := by
  have h := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (lineFieldFour a) (lineFieldFour a)
  filter_upwards [h, ae_lineFieldFour a] with ω hω h₁
  change (ContinuousLinearMap.mul ℝ ℝ).holder 2 (lineFieldFour a) (lineFieldFour a) ω = _
  simpa only [pow_two, ContinuousLinearMap.mul_apply', h₁] using hω

private theorem covariance_of_ae_eq {f g h k : Environment dfix → ℝ}
    (hf : f =ᵐ[environmentLaw dfix] g) (hh : h =ᵐ[environmentLaw dfix] k) :
    cov[f, h; environmentLaw dfix] = cov[g, k; environmentLaw dfix] := by
  unfold covariance
  rw [integral_congr_ae hf, integral_congr_ae hh]
  apply integral_congr_ae
  filter_upwards [hf, hh] with ω h₁ h₂
  rw [h₁, h₂]

private noncomputable def squareCov (a b : LineCoeffs dfix) : ℝ :=
  cov[(lineFieldSquare a : Environment dfix → ℝ), (lineFieldSquare b : Environment dfix → ℝ);
    environmentLaw dfix]

private theorem covariance_L2_formula (f g : Lp ℝ 2 (environmentLaw dfix)) :
    cov[(f : Environment dfix → ℝ), (g : Environment dfix → ℝ); environmentLaw dfix] =
      inner ℝ f g - inner ℝ f (Lp.const 2 (environmentLaw dfix) 1) *
        inner ℝ g (Lp.const 2 (environmentLaw dfix) 1) := by
  have hin (h : Lp ℝ 2 (environmentLaw dfix)) :
      inner ℝ h (Lp.const 2 (environmentLaw dfix) 1) =
        ∫ ω, h ω ∂environmentLaw dfix := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := environmentLaw dfix) (c := (1 : ℝ))]
      with ω hω
    change (Lp.const 2 (environmentLaw dfix) (1 : ℝ)) ω * h ω = h ω
    rw [hω, Function.const_apply, one_mul]
  rw [covariance_eq_sub (Lp.memLp f) (Lp.memLp g), hin, hin, L2.inner_def]
  simp [Pi.mul_apply, mul_comm]

private theorem continuous_squareCov :
    Continuous (fun p : LineCoeffs dfix × LineCoeffs dfix => squareCov p.1 p.2) := by
  simp only [squareCov, covariance_L2_formula]
  exact ((continuous_lineFieldSquare.comp continuous_fst).inner
    (continuous_lineFieldSquare.comp continuous_snd)).sub
    (((continuous_lineFieldSquare.comp continuous_fst).inner continuous_const).mul
      ((continuous_lineFieldSquare.comp continuous_snd).inner continuous_const))

private noncomputable def cutCoeffs (S : Finset (LineIndex dfix)) (a : LineCoeffs dfix) :
    LineCoeffs dfix := ∑ k ∈ S, lp.single 2 k (a k)

private theorem ae_lineField_cutCoeffs (S : Finset (LineIndex dfix)) (a : LineCoeffs dfix) :
    lineField dfix (cutCoeffs S a) =ᵐ[environmentLaw dfix] finiteLineSum S a := by
  classical
  rw [cutCoeffs, map_sum]
  have h (k : LineIndex dfix) : lineField dfix (lp.single 2 k (a k)) = a k • lineLp k := by
    let q : LineCoeffs dfix := lp.single 2 k 1
    have he : (lp.single 2 k (a k) : LineCoeffs dfix) = (a k) • q := by
      simpa only [q, smul_eq_mul, mul_one] using
        (lp.single_smul (E := fun _ : LineIndex dfix => ℝ) 2 k (a k) (1 : ℝ))
    calc
      _ = lineField dfix ((a k) • q) := congrArg (lineField dfix) he
      _ = _ := by rw [map_smul]; congr 1; exact lineField_single k
  simp_rw [h]
  exact coeFn_sum_smul_lineLp a S

private theorem squareCov_cutCoeffs (S : Finset (LineIndex dfix)) (a b : LineCoeffs dfix) :
    squareCov (cutCoeffs S a) (cutCoeffs S b) =
      2 * (∑ k ∈ S, a k * b k) ^ 2 - 2 * ∑ k ∈ S, (a k * b k) ^ 2 := by
  have h (c : LineCoeffs dfix) : lineFieldSquare (cutCoeffs S c) =ᵐ[environmentLaw dfix]
      fun ω => finiteLineSum S c ω ^ 2 :=
    (ae_lineFieldSquare (cutCoeffs S c)).trans
      ((ae_lineField_cutCoeffs S c).mono fun _ hω => congrArg (fun v : ℝ => v ^ 2) hω)
  exact (covariance_of_ae_eq (h a) (h b)).trans (covariance_finiteLineSum_sq S a b)

private theorem summable_coeff_prod_sq (a b : LineCoeffs dfix) :
    Summable (fun k => (a k * b k) ^ 2) := by
  have hsb : Summable (fun k => (b k) ^ 2) := by
    have h := lp.summable_inner (𝕜 := ℝ) b b
    simpa only [Real.inner_apply, pow_two] using h
  apply (hsb.mul_left (‖a‖ ^ 2)).of_nonneg_of_le (fun k => sq_nonneg _) fun k => ?_
  rw [mul_pow]
  have hab := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) a k
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hab 2

private theorem hasSum_coeff_prod (a b : LineCoeffs dfix) :
    HasSum (fun k => a k * b k) (inner ℝ a b) := by
  rw [lp.inner_eq_tsum]
  simpa only [Real.inner_apply, mul_comm] using (lp.summable_inner (𝕜 := ℝ) a b).hasSum

private theorem tendsto_cutCoeffs (a : LineCoeffs dfix) :
    Tendsto (fun S : Finset (LineIndex dfix) => cutCoeffs S a) atTop (𝓝 a) := by
  classical
  have h := lp.hasSum_single (p := (2 : ℝ≥0∞))
    (E := fun _ : LineIndex dfix => ℝ) (by norm_num) a
  exact h

private theorem tendsto_squareCov_cutCoeffs (a b : LineCoeffs dfix) :
    Tendsto (fun S : Finset (LineIndex dfix) => squareCov (cutCoeffs S a) (cutCoeffs S b))
      atTop (𝓝 (squareCov a b)) := by
  have t (c : LineCoeffs dfix) :
      Tendsto (fun S : Finset (LineIndex dfix) => lineFieldSquare (cutCoeffs S c))
        atTop (𝓝 (lineFieldSquare c)) := by
    have hC : Tendsto (lineFieldSquare (dfix := dfix)) (𝓝 c) (𝓝 (lineFieldSquare c)) :=
      continuous_lineFieldSquare.tendsto c
    exact hC.comp (tendsto_cutCoeffs c)
  have h1 : Tendsto (fun _ : Finset (LineIndex dfix) => Lp.const 2 (environmentLaw dfix) (1 : ℝ))
      atTop (𝓝 (Lp.const 2 (environmentLaw dfix) (1 : ℝ))) := tendsto_const_nhds
  simp only [squareCov, covariance_L2_formula]
  exact ((t a).inner (t b)).sub (((t a).inner h1).mul ((t b).inner h1))

/-- Exact covariance of the squares of two square-summable Rademacher fields:
the diagonal pairing correction survives the passage to infinite arrays. -/
theorem covariance_lineField_sq (a b : lp (fun _ : LineIndex dfix => ℝ) 2) :
    cov[fun ω => lineField dfix a ω ^ 2, fun ω => lineField dfix b ω ^ 2; environmentLaw dfix] =
      2 * (inner ℝ a b) ^ 2 - 2 * ∑' k, (a k * b k) ^ 2 := by
  have h₅ : Tendsto (fun S : Finset (LineIndex dfix) => squareCov (cutCoeffs S a) (cutCoeffs S b))
      atTop (𝓝 (2 * (inner ℝ a b) ^ 2 - 2 * ∑' k, (a k * b k) ^ 2)) := by
    simp_rw [squareCov_cutCoeffs]
    have h₄ : Tendsto (fun S : Finset (LineIndex dfix) => ∑ k ∈ S, a k * b k)
        atTop (𝓝 (inner ℝ a b)) := hasSum_coeff_prod a b
    exact (tendsto_const_nhds.mul (h₄.pow 2)).sub
      (tendsto_const_nhds.mul (summable_coeff_prod_sq a b).hasSum)
  exact (covariance_of_ae_eq (ae_lineFieldSquare a) (ae_lineFieldSquare b)).symm.trans
    (tendsto_nhds_unique (tendsto_squareCov_cutCoeffs a b) h₅)

end OrientedLines
