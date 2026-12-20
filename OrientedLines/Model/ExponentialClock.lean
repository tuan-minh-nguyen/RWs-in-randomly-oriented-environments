module

public import OrientedLines.Model.WalkLaw
public import OrientedLines.Model.PathMeasurability
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OrientedLines.Analysis.IIDHeadTail

/-!
# Renewal decomposition of the exponential clock

Prepending an independent exponential gap to the infinite gap sequence
leaves its law unchanged. We state the decomposition for the same clock
and the same exceptional-set convention as the walk.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal

namespace OrientedLines

private local instance : IsProbabilityMeasure (expMeasure (3 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

/-- Prepend a gap to a sequence of gaps. -/
def prependGap (p : ℝ × ClockSpace) : ClockSpace
  | 0 => p.1
  | n + 1 => p.2 n

@[simp] theorem prependGap_zero (p : ℝ × ClockSpace) : prependGap p 0 = p.1 := rfl

@[simp] theorem prependGap_succ (p : ℝ × ClockSpace) (n : ℕ) :
    prependGap p (n + 1) = p.2 n := rfl

theorem measurable_prependGap : Measurable prependGap := by
  refine measurable_pi_lambda _ fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

/-- The first gap is independent of the tail, which has the original gap law. -/
theorem map_prod_prependGap :
    Measure.map prependGap ((expMeasure 3).prod gapLaw) = gapLaw :=
  map_prod_prependIID (expMeasure 3)

/-- The shifted partial sums decompose additively after the first gap. -/
theorem arrivalTime_prependGap_succ (p : ℝ × ClockSpace) (n : ℕ) :
    arrivalTime (prependGap p) (n + 1) = p.1 + arrivalTime p.2 n := by
  simp only [arrivalTime]
  rw [Finset.sum_range_succ']
  simp [add_comm]

/-- The jump count, jointly measurable in the gaps and the observation time. -/
theorem measurable_count_joint :
    Measurable (fun p : ClockSpace × ℝ => (realizedJumpClock p.1).count p.2) := by
  apply measurable_to_countable'
  intro n
  let S (k : ℕ) : Set (ClockSpace × ℝ) :=
    {p | p.2 < (realizedJumpClock p.1).jumpTime k}
  have hS (k : ℕ) : MeasurableSet (S k) :=
    measurableSet_lt measurable_snd ((measurable_jumpTime k).comp measurable_fst)
  have hs : (fun p : ClockSpace × ℝ => (realizedJumpClock p.1).count p.2) ⁻¹' {n} =
      S n \ ⋃ m < n, S m := by
    ext p
    simp only [Set.mem_preimage, mem_singleton_iff, mem_sdiff, mem_iUnion, S,
      mem_ofPred_eq, not_exists, ← count_le_iff]
    constructor
    · rintro rfl
      exact ⟨le_rfl, fun m hm hn => (not_le_of_gt hm) hn⟩
    · rintro ⟨h, h'⟩
      apply le_antisymm h
      apply le_of_not_gt
      intro hl
      exact h' _ hl le_rfl
  rw [hs]
  exact (hS n).diff (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hS m)

/-- After the first gap, the number of additional jumps is the tail count at
the shifted time. -/
theorem count_prependGap (p : ℝ × ClockSpace)
    (hp : GoodGaps (prependGap p)) (hg : GoodGaps p.2) {t : ℝ} (ht : p.1 ≤ t) :
    (realizedJumpClock (prependGap p)).count t =
      (realizedJumpClock p.2).count (t - p.1) + 1 := by
  rw [realizedJumpClock_of_good _ hp, realizedJumpClock_of_good _ hg]
  let a := (goodJumpClock (prependGap p) hp).count t
  let b := (goodJumpClock p.2 hg).count (t - p.1)
  have he (n : ℕ) : a ≤ n + 1 ↔ b ≤ n := by
    dsimp only [a, b]
    rw [count_le_iff, count_le_iff, goodJumpClock_jumpTime, goodJumpClock_jumpTime,
      arrivalTime_prependGap_succ]
    constructor <;> intro h <;> linarith
  have ha : 0 < a := by
    dsimp only [a]
    apply Nat.pos_of_ne_zero
    intro h
    have hn := (count_le_iff (goodJumpClock (prependGap p) hp) t 0).mp h.le
    rw [goodJumpClock_jumpTime, arrivalTime_zero, prependGap_zero] at hn
    exact (not_lt_of_ge ht hn).elim
  have hu := (he b).mpr le_rfl
  have hl := (he (a - 1)).mp (by omega)
  change a = b + 1
  omega

/-- Before the prepended gap ends, the renewed clock has made no jumps. -/
theorem count_prependGap_before (p : ℝ × ClockSpace)
    (hp : GoodGaps (prependGap p)) {t : ℝ} (ht : t < p.1) :
    (realizedJumpClock (prependGap p)).count t = 0 := by
  rw [realizedJumpClock_of_good _ hp]
  apply ((goodJumpClock (prependGap p) hp).count_eq_zero_iff t).mpr
  simpa only [goodJumpClock_jumpTime, arrivalTime_zero, prependGap_zero] using ht

/-- Exact renewal identity for the mass at a positive jump count. -/
theorem count_succ_renewal (t : ℝ) (n : ℕ) :
    gapLaw {g | (realizedJumpClock g).count t = n + 1} =
      ∫⁻ s in Iic t, gapLaw {g | (realizedJumpClock g).count (t - s) = n} ∂expMeasure 3 := by
  let U : Set ClockSpace := {g | (realizedJumpClock g).count t = n + 1}
  let V : Set (ℝ × ClockSpace) :=
    {p | p.1 ≤ t ∧ (realizedJumpClock p.2).count (t - p.1) = n}
  have hU : MeasurableSet U := measurable_count t (measurableSet_singleton (n + 1))
  have hV : MeasurableSet V :=
    (measurableSet_le measurable_fst measurable_const).inter
      ((measurable_count_joint.comp
        (measurable_snd.prodMk (measurable_const.sub measurable_fst)))
        (measurableSet_singleton n))
  conv_lhs => rw [← map_prod_prependGap, Measure.map_apply measurable_prependGap hU]
  have hp : ∀ᵐ p ∂(expMeasure 3).prod gapLaw, GoodGaps (prependGap p) := by
    rw [← ae_map_iff measurable_prependGap.aemeasurable measurableSet_goodGaps, map_prod_prependGap]
    exact ae_goodGaps
  have hg : ∀ᵐ p : ℝ × ClockSpace ∂(expMeasure 3).prod gapLaw, GoodGaps p.2 := by
    rw [← ae_map_iff measurable_snd.aemeasurable measurableSet_goodGaps,
      Measure.map_snd_prod, measure_univ, one_smul]
    exact ae_goodGaps
  have heq : prependGap ⁻¹' U =ᵐ[(expMeasure 3).prod gapLaw] V := by
    filter_upwards [hp, hg] with p hp' hg'
    change ((realizedJumpClock (prependGap p)).count t = n + 1) =
      (p.1 ≤ t ∧ (realizedJumpClock p.2).count (t - p.1) = n)
    apply propext
    by_cases hs : p.1 ≤ t
    · rw [count_prependGap p hp' hg' hs, Nat.add_right_cancel_iff, and_iff_right hs]
    · rw [count_prependGap_before p hp' (lt_of_not_ge hs)]
      simp [hs]
  rw [measure_congr heq, Measure.prod_apply hV, ← lintegral_indicator measurableSet_Iic]
  apply lintegral_congr
  intro s
  by_cases hs : s ≤ t
  · rw [indicator_of_mem (show s ∈ Iic t from hs)]
    congr 1
    ext g
    simp [V, hs]
  · rw [indicator_of_notMem (show s ∉ Iic t from hs)]
    have hv : (fun g : ClockSpace => (s, g)) ⁻¹' V = ∅ := by
      ext g
      simp [V, hs]
    rw [hv, measure_empty]

/-- The exponential clock started at zero has the rate-three Poisson mass
function at each nonnegative observation time. -/
theorem count_mass_eq_poisson (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    gapLaw {g | (realizedJumpClock g).count t = n} =
      ENNReal.ofReal (Real.exp (-(3 * t)) * (3 * t) ^ n / (n.factorial : ℝ)) := by
  induction n generalizing t with
  | zero =>
      have heq : {g : ClockSpace | (realizedJumpClock g).count t = 0} =ᵐ[gapLaw]
          {g | g 0 ≤ t}ᶜ := by
        filter_upwards [ae_goodGaps] with g hg
        change ((realizedJumpClock g).count t = 0) = ¬g 0 ≤ t
        apply propext
        rw [realizedJumpClock_of_good _ hg, (goodJumpClock g hg).count_eq_zero_iff,
          goodJumpClock_jumpTime, arrivalTime_zero, not_le]
      have hm : MeasurableSet {g : ClockSpace | g 0 ≤ t} :=
        (measurable_pi_apply 0) measurableSet_Iic
      have he : Real.exp (-(3 * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [measure_congr heq]
      have hcompl : gapLaw ({g : ClockSpace | g 0 ≤ t}ᶜ : Set ClockSpace) =
          gapLaw Set.univ - gapLaw {g | g 0 ≤ t} :=
        measure_compl (μ := gapLaw) hm (measure_ne_top _ _)
      change gapLaw ({g : ClockSpace | g 0 ≤ t}ᶜ : Set ClockSpace) = _
      rw [hcompl, measure_univ, gap_cdf 0 t ht,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr he)]
      congr 1
      simp
  | succ n ih =>
      rw [count_succ_renewal]
      have hpdf : Measurable (exponentialPDF 3) :=
        ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 3)
      change (∫⁻ s in Iic t, gapLaw {g | (realizedJumpClock g).count (t - s) = n}
          ∂volume.withDensity (exponentialPDF 3)) = _
      rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hpdf _
        measurableSet_Iic (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      let c := 3 ^ (n + 1) * Real.exp (-(3 * t)) / (n.factorial : ℝ)
      have hc : 0 ≤ c := by dsimp only [c]; positivity
      have hred :
          (∫⁻ s in Iic t, (exponentialPDF 3 *
            fun s => gapLaw {g | (realizedJumpClock g).count (t - s) = n}) s) =
            ∫⁻ s in Icc 0 t, ENNReal.ofReal (c * (t - s) ^ n) := by
        rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Icc]
        apply lintegral_congr
        intro s
        by_cases hs : s ≤ t
        · rw [indicator_of_mem (show s ∈ Iic t from hs)]
          by_cases hs0 : 0 ≤ s
          · rw [indicator_of_mem (show s ∈ Icc 0 t from ⟨hs0, hs⟩), Pi.mul_apply,
              exponentialPDF_of_nonneg hs0, ih (sub_nonneg.mpr hs),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            dsimp only [c]
            rw [show 3 * Real.exp (-(3 * s)) *
                  (Real.exp (-(3 * (t - s))) * (3 * (t - s)) ^ n / (n.factorial : ℝ)) =
                3 * (Real.exp (-(3 * s)) * Real.exp (-(3 * (t - s)))) *
                  (3 * (t - s)) ^ n / (n.factorial : ℝ) by ring,
              ← Real.exp_add, show -(3 * s) + -(3 * (t - s)) = -(3 * t) by ring,
              mul_pow, pow_succ]
            ring
          · rw [indicator_of_notMem (show s ∉ Icc 0 t from fun h => hs0 h.1),
              Pi.mul_apply, exponentialPDF_of_neg (lt_of_not_ge hs0), zero_mul]
        · rw [indicator_of_notMem (show s ∉ Iic t from hs),
            indicator_of_notMem (show s ∉ Icc 0 t from fun h => hs h.2)]
      rw [hred, ← ofReal_integral_eq_lintegral_ofReal]
      · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ n) t]
        simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero _),
          sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        congr 1
        dsimp only [c]
        rw [mul_pow]
        have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        have hp : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn, hp]
      · exact Continuous.integrableOn_Icc (by fun_prop)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact mul_nonneg hc (pow_nonneg (sub_nonneg.mpr hs.2) _)

/-- The jump count at a fixed nonnegative time has the Poisson law of
parameter `3t`. -/
theorem map_count_eq_poisson {t : ℝ} (ht : 0 ≤ t) :
    Measure.map (fun g : ClockSpace => (realizedJumpClock g).count t) gapLaw =
      poissonMeasure (⟨3 * t, by positivity⟩ : ℝ≥0) := by
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply (measurable_count t) (measurableSet_singleton n)]
  let r : ℝ≥0 := ⟨3 * t, by positivity⟩
  change gapLaw {g | (realizedJumpClock g).count t = n} = poissonMeasure r {n}
  exact (count_mass_eq_poisson n ht).trans (poissonMeasure_singleton r n).symm

end OrientedLines
