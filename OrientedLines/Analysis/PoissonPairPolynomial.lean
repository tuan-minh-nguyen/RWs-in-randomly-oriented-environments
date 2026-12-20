module

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Algebra.Ring.GeomSum

/-!
# Poisson averages of pair polynomials

The pair polynomial counts ordered pairs of distinct times, with a power of
the one-step multiplier for the jumps strictly between the two times.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace OrientedLines.Analysis

/-- The sum over increasing pairs, written using their time difference. -/
def pairPolynomial (n : ℕ) (w : ℝ) : ℝ :=
  ∑ l ∈ Finset.range n, ∑ j ∈ Finset.range l, w ^ j

/-- The finite polynomial identity, including (w=1) without division. -/
theorem pairPolynomial_mul_sq (n : ℕ) (w : ℝ) :
    (1 - w) ^ 2 * pairPolynomial n w = w ^ n - 1 + n * (1 - w) := by
  induction n with
  | zero => simp [pairPolynomial]
  | succ n ih =>
      rw [pairPolynomial, Finset.sum_range_succ]
      change (1 - w) ^ 2 * (pairPolynomial n w + ∑ j ∈ Finset.range n, w ^ j) = _
      rw [mul_add, ih, show (1 - w) ^ 2 * (∑ j ∈ Finset.range n, w ^ j) =
        (1 - w) * ((∑ j ∈ Finset.range n, w ^ j) * (1 - w)) by ring,
        geom_sum_mul_neg, Nat.cast_succ, pow_succ]
      ring

/-- Rewrite the symmetric sum over distinct indices as twice the increasing
pair polynomial. -/
theorem sum_symmetric_pairPolynomial (n : ℕ) (w : ℝ) :
    (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
      if k = l then (0 : ℝ) else w ^ (max k l - (min k l + 1))) =
      2 * pairPolynomial n w := by
  classical
  induction n with
  | zero => simp [pairPolynomial]
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have hleft : (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (n + 1),
          if k = l then (0 : ℝ) else w ^ (max k l - (min k l + 1))) =
          (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
            if k = l then (0 : ℝ) else w ^ (max k l - (min k l + 1))) +
          ∑ k ∈ Finset.range n, w ^ (n - 1 - k) := by
        simp_rw [Finset.sum_range_succ, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        have hkn := Finset.mem_range.mp hk
        rw [if_neg hkn.ne, max_eq_right hkn.le, min_eq_left hkn.le,
          show n - (k + 1) = n - 1 - k by omega]
      have hright : (∑ l ∈ Finset.range (n + 1),
          if n = l then (0 : ℝ) else w ^ (max n l - (min n l + 1))) =
          ∑ l ∈ Finset.range n, w ^ (n - 1 - l) := by
        rw [Finset.sum_range_succ, if_pos rfl, add_zero]
        apply Finset.sum_congr rfl
        intro l hl
        have hln := Finset.mem_range.mp hl
        rw [if_neg hln.ne', max_eq_left hln.le, min_eq_right hln.le,
          show n - (l + 1) = n - 1 - l by omega]
      have hsucc : pairPolynomial (n + 1) w =
          pairPolynomial n w + ∑ j ∈ Finset.range n, w ^ j := by
        simp only [pairPolynomial, Finset.sum_range_succ]
      rw [hleft, hright, ih, Finset.sum_range_reflect (fun j => w ^ j), hsucc]
      ring

/-- The Poisson generating function, for real values of the argument. -/
theorem poisson_integral_pow (r : ℝ≥0) (w : ℝ) :
    (∫ n : ℕ, w ^ n ∂poissonMeasure r) = Real.exp ((r : ℝ) * (w - 1)) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  calc
    _ = ∑' n : ℕ, Real.exp (-(r : ℝ)) * (((r : ℝ) * w) ^ n / (n.factorial : ℝ)) := by
      apply tsum_congr
      intro n
      rw [mul_pow]
      ring
    _ = Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * w) := by
      rw [tsum_mul_left]
      congr 1
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * w)).tsum_eq
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem poisson_hasSum_count (r : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n /
      (n.factorial : ℝ) * (n : ℝ)) (r : ℝ) := by
  have h : (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n /
      (n.factorial : ℝ) * (n : ℝ)) = fun n => Nat.casesOn n 0
        (fun k => (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ))) := by
    funext n
    cases n with
    | zero => simp
    | succ n =>
        simp only [Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hf, hn]
  rw [h]
  have hs := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  have hs' : HasSum (fun n => Nat.casesOn n 0
      (fun k => (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)))) (r : ℝ) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using hs
  exact hs'
/-- The mean of a Poisson count, in the convention used for the clock. -/
theorem poisson_integral_count (r : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r) = (r : ℝ) := by
  rw [integral_poissonMeasure]
  exact (poisson_hasSum_count r).tsum_eq

private theorem poisson_hasSum_factorial_second (r : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n /
      (n.factorial : ℝ) * ((n : ℝ) * ((n : ℝ) - 1))) ((r : ℝ) ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  have hpre : (∑ i ∈ Finset.range 2, Real.exp (-(r : ℝ)) * (r : ℝ) ^ i /
      (i.factorial : ℝ) * ((i : ℝ) * ((i : ℝ) - 1))) = 0 := by
    simp [Finset.sum_range_succ]
  rw [hpre, sub_zero]
  have h (n : ℕ) :
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ) *
          (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) =
        (r : ℝ) ^ 2 * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) := by
    rw [show (n + 2).factorial = (n+2) * (n+1) * n.factorial by
      rw [show n + 2 = (n + 1).succ by rfl, Nat.factorial_succ, Nat.factorial_succ n]
      exact (Nat.mul_assoc _ _ _).symm]
    push_cast
    rw [pow_add]
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [hf, (show (n : ℝ) + 1 ≠ 0 by positivity),
      (show (n : ℝ) + 2 ≠ 0 by positivity)]
    ring
  simp_rw [h]
  simpa only [mul_one] using (hasSum_one_poissonMeasure r).mul_left ((r : ℝ) ^ 2)

/-- The centered second moment of the Poisson count of mean (r). -/
theorem poisson_integral_centered_count_sq (r : ℝ≥0) :
    (∫ n : ℕ, ((n : ℝ) - r) ^ 2 ∂poissonMeasure r) = (r : ℝ) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  let W (n : ℕ) := Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)
  have h0 : HasSum W 1 := hasSum_one_poissonMeasure r
  have h1 : HasSum (fun n => W n * (n : ℝ)) (r : ℝ) := poisson_hasSum_count r
  have h2 : HasSum (fun n => W n * ((n : ℝ) * ((n : ℝ) - 1))) ((r : ℝ) ^ 2) :=
    poisson_hasSum_factorial_second r
  have hh := (h2.add (h1.mul_left (1 - 2 * (r : ℝ)))).add (h0.mul_left ((r : ℝ) ^ 2))
  have he (n : ℕ) :
      W n * ((n : ℝ) * ((n : ℝ) - 1)) + (1 - 2 * (r : ℝ)) * (W n * (n : ℝ)) +
          (r : ℝ) ^ 2 * W n = W n * ((n : ℝ) - r) ^ 2 := by ring
  have hhs : HasSum (fun n => W n * ((n : ℝ) - r) ^ 2) (r : ℝ) := by
    convert hh using 1
    · exact funext fun n => (he n).symm
    · ring
  exact hhs.tsum_eq

theorem abs_pairPolynomial_le (n : ℕ) {w : ℝ} (hw : |w| ≤ 1) :
    |pairPolynomial n w| ≤ (n : ℝ) ^ 2 := by
  unfold pairPolynomial
  calc
    _ ≤ ∑ l ∈ Finset.range n, |∑ j ∈ Finset.range l, w ^ j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.range n, (l : ℝ) := by
      refine Finset.sum_le_sum fun l _ => ?_
      calc
        _ ≤ ∑ j ∈ Finset.range l, |w ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range l, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => by
            rw [abs_pow]
            exact pow_le_one₀ (abs_nonneg _) hw
        _ = _ := by simp
    _ ≤ ∑ _l ∈ Finset.range n, (n : ℝ) := Finset.sum_le_sum fun l hl => by
      exact_mod_cast Nat.le_of_lt (Finset.mem_range.mp hl)
    _ = _ := by simp [pow_two, nsmul_eq_mul]

/-- Poisson averaging of the increasing pair polynomial, expressed without
division at the potentially degenerate multiplier `w=1`. -/
theorem poisson_integral_pairPolynomial_mul_sq (r : ℝ≥0) {w : ℝ} (hw : |w| ≤ 1)
    (hN : Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure r)) :
    (1 - w) ^ 2 * (∫ n : ℕ, pairPolynomial n w ∂poissonMeasure r) =
      Real.exp ((r : ℝ) * (w - 1)) - 1 + (r : ℝ) * (1 - w) := by
  have hp : Integrable (fun n : ℕ => w ^ n) (poissonMeasure r) := by
    refine (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun n => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hw
  have hc : Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
    refine hN.mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun n => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    cases n with
    | zero => norm_num
    | succ n =>
        have h : 1 ≤ (n.succ : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith only [h, sq_nonneg ((n.succ : ℝ) - 1)]
  rw [← integral_const_mul]
  simp_rw [pairPolynomial_mul_sq]
  have hps : Integrable (fun n => w ^ n - 1) (poissonMeasure r) :=
    hp.sub (integrable_const _)
  rw [integral_add hps (hc.mul_const _), integral_sub hp
    (integrable_const _), integral_mul_const, poisson_integral_pow, poisson_integral_count]
  simp

end OrientedLines.Analysis
