module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The summability checks of Lemma 6.1

Lemma `occupation` closes its Borel-Cantelli argument by checking three series explicitly:

> To check summability explicitly, we have
> `∑ₙ s̄^{-4}(1+log s̄)^4 ≤ C ∑ₙ n^{-2}(1+log n)^4 < ∞`, `∑ₙ e^{-c s̄^β} ≤ ∑ₙ e^{-c' n^{β/2}} < ∞`,
> and `∑ₙ s̄^{-12} ≤ C ∑ₙ n^{-6} < ∞`.

All three are proved here. The logarithmic weight is absorbed by a fractional power: from
`r log x ≤ x^r - 1` with `r = 1/8` the weight `(1+log n)^4` is at most `6561 √n`, so the terms
are at most `6561 n^{-3/2}` and the `p`-series test applies. The exponential series is handled
by the same test, after splitting the exponential into `k` equal factors and keeping the
quadratic term of each: `e^t ≥ (t²/2k²)^k`, so `e^{-cn^a}` is at most a constant times
`n^{-2ka}`, and `k` is chosen with `ka > 1`.

## Main results

* `OrientedLines.log_le_rpow_div`: `log x ≤ x^r / r` for every positive `r`.
* `OrientedLines.summable_log_pow_div_sq`: the first series converges.
* `OrientedLines.summable_one_div_nat_pow_six`: and so does the third.
* `OrientedLines.exp_neg_le_pow` and `OrientedLines.summable_exp_neg_rpow`: and so does the
  second.
-/

@[expose] public section

namespace OrientedLines

open Real


theorem log_le_rpow_div {x r : ℝ} (hx : 0 < x) (hr : 0 < r) : Real.log x ≤ x ^ r / r := by
  have h1 : Real.log (x ^ r) ≤ x ^ r - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx r)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hr]
  nlinarith [h1]

theorem summable_log_pow_div_sq :
    Summable (fun n : ℕ => (1 + Real.log n) ^ 4 / (n : ℝ) ^ 2) := by
  have hsum : Summable (fun n : ℕ => 6561 * (1 / (n : ℝ) ^ ((3:ℝ)/2))) :=
    (Real.summable_one_div_nat_rpow.2 (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum
  · positivity
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      have hnpos : (0:ℝ) < (n:ℝ) := by linarith
      have hlog : Real.log n ≤ 8 * (n:ℝ) ^ ((1:ℝ)/8) := by
        have := log_le_rpow_div hnpos (by norm_num : (0:ℝ) < 1/8)
        linarith
      have hlogpos : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hn1
      have hr8 : (1:ℝ) ≤ (n:ℝ) ^ ((1:ℝ)/8) := Real.one_le_rpow hn1 (by norm_num)
      have hbound : 1 + Real.log (n:ℝ) ≤ 9 * (n:ℝ) ^ ((1:ℝ)/8) := by linarith
      have hnn : (0:ℝ) ≤ 1 + Real.log (n:ℝ) := by linarith
      have hsimp : (9 * (n:ℝ) ^ ((1:ℝ)/8)) ^ 4 = 6561 * (n:ℝ) ^ ((1:ℝ)/2) := by
        rw [mul_pow, ← Real.rpow_natCast ((n:ℝ) ^ ((1:ℝ)/8)) 4, ← Real.rpow_mul hnpos.le]
        norm_num
      have hratio : (6561:ℝ) * (n:ℝ) ^ ((1:ℝ)/2) / (n:ℝ) ^ 2
          = 6561 * (1 / (n:ℝ) ^ ((3:ℝ)/2)) := by
        rw [← Real.rpow_natCast (n:ℝ) 2, mul_div_assoc, ← Real.rpow_sub hnpos,
          show (1:ℝ)/2 - (2:ℕ) = -((3:ℝ)/2) from by norm_num,
          Real.rpow_neg hnpos.le, one_div]
      calc (1 + Real.log (n:ℝ)) ^ 4 / (n:ℝ) ^ 2
          ≤ (9 * (n:ℝ) ^ ((1:ℝ)/8)) ^ 4 / (n:ℝ) ^ 2 := by
            gcongr
        _ = 6561 * (n:ℝ) ^ ((1:ℝ)/2) / (n:ℝ) ^ 2 := by rw [hsimp]
        _ = 6561 * (1 / (n:ℝ) ^ ((3:ℝ)/2)) := hratio

/-- **a power bound for the exponential**: splitting `e^t` into `k` equal factors and keeping
the quadratic term of each gives `e^{-t} ≤ 2^k k^{2k} / t^{2k}` for every `k`. -/
theorem exp_neg_le_pow {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 0 < k) :
    Real.exp (-t) ≤ 2 ^ k * (k:ℝ) ^ (2 * k) / t ^ (2 * k) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hnn : (0:ℝ) ≤ t / k := by positivity
  have hq : (t / k) ^ 2 / 2 ≤ Real.exp (t / k) := by
    have h := Real.quadratic_le_exp_of_nonneg hnn
    linarith
  have hpos : (0:ℝ) < (t / k) ^ 2 / 2 := by positivity
  have hsplit : Real.exp t = Real.exp (t / k) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have hexp : ((t / k) ^ 2 / 2) ^ k ≤ Real.exp t := by
    rw [hsplit]
    gcongr
  have hinv : (Real.exp t)⁻¹ ≤ (((t / k) ^ 2 / 2) ^ k)⁻¹ :=
    inv_anti₀ (by positivity) hexp
  have hk' : (k:ℝ) ≠ 0 := ne_of_gt hk0
  have h1 : (t / (k:ℝ)) ^ 2 / 2 = t ^ 2 / (2 * (k:ℝ) ^ 2) := by
    field_simp
  have hA : ((t / (k:ℝ)) ^ 2 / 2) ^ k = t ^ (2 * k) / (2 ^ k * (k:ℝ) ^ (2 * k)) := by
    rw [h1, div_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hval : (((t / (k:ℝ)) ^ 2 / 2) ^ k)⁻¹ = 2 ^ k * (k:ℝ) ^ (2 * k) / t ^ (2 * k) := by
    rw [hA, inv_div]
  rw [Real.exp_neg, ← hval]
  exact hinv

/-- **the second series of the display**: a stretched exponential is summable along the
integers, for every positive stretching power. -/
theorem summable_exp_neg_rpow {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Summable (fun n : ℕ => Real.exp (-(c * (n:ℝ) ^ a))) := by
  set k : ℕ := ⌈1 / a⌉₊ + 1 with hkdef
  have hk : 0 < k := Nat.succ_pos _
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hka : 1 < (k:ℝ) * a := by
    have h1 : 1 / a ≤ (⌈1 / a⌉₊ : ℝ) := Nat.le_ceil _
    have : (1:ℝ) / a < k := by rw [hkdef]; push_cast; linarith
    rw [div_lt_iff₀ ha] at this
    linarith
  have hp : 1 < 2 * (k:ℝ) * a := by linarith
  set C : ℝ := 2 ^ k * (k:ℝ) ^ (2 * k) / c ^ (2 * k) with hCdef
  have hC : 0 < C := by rw [hCdef]; positivity
  have hcomp : Summable (fun n : ℕ => C * (1 / ((n:ℝ) + 1) ^ (2 * (k:ℝ) * a))) := by
    have h := (Real.summable_one_div_nat_rpow (p := 2 * (k:ℝ) * a)).2 hp
    have h2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2 * (k:ℝ) * a)) := by
      have := (summable_nat_add_iff 1).2 h
      simpa using this
    exact h2.mul_left _
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hcomp
  have hn1 : (1:ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by omega)
  have hnpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  set x : ℝ := ((n + 1 : ℕ) : ℝ) with hxdef
  have ht : 0 < c * x ^ a := by positivity
  have hbound := exp_neg_le_pow ht hk
  have hpow : (c * x ^ a) ^ (2 * k) = c ^ (2 * k) * x ^ (2 * (k:ℝ) * a) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ a) (2 * k), ← Real.rpow_mul hnpos.le]
    congr 2
    push_cast
    ring
  have hx1 : x = (n : ℝ) + 1 := by rw [hxdef]; push_cast; ring
  rw [hpow] at hbound
  calc Real.exp (-(c * x ^ a))
      ≤ 2 ^ k * (k:ℝ) ^ (2 * k) / (c ^ (2 * k) * x ^ (2 * (k:ℝ) * a)) := hbound
    _ = C * (1 / ((n:ℝ) + 1) ^ (2 * (k:ℝ) * a)) := by
        rw [hCdef, ← hx1]
        field_simp

/-- the third series of the same display. -/
theorem summable_one_div_nat_pow_six : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 6) :=
  Real.summable_one_div_nat_pow.2 (by norm_num)

end OrientedLines
