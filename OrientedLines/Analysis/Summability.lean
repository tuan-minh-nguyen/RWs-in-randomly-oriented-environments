module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The summability checks of Lemma 6.1

Lemma `occupation` closes its Borel-Cantelli argument by checking three series explicitly:

> To check summability explicitly, we have
> `∑ₙ s̄^{-4}(1+log s̄)^4 ≤ C ∑ₙ n^{-2}(1+log n)^4 < ∞`, `∑ₙ e^{-c s̄^β} ≤ ∑ₙ e^{-c' n^{β/2}} < ∞`,
> and `∑ₙ s̄^{-12} ≤ C ∑ₙ n^{-6} < ∞`.

The first and third of these are proved here. The logarithmic weight is absorbed by a fractional
power: from `r log x ≤ x^r - 1` with `r = 1/8` the weight `(1+log n)^4` is at most `6561 √n`, so
the terms are at most `6561 n^{-3/2}` and the `p`-series test applies. The exponential series is
not proved here.

## Main results

* `OrientedLines.log_le_rpow_div`: `log x ≤ x^r / r` for every positive `r`.
* `OrientedLines.summable_log_pow_div_sq`: the first series converges.
* `OrientedLines.summable_one_div_nat_pow_six`: and so does the third.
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

/-- the third series of the same display. -/
theorem summable_one_div_nat_pow_six : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 6) :=
  Real.summable_one_div_nat_pow.2 (by norm_num)

end OrientedLines
