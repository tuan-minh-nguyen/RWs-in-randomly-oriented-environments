module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The dyadic sums of Sections 4.1 and 4.3

Three sums over dyadic scales recur in the boundary estimates and in the comparison of two
cutoffs, and the manuscript bounds each by a constant:

> `∑_{ρ ≥ R} (R/ρ)² ≤ C`,  `∑_ρ ρ/L ≤ C`,  `∑_r (r/L)√(β/r) ≤ C√(β/L)`.

All three are geometric series, and are proved here with their constants: `4/3`, `2` and
`2 + √2`. Only the sums are proved; the estimates they are applied to are not.

## Main results

* `OrientedLines.sum_geometric_le`: the partial sums of a geometric series.
* `OrientedLines.sum_sq_ratio_le`, `OrientedLines.sum_ratio_le`,
  `OrientedLines.sum_ratio_mul_sqrt_le`: the three dyadic sums.
-/

@[expose] public section

namespace OrientedLines

open Finset

/-- the partial sums of a geometric series of ratio below one -/
theorem sum_geometric_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ k ∈ range n, x ^ k ≤ 1 / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have hsum : (∑ k ∈ range n, x ^ k) = (1 - x ^ n) / (1 - x) := by
    rw [geom_sum_eq (by linarith : x ≠ 1),
      show x ^ n - 1 = -(1 - x ^ n) from by ring, show x - 1 = -(1 - x) from by ring,
      neg_div_neg_eq]
  rw [hsum]
  gcongr
  nlinarith [pow_nonneg hx0 n]

theorem sqrt_two_pow (k : ℕ) : Real.sqrt (2 ^ k) = Real.sqrt 2 ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

/-- **`∑_{ρ ≥ R} (R/ρ)² ≤ 4/3`** over the dyadic scales `ρ = 2^k R`. -/
theorem sum_sq_ratio_le {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ∑ k ∈ range n, (R / (2 ^ k * R)) ^ 2 ≤ 4 / 3 := by
  have hterm : ∀ k : ℕ, (R / (2 ^ k * R)) ^ 2 = ((1:ℝ) / 4) ^ k := by
    intro k
    have h : R / (2 ^ k * R) = ((1:ℝ) / 2) ^ k := by
      have : R / (2 ^ k * R) = 1 / 2 ^ k := by field_simp
      rw [this, div_pow, one_pow]
    rw [h, ← pow_mul, show ((1:ℝ) / 4) = ((1:ℝ) / 2) ^ 2 from by norm_num, ← pow_mul,
      show k * 2 = 2 * k from Nat.mul_comm k 2]
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  have h := sum_geometric_le (x := (1:ℝ) / 4) (by norm_num) (by norm_num) n
  norm_num at h
  linarith

/-- **`∑_{ρ ≤ L} ρ/L ≤ 2`** over the dyadic scales `ρ = L/2^k`. -/
theorem sum_ratio_le {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ∑ k ∈ range n, (L / 2 ^ k) / L ≤ 2 := by
  have hterm : ∀ k : ℕ, (L / 2 ^ k) / L = ((1:ℝ) / 2) ^ k := by
    intro k
    have h : (L / 2 ^ k) / L = 1 / 2 ^ k := by field_simp
    rw [h, div_pow, one_pow]
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  have h := sum_geometric_le (x := (1:ℝ) / 2) (by norm_num) (by norm_num) n
  norm_num at h
  linarith

/-- **`∑_{ρ ≤ R} √(ρ/R) ≤ 2 + √2`** over the dyadic scales `ρ = R/2^k`: the sum of
`√(ρ/R)` over the bands of `(bdry)` is bounded uniformly in the number of bands. -/
theorem sum_sqrt_ratio_le {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ∑ k ∈ range n, Real.sqrt ((R / 2 ^ k) / R) ≤ 2 + Real.sqrt 2 := by
  have hs2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hratio : (1:ℝ) / Real.sqrt 2 < 1 := by
    rw [div_lt_one hs2]
    nlinarith [hs2, hs2sq]
  have hterm : ∀ k ∈ range n, Real.sqrt ((R / 2 ^ k) / R) = (1 / Real.sqrt 2) ^ k := by
    intro k _
    have hpow : (0:ℝ) < 2 ^ k := by positivity
    have : (R / 2 ^ k) / R = (1 / 2) ^ k := by
      rw [div_pow, one_pow]
      field_simp
    rw [this, div_pow, one_pow, Real.sqrt_div' _ (by positivity), Real.sqrt_one,
      sqrt_two_pow, div_pow, one_pow]
  rw [Finset.sum_congr rfl hterm]
  have := sum_geometric_le (le_of_lt (by positivity : (0:ℝ) < 1 / Real.sqrt 2)) hratio n
  have hden : 1 - 1 / Real.sqrt 2 > 0 := by linarith
  have hval : 1 / (1 - 1 / Real.sqrt 2) = 2 + Real.sqrt 2 := by
    rw [eq_comm, eq_div_iff (ne_of_gt hden)]
    field_simp
    nlinarith [hs2, hs2sq]
  calc ∑ k ∈ range n, (1 / Real.sqrt 2) ^ k ≤ 1 / (1 - 1 / Real.sqrt 2) := this
    _ = 2 + Real.sqrt 2 := hval

/-- **`∑_r (r/L)√(β/r) ≤ (2+√2)√(β/L)`** over the dyadic scales `r = L/2^k`. -/
theorem sum_ratio_mul_sqrt_le {L β : ℝ} (hL : 0 < L) (_hβ : 0 ≤ β) (n : ℕ) :
    ∑ k ∈ range n, ((L / 2 ^ k) / L) * Real.sqrt (β / (L / 2 ^ k))
      ≤ (2 + Real.sqrt 2) * Real.sqrt (β / L) := by
  have hs2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hratio : (1:ℝ) / Real.sqrt 2 < 1 := by
    rw [div_lt_one hs2]
    nlinarith [hs2sq, hs2]
  have hhalf : (1:ℝ) / 2 * Real.sqrt 2 = 1 / Real.sqrt 2 := by
    rw [eq_div_iff (ne_of_gt hs2)]
    nlinarith [hs2sq]
  have hterm : ∀ k : ℕ, ((L / 2 ^ k) / L) * Real.sqrt (β / (L / 2 ^ k))
      = ((1:ℝ) / Real.sqrt 2) ^ k * Real.sqrt (β / L) := by
    intro k
    have h1 : (L / 2 ^ k) / L = ((1:ℝ) / 2) ^ k := by
      have h : (L / 2 ^ k) / L = 1 / 2 ^ k := by field_simp
      rw [h, div_pow, one_pow]
    have hdiv : β / (L / 2 ^ k) = 2 ^ k * (β / L) := by field_simp
    rw [h1, hdiv, Real.sqrt_mul (by positivity), sqrt_two_pow, ← mul_assoc, ← mul_pow, hhalf]
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_mul]
  have hgeo := sum_geometric_le (x := (1:ℝ) / Real.sqrt 2) (by positivity) hratio n
  have hne : (1:ℝ) - 1 / Real.sqrt 2 ≠ 0 := by linarith
  have hprod : (2 + Real.sqrt 2) * (1 - 1 / Real.sqrt 2) = 1 := by
    field_simp
    nlinarith [hs2sq, hs2]
  have hconst : 1 / (1 - 1 / Real.sqrt 2) = 2 + Real.sqrt 2 := by
    rw [div_eq_iff hne]
    exact hprod.symm
  rw [hconst] at hgeo
  exact mul_le_mul_of_nonneg_right hgeo (Real.sqrt_nonneg _)

/-- **`∑_{ρ ≥ R} (R/ρ)²(ρ/L) ≤ 2R/L`** over the dyadic scales `ρ = 2^kR`: the centred
variance of `(cutosc)` carries the extra factor `(R/ρ)²` against the boundary fraction
`ρ/L`, and the two together telescope to the stated multiple of `R/L`. -/
theorem sum_sq_ratio_mul_ratio_le {R L : ℝ} (hR : 0 < R) (hL : 0 < L) (n : ℕ) :
    ∑ k ∈ range n, (R / (2 ^ k * R)) ^ 2 * ((2 ^ k * R) / L) ≤ 2 * R / L := by
  have hterm : ∀ k ∈ range n, (R / (2 ^ k * R)) ^ 2 * ((2 ^ k * R) / L)
      = R / L * (1 / 2) ^ k := by
    intro k _
    have hpow : (0:ℝ) < 2 ^ k := by positivity
    rw [show ((1:ℝ) / 2) ^ k = 1 / 2 ^ k from by rw [div_pow, one_pow]]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hgeo := sum_geometric_le (x := (1:ℝ) / 2) (by norm_num) (by norm_num) n
  have hval : (1:ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rw [hval] at hgeo
  have hRL : 0 ≤ R / L := by positivity
  calc R / L * ∑ k ∈ range n, ((1:ℝ) / 2) ^ k ≤ R / L * 2 :=
        mul_le_mul_of_nonneg_left hgeo hRL
    _ = 2 * R / L := by ring

end OrientedLines
