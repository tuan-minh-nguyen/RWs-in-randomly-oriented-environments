module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Ring.GeomSum

/-!
# The two elementary steps of the iteration

Step 2 of Lemma `large` controls a sequence of differences by a contraction with a constant
error, and Step 3 replaces a sum along the sequence of coefficients by an integral:

> `δ_j ≤ θ^j δ_0 + C f(s_0,ν)/(1-θ)`,  `∑_{j<k} δ_j ≤ δ_0/(1-θ) + C k f(s_0,ν)`,
> `∑_{j<n} s̄_j^{3/8} Δs̄_j ≤ ∫_{s̄_0}^{s̄_n} s^{3/8} ds`.

Both are elementary and are proved here, the first by induction and the second because the left
sum is the left Riemann sum of an increasing function. The estimates they are applied to are
not proved here.

## Main results

* `OrientedLines.le_geom_of_rec`: the solution of the contraction with a constant error.
* `OrientedLines.sum_le_of_rec`: the sum of the first `k` terms.
* `OrientedLines.sum_mul_sub_le_integral`: the left Riemann sum of an increasing function is at
  most its integral.
-/

@[expose] public section

namespace OrientedLines

open Finset

/-- **the contraction with a constant error**: a sequence obeying `δ_{j+1} ≤ θ δ_j + e` with
`0 ≤ θ < 1` stays below the geometric term plus `e/(1-θ)`. -/
theorem le_geom_of_rec {θ e : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (he : 0 ≤ e) {δ : ℕ → ℝ}
    (hrec : ∀ j, δ (j + 1) ≤ θ * δ j + e) (j : ℕ) :
    δ j ≤ θ ^ j * δ 0 + e / (1 - θ) := by
  induction j with
  | zero =>
      have : 0 ≤ e / (1 - θ) := div_nonneg he (by linarith)
      simpa using this
  | succ n ih =>
      have hpos : 0 < 1 - θ := by linarith
      have h1 : θ * δ n ≤ θ * (θ ^ n * δ 0 + e / (1 - θ)) :=
        mul_le_mul_of_nonneg_left ih hθ0
      have h2 : θ * (e / (1 - θ)) + e = e / (1 - θ) := by
        field_simp
        ring
      calc δ (n + 1) ≤ θ * δ n + e := hrec n
        _ ≤ θ * (θ ^ n * δ 0 + e / (1 - θ)) + e := by linarith
        _ = θ ^ (n + 1) * δ 0 + (θ * (e / (1 - θ)) + e) := by ring
        _ = θ ^ (n + 1) * δ 0 + e / (1 - θ) := by rw [h2]

/-- **the sum of the first `k` terms**: the geometric part sums to at most `δ_0/(1-θ)`. -/
theorem sum_le_of_rec {θ e : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (he : 0 ≤ e) {δ : ℕ → ℝ}
    (hδ0 : 0 ≤ δ 0) (hrec : ∀ j, δ (j + 1) ≤ θ * δ j + e) (k : ℕ) :
    ∑ j ∈ range k, δ j ≤ δ 0 / (1 - θ) + k * (e / (1 - θ)) := by
  have hpos : 0 < 1 - θ := by linarith
  have hgeom : (∑ j ∈ range k, θ ^ j) ≤ 1 / (1 - θ) := by
    have hsum : (∑ j ∈ range k, θ ^ j) = (1 - θ ^ k) / (1 - θ) := by
      rw [geom_sum_eq (by linarith : θ ≠ 1),
        show θ ^ k - 1 = -(1 - θ ^ k) from by ring, show θ - 1 = -(1 - θ) from by ring,
        neg_div_neg_eq]
    rw [hsum]
    gcongr
    nlinarith [pow_nonneg hθ0 k]
  calc ∑ j ∈ range k, δ j
      ≤ ∑ j ∈ range k, (θ ^ j * δ 0 + e / (1 - θ)) :=
        Finset.sum_le_sum fun j _ => le_geom_of_rec hθ0 hθ1 he hrec j
    _ = (∑ j ∈ range k, θ ^ j) * δ 0 + k * (e / (1 - θ)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, card_range,
          nsmul_eq_mul]
    _ ≤ 1 / (1 - θ) * δ 0 + k * (e / (1 - θ)) := by gcongr
    _ = δ 0 / (1 - θ) + k * (e / (1 - θ)) := by ring

/-- **the left Riemann sum of an increasing function** is at most its integral. -/
theorem sum_mul_sub_le_integral {g : ℝ → ℝ} (hg : Continuous g) (hmono : Monotone g)
    {s : ℕ → ℝ} (hs : Monotone s) (n : ℕ) :
    ∑ j ∈ range n, g (s j) * (s (j + 1) - s j) ≤ ∫ x in (s 0)..(s n), g x := by
  induction n with
  | zero => simp
  | succ m ih =>
      have hle : s m ≤ s (m + 1) := hs (Nat.le_succ m)
      have hstep : g (s m) * (s (m + 1) - s m) ≤ ∫ x in (s m)..(s (m + 1)), g x := by
        have hconst : (∫ x in (s m)..(s (m + 1)), g (s m)) = g (s m) * (s (m + 1) - s m) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        rw [← hconst]
        exact intervalIntegral.integral_mono_on hle intervalIntegrable_const
          (hg.intervalIntegrable _ _) fun x hx => hmono hx.1
      have hadd : (∫ x in (s 0)..(s m), g x) + ∫ x in (s m)..(s (m + 1)), g x
          = ∫ x in (s 0)..(s (m + 1)), g x :=
        intervalIntegral.integral_add_adjacent_intervals
          (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
      rw [Finset.sum_range_succ, ← hadd]
      linarith [ih, hstep]

/-! ### The power integral of Step 3 -/

/-- **the power integral**: `∫_a^b s^r ds ≤ b^{r+1}/(r+1)` for `0 ≤ a ≤ b` and `r > -1`. -/
theorem integral_rpow_le {r a b : ℝ} (hr : -1 < r) (ha : 0 ≤ a) (_hab : a ≤ b) :
    ∫ x in a..b, x ^ r ≤ b ^ (r + 1) / (r + 1) := by
  have hr1 : 0 < r + 1 := by linarith
  rw [integral_rpow (Or.inl hr)]
  gcongr
  linarith [Real.rpow_nonneg ha (r + 1)]

/-- **the instance Step 3 uses**: `∫ s^{3/8} ds ≤ (8/11)s_n^{11/8}`, which turns the sum
`∑_{j<n} s̄_j^{3/8}Δs̄_j` into the stated power of the final coefficient. -/
theorem integral_rpow_three_eighths_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, x ^ ((3:ℝ) / 8) ≤ 8 / 11 * b ^ ((11:ℝ) / 8) := by
  have h := integral_rpow_le (r := (3:ℝ) / 8) (by norm_num) ha hab
  rw [show (3:ℝ) / 8 + 1 = 11 / 8 from by norm_num] at h
  refine h.trans (le_of_eq ?_)
  ring

end OrientedLines
