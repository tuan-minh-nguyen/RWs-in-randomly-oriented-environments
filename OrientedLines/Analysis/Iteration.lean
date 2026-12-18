module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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

/-! ### Absorbing a lower power -/

/-- **a lower power is absorbed**: for `0 < p < q` and any `ε > 0`, `x^p ≤ εx^q + M^p` with
`M = ε^{1/(p-q)}`.  This is how `(iterate)` closes: its error `Cν^{-1/4}s̄^{11/8}` is absorbed
by half of `s̄^{3/2}` up to a constant, which is what makes `s̄^{3/2}` comparable to `log R`. -/
theorem rpow_le_eps_rpow_add {p q ε : ℝ} (hp : 0 < p) (hpq : p < q) (hε : 0 < ε) {x : ℝ}
    (hx : 0 ≤ x) :
    x ^ p ≤ ε * x ^ q + (ε ^ (1 / (p - q))) ^ p := by
  set M : ℝ := ε ^ (1 / (p - q)) with hM
  have hMpos : 0 < M := Real.rpow_pos_of_pos hε _
  have hpq' : p - q < 0 := by linarith
  have hMsub : M ^ (p - q) = ε := by
    rw [hM, ← Real.rpow_mul hε.le, one_div, inv_mul_cancel₀ (ne_of_lt hpq'), Real.rpow_one]
  rcases le_total x M with hxM | hMx
  · have h1 : x ^ p ≤ M ^ p := Real.rpow_le_rpow hx hxM hp.le
    have h2 : 0 ≤ ε * x ^ q := by positivity
    linarith
  · have hxpos : 0 < x := lt_of_lt_of_le hMpos hMx
    have hsplit : x ^ p = x ^ q * x ^ (p - q) := by
      rw [← Real.rpow_add hxpos]
      ring_nf
    have hmono : x ^ (p - q) ≤ M ^ (p - q) :=
      Real.rpow_le_rpow_of_nonpos hMpos hMx hpq'.le
    have hqnn : 0 ≤ x ^ q := Real.rpow_nonneg hx q
    have hMp : 0 ≤ M ^ p := Real.rpow_nonneg hMpos.le p
    calc x ^ p = x ^ q * x ^ (p - q) := hsplit
      _ ≤ x ^ q * M ^ (p - q) := mul_le_mul_of_nonneg_left hmono hqnn
      _ = ε * x ^ q := by rw [hMsub]; ring
      _ ≤ ε * x ^ q + M ^ p := by linarith

/-- the constant that absorbs the error of `(iterate)` into half of `s̄^{3/2}`. -/
noncomputable def absorbConst (C' : ℝ) : ℝ :=
  C' * ((1 / (2 * C')) ^ (1 / ((11:ℝ) / 8 - 3 / 2))) ^ ((11:ℝ) / 8)

/-- **the error of `(iterate)` is absorbed**: `C'x^{11/8} ≤ ½x^{3/2} + absorbConst C'`. -/
theorem absorb_eleven_eighths {C' x : ℝ} (hC' : 0 < C') (hx : 0 ≤ x) :
    C' * x ^ ((11:ℝ) / 8) ≤ x ^ ((3:ℝ) / 2) / 2 + absorbConst C' := by
  have h := rpow_le_eps_rpow_add (p := (11:ℝ) / 8) (q := (3:ℝ) / 2) (ε := 1 / (2 * C'))
    (by norm_num) (by norm_num) (by positivity) hx
  have hmul := mul_le_mul_of_nonneg_left h hC'.le
  refine hmul.trans (le_of_eq ?_)
  rw [absorbConst, mul_add]
  congr 1
  field_simp

/-- **`(iterate)` pins `s̄^{3/2}` between two multiples of `log R`**: an estimate
`|x^{3/2} - AL| ≤ C + C'x^{11/8}` forces `x^{3/2}` to lie between `⅔(AL - C - K)` and
`2(AL + C + K)`, with `K` the absorbing constant.  This is what `(largeasym)` reads off. -/
theorem bounds_of_abs_sub_le {A C C' L x : ℝ} (hC' : 0 < C') (hx : 0 ≤ x)
    (h : |x ^ ((3:ℝ) / 2) - A * L| ≤ C + C' * x ^ ((11:ℝ) / 8)) :
    x ^ ((3:ℝ) / 2) ≤ 2 * (A * L + C + absorbConst C')
      ∧ 2 * (A * L - C - absorbConst C') / 3 ≤ x ^ ((3:ℝ) / 2) := by
  have habs := absorb_eleven_eighths hC' hx
  have hle := (abs_le.1 h).2
  have hge := (abs_le.1 h).1
  constructor
  · linarith
  · linarith

end OrientedLines
