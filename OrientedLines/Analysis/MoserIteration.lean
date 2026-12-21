module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The finite Moser iteration

The last part of Step 2 of Proposition 5.1 runs the reverse Hölder estimate

`‖g‖_{3k} ≤ (C k^8)^{1/k} ‖g‖_k`

along the exponents `k_j = 2·3^j` and stops at the first `J` with `k_J ≥ 2 log(2+R³)`; the
conclusion is that `‖g‖_{k_J}` is at most a fixed multiple of `‖g‖_2`, because the exponents
grow geometrically and the logarithms of the factors are summable. This module proves that.

The sum of the logarithms is `∑_j (log C + 8 log k_j)/k_j`, which splits into
`(log C + 8 log 2)/2` times `∑_j 3^{-j}` and `4 log 3` times `∑_j j 3^{-j}`. Both series are
summed in closed form by induction — `∑_{j<J} 3^{-j} = (3/2)(1 - 3^{-J})` and
`∑_{j<J} j 3^{-j} = 3/4 - (3J/2 + 3/4) 3^{-J}` — so the total is at most
`(3/4) log C + 6 log 2 + 3 log 3`, and the product of the factors is at most `1728 C^{3/4}`,
whatever the number of steps.

The module also proves the elementary bound that turns the last exponent into a supremum:
on a finite set whose weights are at least `δ`, the maximum of `|f|` is at most `δ^{-1/k}`
times `(∑ m |f|^k)^{1/k}`.

## Main results

* `OrientedLines.moser_prod_le`: the product of the factors is at most `1728 C^{3/4}`.
* `OrientedLines.moser_iteration`: hence `u_J ≤ 1728 C^{3/4} u_0` for every `J`.
* `OrientedLines.abs_le_rpow_mul_rpow_sum`: the supremum against a weighted `L^k` norm.
* `OrientedLines.sq_mul_wLpPow_le`: the absorption `a² ⟨|f|^{k-2}⟩ ≤ ⟨|f|^k⟩` for `|f| ≥ a`,
  which is what makes the reverse Hölder estimate close.
* `OrientedLines.wLpNorm_moserExp_le`: the conclusion, `‖f‖_{k_J} ≤ 1728 C^{3/4} ‖f‖_2`,
  from the reverse Hölder estimate at every exponent of the ladder.
-/

@[expose] public section

open Finset

namespace OrientedLines

/-- the geometric sum with ratio `1/3`. -/
theorem sum_geom_third (J : ℕ) :
    ∑ j ∈ range J, ((1:ℝ) / 3) ^ j = 3 / 2 * (1 - (1 / 3) ^ J) := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- the geometric sum with ratio `1/3`, weighted by the index. -/
theorem sum_mul_geom_third (J : ℕ) :
    ∑ j ∈ range J, (j : ℝ) * (1 / 3) ^ j = 3 / 4 - (3 * J / 2 + 3 / 4) * (1 / 3) ^ J := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_geom_third_le (J : ℕ) : ∑ j ∈ range J, ((1:ℝ) / 3) ^ j ≤ 3 / 2 := by
  rw [sum_geom_third]
  have : (0:ℝ) ≤ (1 / 3) ^ J := by positivity
  nlinarith

theorem sum_mul_geom_third_le (J : ℕ) : ∑ j ∈ range J, (j : ℝ) * (1 / 3) ^ j ≤ 3 / 4 := by
  rw [sum_mul_geom_third]
  have h1 : (0:ℝ) ≤ (1 / 3) ^ J := by positivity
  have h2 : (0:ℝ) ≤ 3 * (J : ℝ) / 2 + 3 / 4 := by positivity
  nlinarith

/-- the exponents `k_j = 2 · 3^j` of the iteration. -/
noncomputable def moserExp (j : ℕ) : ℝ := 2 * 3 ^ j

theorem moserExp_pos (j : ℕ) : 0 < moserExp j := by
  rw [moserExp]
  positivity

theorem log_moserExp (j : ℕ) :
    Real.log (moserExp j) = Real.log 2 + (j : ℝ) * Real.log 3 := by
  rw [moserExp, Real.log_mul (by norm_num) (by positivity), Real.log_pow]

/-- the weights of the iteration sum to a bounded total. -/
theorem sum_moser_weights_le {C : ℝ} (hC : 1 ≤ C) (J : ℕ) :
    ∑ j ∈ range J, (Real.log C + 8 * Real.log (moserExp j)) / moserExp j
      ≤ 3 / 4 * Real.log C + 6 * Real.log 2 + 3 * Real.log 3 := by
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hterm : ∀ j : ℕ, (Real.log C + 8 * Real.log (moserExp j)) / moserExp j
      = (Real.log C + 8 * Real.log 2) / 2 * (1 / 3) ^ j
        + 4 * Real.log 3 * ((j : ℝ) * (1 / 3) ^ j) := by
    intro j
    rw [log_moserExp, moserExp, div_pow, one_pow]
    have h3 : (3:ℝ) ^ j ≠ 0 := by positivity
    field_simp
    ring
  simp only [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : (Real.log C + 8 * Real.log 2) / 2 * ∑ j ∈ range J, ((1:ℝ) / 3) ^ j
      ≤ (Real.log C + 8 * Real.log 2) / 2 * (3 / 2) :=
    mul_le_mul_of_nonneg_left (sum_geom_third_le J) (by linarith)
  have h2 : 4 * Real.log 3 * ∑ j ∈ range J, (j : ℝ) * (1 / 3) ^ j
      ≤ 4 * Real.log 3 * (3 / 4) :=
    mul_le_mul_of_nonneg_left (sum_mul_geom_third_le J) (by linarith)
  linarith

/-- the product of the factors of the iteration is bounded, uniformly in the number of steps. -/
theorem moser_prod_le {C : ℝ} (hC : 1 ≤ C) (J : ℕ) :
    ∏ j ∈ range J, (C * moserExp j ^ (8:ℕ)) ^ (1 / moserExp j) ≤ 1728 * C ^ ((3:ℝ) / 4) := by
  have hC0 : (0:ℝ) < C := by linarith
  have hpos : ∀ j : ℕ, 0 < C * moserExp j ^ (8:ℕ) :=
    fun j => mul_pos hC0 (pow_pos (moserExp_pos j) 8)
  have hlogf : ∀ j : ℕ, Real.log ((C * moserExp j ^ (8:ℕ)) ^ (1 / moserExp j))
      = (Real.log C + 8 * Real.log (moserExp j)) / moserExp j := by
    intro j
    rw [Real.log_rpow (hpos j), Real.log_mul (ne_of_gt hC0)
      (ne_of_gt (pow_pos (moserExp_pos j) 8)), Real.log_pow]
    push_cast
    ring
  have hprod : ∏ j ∈ range J, (C * moserExp j ^ (8:ℕ)) ^ (1 / moserExp j)
      = Real.exp (∑ j ∈ range J, (Real.log C + 8 * Real.log (moserExp j)) / moserExp j) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← hlogf j, Real.exp_log (Real.rpow_pos_of_pos (hpos j) _)]
  rw [hprod]
  refine le_trans (Real.exp_le_exp.2 (sum_moser_weights_le hC J)) ?_
  have e1 : Real.exp (3 / 4 * Real.log C) = C ^ ((3:ℝ) / 4) := by
    rw [Real.rpow_def_of_pos hC0]
    congr 1
    ring
  have e2 : Real.exp (6 * Real.log 2) = 64 := by
    rw [show (6:ℝ) * Real.log 2 = Real.log 2 * 6 by ring,
      ← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      show ((6:ℝ)) = ((6:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have e3 : Real.exp (3 * Real.log 3) = 27 := by
    rw [show (3:ℝ) * Real.log 3 = Real.log 3 * 3 by ring,
      ← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3),
      show ((3:ℝ)) = ((3:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [Real.exp_add, Real.exp_add, e1, e2, e3]
  exact le_of_eq (by ring)

/-- **the finite Moser iteration**: a sequence that gains a factor `(C k_j^8)^{1/k_j}` at the
`j`-th step, with `k_j = 2·3^j`, grows by at most a fixed factor however many steps are taken. -/
theorem moser_iteration_of_lt {u : ℕ → ℝ} (hu0 : 0 ≤ u 0) {C : ℝ} (hC : 1 ≤ C)
    (J : ℕ) (hstep : ∀ j < J, u (j + 1) ≤ (C * moserExp j ^ (8:ℕ)) ^ (1 / moserExp j) * u j) :
    u J ≤ 1728 * C ^ ((3:ℝ) / 4) * u 0 := by
  have hC0 : (0:ℝ) < C := by linarith
  have hbase : ∀ n : ℕ, n ≤ J →
      u n ≤ (∏ j ∈ range n, (C * moserExp j ^ (8:ℕ)) ^ (1 / moserExp j)) * u 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hfac : (0:ℝ) < (C * moserExp m ^ (8:ℕ)) ^ (1 / moserExp m) :=
        Real.rpow_pos_of_pos (mul_pos hC0 (pow_pos (moserExp_pos m) 8)) _
      calc u (m + 1)
          ≤ (C * moserExp m ^ (8:ℕ)) ^ (1 / moserExp m) * u m := hstep m (by omega)
        _ ≤ (C * moserExp m ^ (8:ℕ)) ^ (1 / moserExp m)
              * ((∏ j ∈ range m, (C * moserExp j ^ (8:ℕ)) ^ (1 / moserExp j)) * u 0) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) hfac.le
        _ = (∏ j ∈ range (m + 1), (C * moserExp j ^ (8:ℕ)) ^ (1 / moserExp j)) * u 0 := by
            rw [Finset.prod_range_succ]
            ring
  exact le_trans (hbase J le_rfl) (mul_le_mul_of_nonneg_right (moser_prod_le hC J) hu0)

/-- An iteration bound with a recurrence at all exponents. -/
theorem moser_iteration {u : ℕ → ℝ} (hu0 : 0 ≤ u 0) {C : ℝ} (hC : 1 ≤ C)
    (hstep : ∀ j, u (j + 1) ≤ (C * moserExp j ^ (8:ℕ)) ^ (1 / moserExp j) * u j) (J : ℕ) :
    u J ≤ 1728 * C ^ ((3:ℝ) / 4) * u 0 :=
  moser_iteration_of_lt hu0 hC J (fun j _ => hstep j)

/-- **the supremum against a weighted `L^k` norm**: on a finite set carrying weights at least
`δ`, the maximum of `|f|` is at most `δ^{-1/k}` times `(∑ m |f|^k)^{1/k}`. This is the step
`‖f‖_∞ ≤ (CR³)^{1/k}‖f‖_k` of the manuscript, with `δ` the smallest normalized vertex weight. -/
theorem abs_le_rpow_mul_rpow_sum {V : Type*} [Fintype V] {m : V → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ x, δ ≤ m x) {k : ℝ} (hk : 0 < k) (f : V → ℝ) (x₀ : V) :
    |f x₀| ≤ δ⁻¹ ^ (1 / k) * (∑ x, m x * |f x| ^ k) ^ (1 / k) := by
  have hterm : ∀ x : V, 0 ≤ m x * |f x| ^ k := fun x =>
    mul_nonneg (le_trans hδ.le (hm x)) (Real.rpow_nonneg (abs_nonneg _) _)
  have hsum : δ * |f x₀| ^ k ≤ ∑ x, m x * |f x| ^ k := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun x => m x * |f x| ^ k)
      (fun x _ => hterm x) (Finset.mem_univ x₀))
    exact mul_le_mul_of_nonneg_right (hm x₀) (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |f x₀| ^ k ≤ δ⁻¹ * ∑ x, m x * |f x| ^ k := by
    rw [← div_eq_inv_mul, le_div_iff₀ hδ]
    linarith [hsum]
  have hk0 : 0 ≤ 1 / k := by positivity
  have hmono := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (f x₀)) k) hle hk0
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div, div_self (ne_of_gt hk), Real.rpow_one,
    Real.mul_rpow (by positivity) (Finset.sum_nonneg fun x _ => hterm x)] at hmono
  exact hmono

theorem moserExp_succ (j : ℕ) : moserExp (j + 1) = 3 * moserExp j := by
  rw [moserExp, moserExp, pow_succ]
  ring

/-! ### The weighted norms of the iteration -/

variable {V : Type*} [Fintype V]

/-- the `p`-th power of the normalized `L^p` norm, `‖f‖_p^p = ⟨|f|^p⟩`. -/
noncomputable def wLpPow (m f : V → ℝ) (p : ℝ) : ℝ := ∑ x, m x * |f x| ^ p

/-- the normalized `L^p` norm of the manuscript. -/
noncomputable def wLpNorm (m f : V → ℝ) (p : ℝ) : ℝ := wLpPow m f p ^ (1 / p)

theorem wLpPow_nonneg {m : V → ℝ} (hm : ∀ x, 0 ≤ m x) (f : V → ℝ) (p : ℝ) :
    0 ≤ wLpPow m f p :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hm x) (Real.rpow_nonneg (abs_nonneg _) _)

/-- **the absorption `W ≥ a`**: the manuscript's step from `R²‖S₀‖_∞²⟨W^{k-2}⟩` to `⟨W^k⟩`,
which is what makes the reverse Hölder estimate close. -/
theorem sq_mul_wLpPow_le {m f : V → ℝ} {a k : ℝ} (ha : 0 < a) (hm : ∀ x, 0 ≤ m x)
    (hf : ∀ x, a ≤ |f x|) :
    a ^ 2 * wLpPow m f (k - 2) ≤ wLpPow m f k := by
  rw [wLpPow, wLpPow, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hx : 0 < |f x| := lt_of_lt_of_le ha (hf x)
  have hsplit : |f x| ^ k = |f x| ^ (k - 2) * |f x| ^ (2:ℝ) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hsq : |f x| ^ (2:ℝ) = |f x| ^ (2:ℕ) := by
    rw [show ((2:ℝ)) = ((2:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hge : a ^ 2 ≤ |f x| ^ (2:ℕ) := by nlinarith [hf x, ha.le]
  have hpow : (0:ℝ) ≤ |f x| ^ (k - 2) := Real.rpow_nonneg (abs_nonneg _) _
  rw [hsplit, hsq]
  calc a ^ 2 * (m x * |f x| ^ (k - 2))
      = m x * |f x| ^ (k - 2) * a ^ 2 := by ring
    _ ≤ m x * |f x| ^ (k - 2) * |f x| ^ (2:ℕ) :=
        mul_le_mul_of_nonneg_left hge (mul_nonneg (hm x) hpow)
    _ = m x * (|f x| ^ (k - 2) * |f x| ^ (2:ℕ)) := by ring

/-- **the reverse Hölder estimate in the form the iteration uses**. -/
theorem wLpNorm_three_mul_le {m f : V → ℝ} {C k : ℝ} (hm : ∀ x, 0 ≤ m x) (hC : 0 ≤ C)
    (hk : 0 < k) (h : wLpPow m f (3 * k) ^ ((1:ℝ) / 3) ≤ C * wLpPow m f k) :
    wLpNorm m f (3 * k) ≤ C ^ (1 / k) * wLpNorm m f k := by
  have h3 : (0:ℝ) ≤ wLpPow m f (3 * k) := wLpPow_nonneg hm f _
  have hkk : (0:ℝ) ≤ wLpPow m f k := wLpPow_nonneg hm f _
  have hkinv : (0:ℝ) ≤ 1 / k := by positivity
  have hsplit : wLpNorm m f (3 * k) = (wLpPow m f (3 * k) ^ ((1:ℝ) / 3)) ^ (1 / k) := by
    rw [wLpNorm, ← Real.rpow_mul h3]
    congr 1
    field_simp
  rw [hsplit, wLpNorm, ← Real.mul_rpow hC hkk]
  exact Real.rpow_le_rpow (Real.rpow_nonneg h3 _) h hkinv

/-- **the conclusion of the finite iteration**: along the exponents `k_j = 2·3^j`, the
normalized norms stay within a fixed multiple of the `L²` norm. -/
theorem wLpNorm_moserExp_le_of_lt {m f : V → ℝ} {C : ℝ} (hm : ∀ x, 0 ≤ m x) (hC : 1 ≤ C)
    (J : ℕ) (hstep : ∀ j < J, wLpPow m f (3 * moserExp j) ^ ((1:ℝ) / 3)
      ≤ C * moserExp j ^ (8:ℕ) * wLpPow m f (moserExp j)) :
    wLpNorm m f (moserExp J) ≤ 1728 * C ^ ((3:ℝ) / 4) * wLpNorm m f 2 := by
  have h0 : moserExp 0 = 2 := by norm_num [moserExp]
  have hu0 : 0 ≤ wLpNorm m f (moserExp 0) := by
    rw [wLpNorm]
    exact Real.rpow_nonneg (wLpPow_nonneg hm f _) _
  have hiter := moser_iteration_of_lt (u := fun j => wLpNorm m f (moserExp j)) hu0 hC J ?_
  · rwa [h0] at hiter
  · intro j hj
    have hkpos : (0:ℝ) < moserExp j := moserExp_pos j
    have hCk : (0:ℝ) ≤ C * moserExp j ^ (8:ℕ) :=
      mul_nonneg (by linarith) (pow_nonneg hkpos.le 8)
    have h := wLpNorm_three_mul_le hm hCk hkpos (hstep j hj)
    rw [← moserExp_succ j] at h
    exact h

/-- The same bound when the reverse Hölder estimate holds at all exponents. -/
theorem wLpNorm_moserExp_le {m f : V → ℝ} {C : ℝ} (hm : ∀ x, 0 ≤ m x) (hC : 1 ≤ C)
    (hstep : ∀ j : ℕ, wLpPow m f (3 * moserExp j) ^ ((1:ℝ) / 3)
      ≤ C * moserExp j ^ (8:ℕ) * wLpPow m f (moserExp j)) (J : ℕ) :
    wLpNorm m f (moserExp J) ≤ 1728 * C ^ ((3:ℝ) / 4) * wLpNorm m f 2 :=
  wLpNorm_moserExp_le_of_lt hm hC J (fun j _ => hstep j)

/-- the supremum against the last norm of the iteration. -/
theorem abs_le_rpow_mul_wLpNorm {m : V → ℝ} {δ : ℝ} (hδ : 0 < δ) (hm : ∀ x, δ ≤ m x)
    {k : ℝ} (hk : 0 < k) (f : V → ℝ) (x₀ : V) :
    |f x₀| ≤ δ⁻¹ ^ (1 / k) * wLpNorm m f k :=
  abs_le_rpow_mul_rpow_sum hδ hm hk f x₀

end OrientedLines
