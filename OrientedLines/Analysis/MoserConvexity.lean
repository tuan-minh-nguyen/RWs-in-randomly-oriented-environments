module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The convexity inequalities of the Moser iteration

Step 2 of Proposition 5.1 runs a Moser iteration on the joined cubes. It rests on a family of
elementary inequalities in one real variable, for the regularised absolute value

`W(z) = (z² + a²)^{1/2}`,  `Φ = W^k`,  `Ψ(z) = ∫₀^z W^{(k-2)/2}`,

with `a ≠ 0` and `k ≥ 2`. This module proves them.

The second derivative of `Φ` is `k W^{k-4}((k-1)z² + a²)`, which lies between `k W^{k-2}` and
`k² W^{k-2}`, that is, between `k` and `k²` times `(Ψ')²`. Integrating that bound against the
increment of `Ψ` gives the two difference inequalities the iteration uses. The increment of `Ψ`
itself is bounded below by the manuscript's segment argument: on the piece of length
`|y-x|/(4k)` next to the endpoint where `W` is largest, `W` is at least `1 - 1/(2k)` times its
largest value, because `W` is `1`-Lipschitz and `|y - x| ≤ 2 max(W(x), W(y))`; Bernoulli's
inequality then keeps `(1 - 1/(2k))^{(k-2)/2}` above `3/4`, so that the whole increment is at
least `|y-x| max(W(x), W(y))^{(k-2)/2} / (8k)`.

## Main results

* `OrientedLines.le_moserPhi''`, `OrientedLines.moserPhi''_le`: the two-sided bound for `Φ''`.
* `OrientedLines.length_mul_rpow_le_moserPsi_sub`: the segment bound for the increment of `Ψ`.
* `OrientedLines.abs_moserPhi'_sub_le`: `|Φ'(y) - Φ'(x)| ≤ k² M^{(k-2)/2} |Ψ(y) - Ψ(x)|`.
* `OrientedLines.moserTaylor_le`: the Taylor error of `Φ` is at most `8k³ |Ψ(y) - Ψ(x)|²`.
* `OrientedLines.abs_moserWpow_sub_le`: `|W(y)^{k/2} - W(x)^{k/2}| ≤ (k/2) |Ψ(y) - Ψ(x)|`.
-/

@[expose] public section

open Real Set

namespace OrientedLines

/-- the regularised absolute value `W(z) = (z² + a²)^{1/2}` of the Moser iteration. -/
noncomputable def moserW (a z : ℝ) : ℝ := Real.sqrt (z ^ 2 + a ^ 2)

variable {a : ℝ}

theorem moserW_nonneg (z : ℝ) : 0 ≤ moserW a z := Real.sqrt_nonneg _

theorem sq_moserW (z : ℝ) : (moserW a z) ^ 2 = z ^ 2 + a ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem moserW_pos (ha : a ≠ 0) (z : ℝ) : 0 < moserW a z :=
  Real.sqrt_pos.2 (by positivity)

theorem abs_le_moserW (z : ℝ) : |z| ≤ moserW a z := by
  have h : |z| = Real.sqrt (z ^ 2) := (Real.sqrt_sq_eq_abs z).symm
  rw [h]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])

theorem abs_coeff_le_moserW (z : ℝ) : |a| ≤ moserW a z := by
  have h : |a| = Real.sqrt (a ^ 2) := (Real.sqrt_sq_eq_abs a).symm
  rw [h]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z])

/-- `W` is 1-Lipschitz. -/
theorem abs_moserW_sub_le (s t : ℝ) : |moserW a s - moserW a t| ≤ |s - t| := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [moserW]
    have h1 : Real.sqrt (s ^ 2 + 0 ^ 2) = |s| := by
      rw [show s ^ 2 + (0:ℝ) ^ 2 = s ^ 2 by ring, Real.sqrt_sq_eq_abs]
    have h2 : Real.sqrt (t ^ 2 + 0 ^ 2) = |t| := by
      rw [show t ^ 2 + (0:ℝ) ^ 2 = t ^ 2 by ring, Real.sqrt_sq_eq_abs]
    rw [h1, h2]
    exact abs_abs_sub_abs_le_abs_sub s t
  · have hs := moserW_pos (a := a) ha s
    have ht := moserW_pos (a := a) ha t
    have hsum : 0 < moserW a s + moserW a t := by linarith
    have key : |moserW a s - moserW a t| * (moserW a s + moserW a t) = |s ^ 2 - t ^ 2| := by
      rw [← abs_of_pos hsum, ← abs_mul]
      congr 1
      have := sq_moserW (a := a) s
      have := sq_moserW (a := a) t
      nlinarith [sq_moserW (a := a) s, sq_moserW (a := a) t]
    have hfac : |s ^ 2 - t ^ 2| ≤ |s - t| * (moserW a s + moserW a t) := by
      have h : |s ^ 2 - t ^ 2| = |s - t| * |s + t| := by
        rw [← abs_mul]; congr 1; ring
      rw [h]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |s + t| ≤ |s| + |t| := abs_add_le _ _
        _ ≤ moserW a s + moserW a t := add_le_add (abs_le_moserW s) (abs_le_moserW t)
      
    nlinarith [abs_nonneg (moserW a s - moserW a t)]

/-- the derivative of `W`. -/
theorem hasDerivAt_moserW (ha : a ≠ 0) (z : ℝ) :
    HasDerivAt (moserW a) (z / moserW a z) z := by
  have hb : HasDerivAt (fun y : ℝ => y ^ 2 + a ^ 2) (2 * z) z := by
    have := (hasDerivAt_pow 2 z).add_const (a ^ 2)
    simpa using this
  have hne : (fun y : ℝ => y ^ 2 + a ^ 2) z ≠ 0 := by
    simp only
    positivity
  have := hb.sqrt hne
  have heq : 2 * z / (2 * Real.sqrt (z ^ 2 + a ^ 2)) = z / moserW a z := by
    rw [moserW]
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (z ^ 2 + a ^ 2)) with h | h
    · simp [← h]
    · field_simp
  rw [heq] at this
  exact this

/-- a positive power of `W` splits. -/
theorem moserW_rpow_add (ha : a ≠ 0) (z p q : ℝ) :
    moserW a z ^ (p + q) = moserW a z ^ p * moserW a z ^ q :=
  Real.rpow_add (moserW_pos ha z) p q

/-- the integrand `Φ = W^k` of the Moser iteration. -/
noncomputable def moserPhi (k a z : ℝ) : ℝ := moserW a z ^ k

/-- the first derivative of `Φ`. -/
noncomputable def moserPhi' (k a z : ℝ) : ℝ := k * moserW a z ^ (k - 2) * z

/-- the second derivative of `Φ`. -/
noncomputable def moserPhi'' (k a z : ℝ) : ℝ :=
  k * moserW a z ^ (k - 4) * ((k - 1) * z ^ 2 + a ^ 2)

theorem hasDerivAt_moserPhi (ha : a ≠ 0) (k z : ℝ) :
    HasDerivAt (moserPhi k a) (moserPhi' k a z) z := by
  have hW := moserW_pos (a := a) ha z
  have h := (hasDerivAt_moserW ha z).rpow_const (p := k) (Or.inl hW.ne')
  have heq : z / moserW a z * k * moserW a z ^ (k - 1) = moserPhi' k a z := by
    rw [moserPhi', show k - 1 = (k - 2) + 1 by ring, moserW_rpow_add ha, Real.rpow_one]
    field_simp
  rw [heq] at h
  exact h

theorem hasDerivAt_moserPhi' (ha : a ≠ 0) (k z : ℝ) :
    HasDerivAt (moserPhi' k a) (moserPhi'' k a z) z := by
  have hW := moserW_pos (a := a) ha z
  have hg : HasDerivAt (fun y => k * moserW a y ^ (k - 2))
      (k * (z / moserW a z * (k - 2) * moserW a z ^ (k - 2 - 1))) z :=
    ((hasDerivAt_moserW ha z).rpow_const (p := k - 2) (Or.inl hW.ne')).const_mul k
  have h := hg.mul (hasDerivAt_id z)
  have heq : k * (z / moserW a z * (k - 2) * moserW a z ^ (k - 2 - 1)) * id z
      + k * moserW a z ^ (k - 2) * 1 = moserPhi'' k a z := by
    have h1 : moserW a z ^ (k - 2 - 1) = moserW a z ^ (k - 4) * moserW a z := by
      rw [show k - 2 - 1 = (k - 4) + 1 by ring, moserW_rpow_add ha, Real.rpow_one]
    have h2 : moserW a z ^ (k - 2) = moserW a z ^ (k - 4) * moserW a z ^ 2 := by
      rw [show k - 2 = (k - 4) + 2 by ring, moserW_rpow_add ha]
      congr 1
      rw [show ((2:ℝ)) = ((2:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [moserPhi'', h1, h2, sq_moserW]
    simp only [id]
    field_simp
    ring
  rw [heq] at h
  exact h

/-- the two-sided bound `k W^{k-2} ≤ Φ'' ≤ k² W^{k-2}` for `k ≥ 2`. -/
theorem le_moserPhi'' (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) (z : ℝ) :
    k * moserW a z ^ (k - 2) ≤ moserPhi'' k a z := by
  have hW := moserW_pos (a := a) ha z
  have hpow : (0:ℝ) < moserW a z ^ (k - 4) := Real.rpow_pos_of_pos hW _
  have h2 : moserW a z ^ (k - 2) = moserW a z ^ (k - 4) * (z ^ 2 + a ^ 2) := by
    rw [show k - 2 = (k - 4) + 2 by ring, moserW_rpow_add ha, ← sq_moserW (a := a) z]
    congr 1
    rw [show ((2:ℝ)) = ((2:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [moserPhi'', h2]
  have hz : z ^ 2 + a ^ 2 ≤ (k - 1) * z ^ 2 + a ^ 2 := by nlinarith [sq_nonneg z]
  have hstep : moserW a z ^ (k - 4) * (z ^ 2 + a ^ 2)
      ≤ moserW a z ^ (k - 4) * ((k - 1) * z ^ 2 + a ^ 2) :=
    mul_le_mul_of_nonneg_left hz hpow.le
  calc k * (moserW a z ^ (k - 4) * (z ^ 2 + a ^ 2))
      ≤ k * (moserW a z ^ (k - 4) * ((k - 1) * z ^ 2 + a ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep (by linarith)
    _ = k * moserW a z ^ (k - 4) * ((k - 1) * z ^ 2 + a ^ 2) := by ring

theorem moserPhi''_le (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) (z : ℝ) :
    moserPhi'' k a z ≤ k ^ 2 * moserW a z ^ (k - 2) := by
  have hW := moserW_pos (a := a) ha z
  have hpow : (0:ℝ) < moserW a z ^ (k - 4) := Real.rpow_pos_of_pos hW _
  have h2 : moserW a z ^ (k - 2) = moserW a z ^ (k - 4) * (z ^ 2 + a ^ 2) := by
    rw [show k - 2 = (k - 4) + 2 by ring, moserW_rpow_add ha, ← sq_moserW (a := a) z]
    congr 1
    rw [show ((2:ℝ)) = ((2:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [moserPhi'', h2]
  have hz : (k - 1) * z ^ 2 + a ^ 2 ≤ k * (z ^ 2 + a ^ 2) := by nlinarith [sq_nonneg a]
  have hstep : moserW a z ^ (k - 4) * ((k - 1) * z ^ 2 + a ^ 2)
      ≤ moserW a z ^ (k - 4) * (k * (z ^ 2 + a ^ 2)) :=
    mul_le_mul_of_nonneg_left hz hpow.le
  calc k * moserW a z ^ (k - 4) * ((k - 1) * z ^ 2 + a ^ 2)
      = k * (moserW a z ^ (k - 4) * ((k - 1) * z ^ 2 + a ^ 2)) := by ring
    _ ≤ k * (moserW a z ^ (k - 4) * (k * (z ^ 2 + a ^ 2))) :=
        mul_le_mul_of_nonneg_left hstep (by linarith)
    _ = k ^ 2 * (moserW a z ^ (k - 4) * (z ^ 2 + a ^ 2)) := by ring

theorem moserPhi''_nonneg (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) (z : ℝ) :
    0 ≤ moserPhi'' k a z := by
  refine le_trans ?_ (le_moserPhi'' ha hk z)
  have := Real.rpow_pos_of_pos (moserW_pos (a := a) ha z) (k - 2)
  positivity

/-- a form of Bernoulli's inequality covering both small and large exponents: if `u` and the
product `p u` are at most `1/4` and `u` is nonnegative, then `(1-u)^p` is at least `3/4`. -/
theorem three_quarters_le_one_sub_rpow {u p : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 4)
    (hpu : p * u ≤ 1 / 4) : (3:ℝ) / 4 ≤ (1 - u) ^ p := by
  have h1 : (0:ℝ) < 1 - u := by linarith
  rcases le_total p 1 with h | h
  · have hmono : (1 - u) ^ (1:ℝ) ≤ (1 - u) ^ p :=
      Real.rpow_le_rpow_of_exponent_ge h1 (by linarith) h
    rw [Real.rpow_one] at hmono
    linarith
  · have hb := one_add_mul_self_le_rpow_one_add (s := -u) (by linarith) h
    have he : (1 : ℝ) + -u = 1 - u := by ring
    rw [he] at hb
    nlinarith

/-- `W` is continuous. -/
theorem continuous_moserW : Continuous (moserW a) :=
  Real.continuous_sqrt.comp (by fun_prop)

/-- the integrand of `Ψ` is continuous. -/
theorem continuous_moserPsiDeriv (ha : a ≠ 0) (k : ℝ) :
    Continuous fun t => moserW a t ^ ((k - 2) / 2) :=
  continuous_moserW.rpow_const fun x => Or.inl (moserW_pos ha x).ne'

/-- the Moser substitution `Ψ(z) = ∫₀^z W^{(k-2)/2}`. -/
noncomputable def moserPsi (k a z : ℝ) : ℝ := ∫ t in (0:ℝ)..z, moserW a t ^ ((k - 2) / 2)

theorem intervalIntegrable_moserPsiDeriv (ha : a ≠ 0) (k x y : ℝ) :
    IntervalIntegrable (fun t => moserW a t ^ ((k - 2) / 2)) MeasureTheory.volume x y :=
  (continuous_moserPsiDeriv ha k).intervalIntegrable x y

theorem hasDerivAt_moserPsi (ha : a ≠ 0) (k z : ℝ) :
    HasDerivAt (moserPsi k a) (moserW a z ^ ((k - 2) / 2)) z :=
  ((continuous_moserPsiDeriv ha k).integral_hasStrictDerivAt 0 z).hasDerivAt

theorem moserPsi_sub (ha : a ≠ 0) (k x y : ℝ) :
    moserPsi k a y - moserPsi k a x = ∫ t in x..y, moserW a t ^ ((k - 2) / 2) := by
  rw [moserPsi, moserPsi, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_moserPsiDeriv ha k 0 x) (intervalIntegrable_moserPsiDeriv ha k x y)]
  ring

theorem moserPsi_mono (ha : a ≠ 0) (k : ℝ) : Monotone (moserPsi k a) := by
  intro x y hxy
  have h := moserPsi_sub ha k x y
  have hnn : 0 ≤ ∫ t in x..y, moserW a t ^ ((k - 2) / 2) :=
    intervalIntegral.integral_nonneg hxy fun u _ => (Real.rpow_pos_of_pos (moserW_pos ha u) _).le
  linarith

/-- a lower bound for the increment of `Ψ` from a segment on which `W` is at least `m`. -/
theorem moserPsi_segment (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) {m x y c d : ℝ}
    (hc : x ≤ c) (hcd : c ≤ d) (hd : d ≤ y) (hm : 0 ≤ m)
    (hlow : ∀ t ∈ Set.Icc c d, m ≤ moserW a t) :
    (d - c) * m ^ ((k - 2) / 2) ≤ moserPsi k a y - moserPsi k a x := by
  have hp : 0 ≤ (k - 2) / 2 := by linarith
  have hint := intervalIntegrable_moserPsiDeriv ha k
  have hsplit : (∫ t in x..y, moserW a t ^ ((k - 2) / 2))
      = (∫ t in x..c, moserW a t ^ ((k - 2) / 2)) + (∫ t in c..d, moserW a t ^ ((k - 2) / 2))
        + ∫ t in d..y, moserW a t ^ ((k - 2) / 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint x c) (hint c d),
      intervalIntegral.integral_add_adjacent_intervals (hint x d) (hint d y)]
  have h1 : 0 ≤ ∫ t in x..c, moserW a t ^ ((k - 2) / 2) :=
    intervalIntegral.integral_nonneg hc fun u _ => (Real.rpow_pos_of_pos (moserW_pos ha u) _).le
  have h3 : 0 ≤ ∫ t in d..y, moserW a t ^ ((k - 2) / 2) :=
    intervalIntegral.integral_nonneg hd fun u _ => (Real.rpow_pos_of_pos (moserW_pos ha u) _).le
  have h2 : (d - c) * m ^ ((k - 2) / 2) ≤ ∫ t in c..d, moserW a t ^ ((k - 2) / 2) := by
    have hconst : (∫ _ in c..d, m ^ ((k - 2) / 2)) = (d - c) * m ^ ((k - 2) / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hcd intervalIntegrable_const (hint c d) ?_
    intro t ht
    exact Real.rpow_le_rpow hm (hlow t ht) hp
  rw [moserPsi_sub ha k x y, hsplit]
  linarith

/-- **the increment of `Ψ` is at least the length of the interval, divided by `8k`, times the
largest value of `W` on it raised to `(k-2)/2`.** This is the inequality the manuscript proves
by integrating over the segment of length `|y-x|/(4k)` next to the endpoint of maximal `W`. -/
theorem length_mul_rpow_le_moserPsi_sub (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) {x y : ℝ}
    (hxy : x ≤ y) :
    (y - x) / (8 * k) * max (moserW a x) (moserW a y) ^ ((k - 2) / 2)
      ≤ moserPsi k a y - moserPsi k a x := by
  have hk0 : (0:ℝ) < k := by linarith
  have hp : 0 ≤ (k - 2) / 2 := by linarith
  have hu0 : (0:ℝ) ≤ 1 / (2 * k) := by positivity
  have hu4 : 1 / (2 * k) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hMx : moserW a x ≤ max (moserW a x) (moserW a y) := le_max_left _ _
  have hMy : moserW a y ≤ max (moserW a x) (moserW a y) := le_max_right _ _
  have hM : 0 < max (moserW a x) (moserW a y) := lt_of_lt_of_le (moserW_pos ha x) hMx
  have hMp : 0 < max (moserW a x) (moserW a y) ^ ((k - 2) / 2) := Real.rpow_pos_of_pos hM _
  have hd0 : 0 ≤ (y - x) / (4 * k) := by
    apply div_nonneg (by linarith) (by linarith)
  have hyx2M : y - x ≤ 2 * max (moserW a x) (moserW a y) := by
    have h1 : |x| ≤ moserW a x := abs_le_moserW x
    have h2 : |y| ≤ moserW a y := abs_le_moserW y
    have h3 : -|x| ≤ x := neg_abs_le x
    have h4 : y ≤ |y| := le_abs_self y
    linarith
  have hdM : (y - x) / (4 * k) ≤ max (moserW a x) (moserW a y) / (2 * k) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hdyx : (y - x) / (4 * k) ≤ y - x := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  -- the value of `W` on the segment, to the power `(k-2)/2`
  have hb : (3:ℝ) / 4 ≤ (1 - 1 / (2 * k)) ^ ((k - 2) / 2) := by
    refine three_quarters_le_one_sub_rpow hu0 hu4 ?_
    rw [div_mul_div_comm, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hMul : max (moserW a x) (moserW a y) * (1 - 1 / (2 * k))
      ≤ max (moserW a x) (moserW a y) - (y - x) / (4 * k) := by
    have : max (moserW a x) (moserW a y) * (1 / (2 * k))
        = max (moserW a x) (moserW a y) / (2 * k) := by ring
    nlinarith
  have hmix : (max (moserW a x) (moserW a y) * (1 - 1 / (2 * k))) ^ ((k - 2) / 2)
      = max (moserW a x) (moserW a y) ^ ((k - 2) / 2) * (1 - 1 / (2 * k)) ^ ((k - 2) / 2) := by
    exact Real.mul_rpow hM.le (by linarith)
  have hkey : (3:ℝ) / 4 * max (moserW a x) (moserW a y) ^ ((k - 2) / 2)
      ≤ (max (moserW a x) (moserW a y) - (y - x) / (4 * k)) ^ ((k - 2) / 2) := by
    have hnn : (0:ℝ) ≤ max (moserW a x) (moserW a y) * (1 - 1 / (2 * k)) :=
      mul_nonneg hM.le (by linarith)
    have hle := Real.rpow_le_rpow (z := (k - 2) / 2) hnn hMul hp
    rw [hmix] at hle
    nlinarith [hMp, hb]
  have hmnn : 0 ≤ max (moserW a x) (moserW a y) - (y - x) / (4 * k) := by
    have : max (moserW a x) (moserW a y) / (2 * k) ≤ max (moserW a x) (moserW a y) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  -- the segment next to the endpoint where `W` is largest
  have hseg : (y - x) / (4 * k)
      * (max (moserW a x) (moserW a y) - (y - x) / (4 * k)) ^ ((k - 2) / 2)
      ≤ moserPsi k a y - moserPsi k a x := by
    rcases le_total (moserW a x) (moserW a y) with hle | hle
    · have hmax : max (moserW a x) (moserW a y) = moserW a y := max_eq_right hle
      have := moserPsi_segment (a := a) ha hk (m := max (moserW a x) (moserW a y)
          - (y - x) / (4 * k)) (x := x) (y := y) (c := y - (y - x) / (4 * k)) (d := y)
        (by linarith) (by linarith) le_rfl hmnn ?_
      · have hlen : y - (y - (y - x) / (4 * k)) = (y - x) / (4 * k) := by ring
        rw [hlen] at this
        exact this
      · intro t ht
        have h1 : |moserW a t - moserW a y| ≤ |t - y| := abs_moserW_sub_le t y
        have h2 : |t - y| ≤ (y - x) / (4 * k) := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
          linarith [ht.1]
        have h3 := abs_le.1 h1
        rw [hmax]
        linarith [h3.1]
    · have hmax : max (moserW a x) (moserW a y) = moserW a x := max_eq_left hle
      have := moserPsi_segment (a := a) ha hk (m := max (moserW a x) (moserW a y)
          - (y - x) / (4 * k)) (x := x) (y := y) (c := x) (d := x + (y - x) / (4 * k))
        le_rfl (by linarith) (by linarith) hmnn ?_
      · have hlen : x + (y - x) / (4 * k) - x = (y - x) / (4 * k) := by ring
        rw [hlen] at this
        exact this
      · intro t ht
        have h1 : |moserW a t - moserW a x| ≤ |t - x| := abs_moserW_sub_le t x
        have h2 : |t - x| ≤ (y - x) / (4 * k) := by
          rw [abs_of_nonneg (by linarith [ht.1])]
          linarith [ht.2]
        have h3 := abs_le.1 h1
        rw [hmax]
        linarith [h3.1]
  refine le_trans ?_ hseg
  have hstep : (y - x) / (8 * k) * max (moserW a x) (moserW a y) ^ ((k - 2) / 2)
      ≤ (y - x) / (4 * k) * ((3:ℝ) / 4 * max (moserW a x) (moserW a y) ^ ((k - 2) / 2)) := by
    have he : (y - x) / (4 * k) * ((3:ℝ) / 4 * max (moserW a x) (moserW a y) ^ ((k - 2) / 2))
        = (3 / 2) * ((y - x) / (8 * k) * max (moserW a x) (moserW a y) ^ ((k - 2) / 2)) := by
      field_simp
      ring
    rw [he]
    have : 0 ≤ (y - x) / (8 * k) * max (moserW a x) (moserW a y) ^ ((k - 2) / 2) := by
      apply mul_nonneg (div_nonneg (by linarith) (by linarith)) hMp.le
    linarith
  refine le_trans hstep ?_
  exact mul_le_mul_of_nonneg_left hkey hd0

/-- `W` increases with the absolute value of its argument. -/
theorem moserW_le_moserW {s t : ℝ} (h : |s| ≤ |t|) : moserW a s ≤ moserW a t := by
  refine Real.sqrt_le_sqrt ?_
  have hs : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  have ht : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  nlinarith [abs_nonneg s, abs_nonneg t]

theorem abs_le_max_of_mem_uIcc {t x y : ℝ} (h : t ∈ Set.uIcc x y) : |t| ≤ max |x| |y| := by
  have hx : -|x| ≤ x := neg_abs_le x
  have hy : -|y| ≤ y := neg_abs_le y
  have hx' : x ≤ |x| := le_abs_self x
  have hy' : y ≤ |y| := le_abs_self y
  have h1 : |x| ≤ max |x| |y| := le_max_left _ _
  have h2 : |y| ≤ max |x| |y| := le_max_right _ _
  rcases Set.mem_uIcc.1 h with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rw [abs_le] <;>
    constructor <;> linarith

/-- the largest value of `W` on an interval is attained at an endpoint. -/
theorem moserW_le_max_of_mem_uIcc {t x y : ℝ} (h : t ∈ Set.uIcc x y) :
    moserW a t ≤ max (moserW a x) (moserW a y) := by
  have hmax := abs_le_max_of_mem_uIcc h
  rcases le_total |x| |y| with hle | hle
  · rw [max_eq_right hle] at hmax
    exact le_trans (moserW_le_moserW hmax) (le_max_right _ _)
  · rw [max_eq_left hle] at hmax
    exact le_trans (moserW_le_moserW hmax) (le_max_left _ _)

theorem continuous_moserPhi'' (ha : a ≠ 0) (k : ℝ) : Continuous (moserPhi'' k a) := by
  have h : Continuous fun z : ℝ => moserW a z ^ (k - 4) :=
    continuous_moserW.rpow_const fun x => Or.inl (moserW_pos ha x).ne'
  exact (continuous_const.mul h).mul (by fun_prop)

theorem integral_moserPhi'' (ha : a ≠ 0) (k x y : ℝ) :
    (∫ t in x..y, moserPhi'' k a t) = moserPhi' k a y - moserPhi' k a x :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_moserPhi' ha k t)
    ((continuous_moserPhi'' ha k).intervalIntegrable x y)

private theorem abs_moserPhi'_sub_le_aux (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) {x y : ℝ}
    (hxy : x ≤ y) :
    moserPhi' k a y - moserPhi' k a x
      ≤ k ^ 2 * max (moserW a x) (moserW a y) ^ ((k - 2) / 2)
        * (moserPsi k a y - moserPsi k a x) := by
  have hp : 0 ≤ (k - 2) / 2 := by linarith
  have hbound : ∀ t ∈ Set.Icc x y, moserPhi'' k a t
      ≤ k ^ 2 * max (moserW a x) (moserW a y) ^ ((k - 2) / 2) * moserW a t ^ ((k - 2) / 2) := by
    intro t ht
    have hle : moserW a t ≤ max (moserW a x) (moserW a y) :=
      moserW_le_max_of_mem_uIcc (Set.mem_uIcc_of_le ht.1 ht.2)
    have hsplit : moserW a t ^ (k - 2)
        = moserW a t ^ ((k - 2) / 2) * moserW a t ^ ((k - 2) / 2) := by
      rw [← moserW_rpow_add ha]
      congr 1
      ring
    have hmono : moserW a t ^ ((k - 2) / 2)
        ≤ max (moserW a x) (moserW a y) ^ ((k - 2) / 2) :=
      Real.rpow_le_rpow (moserW_nonneg t) hle hp
    have hnn : (0:ℝ) ≤ moserW a t ^ ((k - 2) / 2) := (Real.rpow_pos_of_pos (moserW_pos ha t) _).le
    have hle2 := moserPhi''_le ha hk t
    rw [hsplit] at hle2
    have hc : (0:ℝ) ≤ k ^ 2 * moserW a t ^ ((k - 2) / 2) := mul_nonneg (by positivity) hnn
    have hstep := mul_le_mul_of_nonneg_left hmono hc
    calc moserPhi'' k a t
        ≤ k ^ 2 * (moserW a t ^ ((k - 2) / 2) * moserW a t ^ ((k - 2) / 2)) := hle2
      _ = k ^ 2 * moserW a t ^ ((k - 2) / 2) * moserW a t ^ ((k - 2) / 2) := by ring
      _ ≤ k ^ 2 * moserW a t ^ ((k - 2) / 2)
            * max (moserW a x) (moserW a y) ^ ((k - 2) / 2) := hstep
      _ = k ^ 2 * max (moserW a x) (moserW a y) ^ ((k - 2) / 2)
            * moserW a t ^ ((k - 2) / 2) := by ring
  have hint : (∫ t in x..y, moserPhi'' k a t)
      ≤ ∫ t in x..y, k ^ 2 * max (moserW a x) (moserW a y) ^ ((k - 2) / 2)
          * moserW a t ^ ((k - 2) / 2) :=
    intervalIntegral.integral_mono_on hxy
      ((continuous_moserPhi'' ha k).intervalIntegrable x y)
      (((continuous_moserPsiDeriv ha k).const_smul
        (k ^ 2 * max (moserW a x) (moserW a y) ^ ((k - 2) / 2))).intervalIntegrable x y)
      hbound
  rw [integral_moserPhi'' ha k x y, intervalIntegral.integral_const_mul,
    ← moserPsi_sub ha k x y] at hint
  exact hint

/-- **the modulus of continuity of `Φ'` in the `Ψ` variable**: the first difference inequality
of the manuscript. -/
theorem abs_moserPhi'_sub_le (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) (x y : ℝ) :
    |moserPhi' k a y - moserPhi' k a x|
      ≤ k ^ 2 * max (moserW a x) (moserW a y) ^ ((k - 2) / 2)
        * |moserPsi k a y - moserPsi k a x| := by
  rcases le_total x y with hxy | hxy
  · have h1 := abs_moserPhi'_sub_le_aux ha hk hxy
    have h2 := moserPsi_mono ha k hxy
    have h3 : 0 ≤ moserPhi' k a y - moserPhi' k a x := by
      have := integral_moserPhi'' ha k x y
      have hnn : 0 ≤ ∫ t in x..y, moserPhi'' k a t :=
        intervalIntegral.integral_nonneg hxy fun u _ => moserPhi''_nonneg ha hk u
      linarith
    rw [abs_of_nonneg h3, abs_of_nonneg (by linarith : (0:ℝ) ≤ moserPsi k a y - moserPsi k a x)]
    exact h1
  · have h1 := abs_moserPhi'_sub_le_aux ha hk hxy
    have h2 := moserPsi_mono ha k hxy
    have h3 : 0 ≤ moserPhi' k a x - moserPhi' k a y := by
      have := integral_moserPhi'' ha k y x
      have hnn : 0 ≤ ∫ t in y..x, moserPhi'' k a t :=
        intervalIntegral.integral_nonneg hxy fun u _ => moserPhi''_nonneg ha hk u
      linarith
    rw [abs_sub_comm (moserPhi' k a y), abs_sub_comm (moserPsi k a y),
      abs_of_nonneg h3, abs_of_nonneg (by linarith : (0:ℝ) ≤ moserPsi k a x - moserPsi k a y),
      max_comm]
    exact h1

/-- the symmetric form of the lower bound for the increment of `Ψ`. -/
theorem length_mul_rpow_le_abs_moserPsi_sub (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) (x y : ℝ) :
    |y - x| / (8 * k) * max (moserW a x) (moserW a y) ^ ((k - 2) / 2)
      ≤ |moserPsi k a y - moserPsi k a x| := by
  rcases le_total x y with h | h
  · have h1 : |y - x| = y - x := abs_of_nonneg (by linarith)
    have h2 : |moserPsi k a y - moserPsi k a x| = moserPsi k a y - moserPsi k a x :=
      abs_of_nonneg (by linarith [moserPsi_mono ha k h])
    rw [h1, h2]
    exact length_mul_rpow_le_moserPsi_sub ha hk h
  · have h1 : |y - x| = x - y := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    have h2 : |moserPsi k a y - moserPsi k a x| = moserPsi k a x - moserPsi k a y := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (by linarith [moserPsi_mono ha k h])
    rw [h1, h2, max_comm]
    exact length_mul_rpow_le_moserPsi_sub ha hk h

/-- the increment of `Ψ` over a subinterval is no larger than over the whole interval. -/
theorem abs_moserPsi_sub_le_of_mem_uIcc (ha : a ≠ 0) (k : ℝ) {t x y : ℝ}
    (ht : t ∈ Set.uIcc x y) :
    |moserPsi k a t - moserPsi k a x| ≤ |moserPsi k a y - moserPsi k a x| := by
  rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 := moserPsi_mono ha k h1
    have e2 := moserPsi_mono ha k h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have e1 := moserPsi_mono ha k h1
    have e2 := moserPsi_mono ha k h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

theorem continuous_moserPhi' (ha : a ≠ 0) (k : ℝ) : Continuous (moserPhi' k a) := by
  have h : Continuous fun z : ℝ => moserW a z ^ (k - 2) :=
    continuous_moserW.rpow_const fun x => Or.inl (moserW_pos ha x).ne'
  exact (continuous_const.mul h).mul continuous_id

theorem integral_moserPhi' (ha : a ≠ 0) (k x y : ℝ) :
    (∫ t in x..y, moserPhi' k a t) = moserPhi k a y - moserPhi k a x :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_moserPhi ha k t)
    ((continuous_moserPhi' ha k).intervalIntegrable x y)

/-- **the upper difference inequality**: the second-order Taylor error of `Φ` at `x` is at most
`8k³` times the square of the increment of `Ψ`. -/
theorem moserTaylor_le (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) (x y : ℝ) :
    moserPhi k a y - moserPhi k a x - moserPhi' k a x * (y - x)
      ≤ 8 * k ^ 3 * (moserPsi k a y - moserPsi k a x) ^ 2 := by
  have hk0 : (0:ℝ) < k := by linarith
  have hp : 0 ≤ (k - 2) / 2 := by linarith
  have hMx : moserW a x ≤ max (moserW a x) (moserW a y) := le_max_left _ _
  have hM : 0 < max (moserW a x) (moserW a y) := lt_of_lt_of_le (moserW_pos ha x) hMx
  have hMp : 0 < max (moserW a x) (moserW a y) ^ ((k - 2) / 2) := Real.rpow_pos_of_pos hM _
  -- the Taylor error as an integral
  have hrepr : moserPhi k a y - moserPhi k a x - moserPhi' k a x * (y - x)
      = ∫ t in x..y, (moserPhi' k a t - moserPhi' k a x) := by
    rw [intervalIntegral.integral_sub ((continuous_moserPhi' ha k).intervalIntegrable x y)
        intervalIntegrable_const, integral_moserPhi' ha k x y,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  -- a uniform bound for the integrand
  have hbd : ∀ t ∈ Set.uIoc x y, ‖moserPhi' k a t - moserPhi' k a x‖
      ≤ k ^ 2 * max (moserW a x) (moserW a y) ^ ((k - 2) / 2)
        * |moserPsi k a y - moserPsi k a x| := by
    intro t ht
    have htI : t ∈ Set.uIcc x y := Set.uIoc_subset_uIcc ht
    have h1 := abs_moserPhi'_sub_le ha hk x t
    have h2 : max (moserW a x) (moserW a t) ≤ max (moserW a x) (moserW a y) :=
      max_le hMx (moserW_le_max_of_mem_uIcc htI)
    have h3 : max (moserW a x) (moserW a t) ^ ((k - 2) / 2)
        ≤ max (moserW a x) (moserW a y) ^ ((k - 2) / 2) :=
      Real.rpow_le_rpow (le_of_lt (lt_of_lt_of_le (moserW_pos ha x) (le_max_left _ _))) h2 hp
    have h4 := abs_moserPsi_sub_le_of_mem_uIcc ha k htI
    have h5 : (0:ℝ) ≤ |moserPsi k a t - moserPsi k a x| := abs_nonneg _
    have h6 : (0:ℝ) ≤ k ^ 2 := by positivity
    rw [Real.norm_eq_abs]
    calc |moserPhi' k a t - moserPhi' k a x|
        ≤ k ^ 2 * max (moserW a x) (moserW a t) ^ ((k - 2) / 2)
            * |moserPsi k a t - moserPsi k a x| := h1
      _ ≤ k ^ 2 * max (moserW a x) (moserW a y) ^ ((k - 2) / 2)
            * |moserPsi k a y - moserPsi k a x| := by
            refine mul_le_mul (by nlinarith) h4 h5 (by positivity)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [← hrepr, Real.norm_eq_abs] at hnorm
  -- the segment bound turns the length into another increment of `Ψ`
  have hseg := length_mul_rpow_le_abs_moserPsi_sub ha hk x y
  have hlen : |y - x| * max (moserW a x) (moserW a y) ^ ((k - 2) / 2)
      ≤ 8 * k * |moserPsi k a y - moserPsi k a x| := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0:ℝ) < 8 * k)] at hseg
    linarith [hseg]
  have habs := le_trans (le_abs_self _) hnorm
  have hfin : k ^ 2 * max (moserW a x) (moserW a y) ^ ((k - 2) / 2)
        * |moserPsi k a y - moserPsi k a x| * |y - x|
      ≤ 8 * k ^ 3 * (moserPsi k a y - moserPsi k a x) ^ 2 := by
    have h7 : (0:ℝ) ≤ k ^ 2 * |moserPsi k a y - moserPsi k a x| := by positivity
    have h8 := mul_le_mul_of_nonneg_left hlen h7
    have hsq : |moserPsi k a y - moserPsi k a x| * |moserPsi k a y - moserPsi k a x|
        = (moserPsi k a y - moserPsi k a x) ^ 2 := by
      rw [abs_mul_abs_self]; ring
    calc k ^ 2 * max (moserW a x) (moserW a y) ^ ((k - 2) / 2)
          * |moserPsi k a y - moserPsi k a x| * |y - x|
        = k ^ 2 * |moserPsi k a y - moserPsi k a x|
            * (|y - x| * max (moserW a x) (moserW a y) ^ ((k - 2) / 2)) := by ring
      _ ≤ k ^ 2 * |moserPsi k a y - moserPsi k a x|
            * (8 * k * |moserPsi k a y - moserPsi k a x|) := h8
      _ = 8 * k ^ 3 * (|moserPsi k a y - moserPsi k a x|
            * |moserPsi k a y - moserPsi k a x|) := by ring
      _ = 8 * k ^ 3 * (moserPsi k a y - moserPsi k a x) ^ 2 := by rw [hsq]
  linarith [habs, hfin]

theorem hasDerivAt_moserWpow (ha : a ≠ 0) (k z : ℝ) :
    HasDerivAt (fun w => moserW a w ^ (k / 2)) (k / 2 * moserW a z ^ (k / 2 - 2) * z) z := by
  have hW := moserW_pos (a := a) ha z
  have h := (hasDerivAt_moserW ha z).rpow_const (p := k / 2) (Or.inl hW.ne')
  have heq : z / moserW a z * (k / 2) * moserW a z ^ (k / 2 - 1)
      = k / 2 * moserW a z ^ (k / 2 - 2) * z := by
    rw [show k / 2 - 1 = (k / 2 - 2) + 1 by ring, moserW_rpow_add ha, Real.rpow_one]
    field_simp
  rw [heq] at h
  exact h

theorem continuous_moserWpowDeriv (ha : a ≠ 0) (k : ℝ) :
    Continuous fun z : ℝ => k / 2 * moserW a z ^ (k / 2 - 2) * z := by
  have h : Continuous fun z : ℝ => moserW a z ^ (k / 2 - 2) :=
    continuous_moserW.rpow_const fun x => Or.inl (moserW_pos ha x).ne'
  exact (continuous_const.mul h).mul continuous_id

theorem abs_moserWpowDeriv_le (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) (z : ℝ) :
    |k / 2 * moserW a z ^ (k / 2 - 2) * z| ≤ k / 2 * moserW a z ^ ((k - 2) / 2) := by
  have hW := moserW_pos (a := a) ha z
  have hpow : (0:ℝ) < moserW a z ^ (k / 2 - 2) := Real.rpow_pos_of_pos hW _
  have hc : (0:ℝ) ≤ k / 2 * moserW a z ^ (k / 2 - 2) := mul_nonneg (by linarith) hpow.le
  have hsplit : moserW a z ^ ((k - 2) / 2) = moserW a z ^ (k / 2 - 2) * moserW a z := by
    rw [show (k - 2) / 2 = (k / 2 - 2) + 1 by ring, moserW_rpow_add ha, Real.rpow_one]
  rw [abs_mul, abs_of_nonneg hc, hsplit]
  calc k / 2 * moserW a z ^ (k / 2 - 2) * |z|
      ≤ k / 2 * moserW a z ^ (k / 2 - 2) * moserW a z :=
        mul_le_mul_of_nonneg_left (abs_le_moserW z) hc
    _ = k / 2 * (moserW a z ^ (k / 2 - 2) * moserW a z) := by ring

private theorem abs_moserWpow_sub_le_aux (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) {x y : ℝ}
    (hxy : x ≤ y) :
    |moserW a y ^ (k / 2) - moserW a x ^ (k / 2)|
      ≤ k / 2 * (moserPsi k a y - moserPsi k a x) := by
  have hrepr : (∫ t in x..y, k / 2 * moserW a t ^ (k / 2 - 2) * t)
      = moserW a y ^ (k / 2) - moserW a x ^ (k / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_moserWpow ha k t)
      ((continuous_moserWpowDeriv ha k).intervalIntegrable x y)
  rw [← hrepr]
  refine le_trans (intervalIntegral.abs_integral_le_integral_abs hxy) ?_
  have hmono : (∫ t in x..y, |k / 2 * moserW a t ^ (k / 2 - 2) * t|)
      ≤ ∫ t in x..y, k / 2 * moserW a t ^ ((k - 2) / 2) :=
    intervalIntegral.integral_mono_on hxy
      ((continuous_moserWpowDeriv ha k).abs.intervalIntegrable x y)
      (((continuous_moserPsiDeriv ha k).const_smul (k / 2)).intervalIntegrable x y)
      (fun t _ => abs_moserWpowDeriv_le ha hk t)
  rw [intervalIntegral.integral_const_mul, ← moserPsi_sub ha k x y] at hmono
  exact hmono

/-- **the second difference inequality**: the increment of `W^{k/2}` is at most `k/2` times the
increment of `Ψ`. -/
theorem abs_moserWpow_sub_le (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) (x y : ℝ) :
    |moserW a y ^ (k / 2) - moserW a x ^ (k / 2)|
      ≤ k / 2 * |moserPsi k a y - moserPsi k a x| := by
  rcases le_total x y with h | h
  · have h2 : |moserPsi k a y - moserPsi k a x| = moserPsi k a y - moserPsi k a x :=
      abs_of_nonneg (by linarith [moserPsi_mono ha k h])
    rw [h2]
    exact abs_moserWpow_sub_le_aux ha hk h
  · have h2 : |moserPsi k a y - moserPsi k a x| = moserPsi k a x - moserPsi k a y := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (by linarith [moserPsi_mono ha k h])
    rw [h2, abs_sub_comm]
    exact abs_moserWpow_sub_le_aux ha hk h

end OrientedLines
