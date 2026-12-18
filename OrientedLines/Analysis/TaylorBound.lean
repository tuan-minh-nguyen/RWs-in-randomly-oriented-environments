module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A two-sided Taylor bound

The replacement argument of Proposition 3.1 rests on the elementary estimate `(ibp)`, whose
proof expands a function of a bounded symmetric variable to third order about the origin.
Mathlib's Taylor bounds expand about the left endpoint of an interval, so this module proves
the bound about an interior point, on `[-1,1]`, asking for the derivatives only there, by three applications of the mean value
inequality with a variable boundary.

The ladder is the usual one: a function vanishing at the origin whose derivative is at most
`A |x|^n` is itself at most `A |x|^(n+1) / (n+1)`, and applying this to the successive
Taylor errors of `f₂`, `f₁` and `f` turns a bound on the third derivative into one on the
cubic error.

## Main results

* `OrientedLines.abs_le_of_abs_deriv_le_pow`: one rung of the ladder.
* `OrientedLines.abs_sub_taylor_one_le`: the linear error of the first derivative.
* `OrientedLines.abs_sub_taylor_le`: the cubic error of the function itself.
-/

public section

open Set

namespace OrientedLines

/-- one rung of the ladder: a function vanishing at the origin whose derivative is at most
`A |x|^n` on `[-1,1]` is there at most `A |x|^(n+1) / (n+1)`. -/
theorem abs_le_of_abs_deriv_le_pow {g g' : ℝ → ℝ} {A : ℝ} {n : ℕ}
    (hg : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt g (g' x) x) (hg0 : g 0 = 0)
    (hbd : ∀ x ∈ Icc (-1:ℝ) 1, |g' x| ≤ A * |x| ^ n) :
    ∀ x ∈ Icc (-1:ℝ) 1, |g x| ≤ A * |x| ^ (n + 1) / (n + 1) := by
  have hn1 : (0:ℝ) < n + 1 := by positivity
  -- the comparison function and its derivative
  set B : ℝ → ℝ := fun y => A * y ^ (n + 1) / (n + 1) with hB
  have hB' : ∀ y : ℝ, HasDerivAt B (A * y ^ n) y := by
    intro y
    have h : HasDerivAt (fun y : ℝ => y ^ (n + 1)) (((n : ℝ) + 1) * y ^ n) y := by
      have := hasDerivAt_pow (n + 1) y
      simpa using this
    have h2 := (h.const_mul A).div_const ((n : ℝ) + 1)
    have heq : A * (((n : ℝ) + 1) * y ^ n) / ((n : ℝ) + 1) = A * y ^ n := by
      field_simp
    rw [heq] at h2
    exact h2
  -- the statement on the right half, for any `g` satisfying the hypotheses there
  have key : ∀ (h h' : ℝ → ℝ), (∀ x ∈ Icc (0:ℝ) 1, HasDerivAt h (h' x) x) → h 0 = 0 →
      (∀ x ∈ Icc (0:ℝ) 1, |h' x| ≤ A * x ^ n) →
      ∀ x ∈ Icc (0:ℝ) 1, |h x| ≤ A * x ^ (n + 1) / (n + 1) := by
    intro h h' hh hh0 hhbd x hx
    have hcont : ContinuousOn h (Icc (0:ℝ) 1) :=
      fun y hy => ((hh y hy).differentiableAt.continuousAt).continuousWithinAt
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := h) (f' := h')
      (a := 0) (b := 1) hcont
      (fun y hy => (hh y ⟨hy.1, hy.2.le⟩).hasDerivWithinAt)
      (B := B) (B' := fun y => A * y ^ n)
      (by simp [hB, hh0]) (fun y => hB' y)
      (fun y hy => by simpa using hhbd y ⟨hy.1, hy.2.le⟩) hx
    simpa [hB] using this
  intro x hx
  rcases le_or_gt 0 x with hx0 | hx0
  · have hbd' : ∀ y ∈ Icc (0:ℝ) 1, |g' y| ≤ A * y ^ n := by
      intro y hy
      have := hbd y ⟨by linarith [hy.1], hy.2⟩
      rwa [abs_of_nonneg hy.1] at this
    have := key g g' (fun y hy => hg y ⟨by linarith [hy.1], hy.2⟩) hg0 hbd' x ⟨hx0, hx.2⟩
    rwa [abs_of_nonneg hx0]
  · -- reflect
    have hh : ∀ y ∈ Icc (0:ℝ) 1, HasDerivAt (fun y => g (-y)) (-g' (-y)) y := by
      intro y hy
      have := (hg (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).comp y (hasDerivAt_neg y)
      simpa [Function.comp_def, mul_comm] using this
    have hbd' : ∀ y ∈ Icc (0:ℝ) 1, |(-g' (-y))| ≤ A * y ^ n := by
      intro y hy
      have := hbd (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [abs_neg]
      rwa [abs_neg, abs_of_nonneg hy.1] at this
    have := key (fun y => g (-y)) (fun y => -g' (-y)) hh (by simpa using hg0) hbd' (-x)
      ⟨by linarith, by linarith [hx.1]⟩
    simpa [abs_of_neg hx0, abs_of_nonpos hx0.le] using this

variable {f f₁ f₂ f₃ : ℝ → ℝ} {M : ℝ}

/-- the linear Taylor error of the first derivative is at most `M x² / 2`. -/
theorem abs_sub_taylor_one_le (h2 : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt f₁ (f₂ x) x)
    (h3 : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt f₂ (f₃ x) x)
    (hM : ∀ x ∈ Icc (-1:ℝ) 1, |f₃ x| ≤ M) :
    ∀ x ∈ Icc (-1:ℝ) 1, |f₁ x - (f₁ 0 + f₂ 0 * x)| ≤ M * x ^ 2 / 2 := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (by norm_num))
  -- the constant error of the second derivative
  have step2 : ∀ x ∈ Icc (-1:ℝ) 1, |f₂ x - f₂ 0| ≤ M * |x| := by
    intro x hx
    have := abs_le_of_abs_deriv_le_pow (n := 0) (A := M)
      (g := fun x => f₂ x - f₂ 0) (g' := f₃)
      (fun x hx => (h3 x hx).sub_const _) (sub_self _)
      (fun x hx => by rw [pow_zero, mul_one]; exact hM x hx) x hx
    simpa using this
  -- the linear error of the first derivative
  have step1 := abs_le_of_abs_deriv_le_pow (n := 1) (A := M)
      (g := fun x => f₁ x - (f₁ 0 + f₂ 0 * x)) (g' := fun x => f₂ x - f₂ 0)
      (fun x hx => by
        have hq : HasDerivAt (fun x : ℝ => f₁ 0 + f₂ 0 * x) (f₂ 0) x := by
          have := ((hasDerivAt_id x).const_mul (f₂ 0)).const_add (f₁ 0)
          simpa using this
        exact (h2 x hx).sub hq)
      (by simp) (fun x hx => by simpa using step2 x hx)
  intro x hx
  have h := step1 x hx
  have hx2 : |x| ^ (1 + 1) = x ^ 2 := by
    rw [show (1:ℕ) + 1 = 2 from rfl, ← abs_pow, abs_of_nonneg (sq_nonneg x)]
  rw [hx2, show ((1:ℕ):ℝ) + 1 = 2 by norm_num] at h
  exact h

/-- **the two-sided Taylor bound**: the cubic error of a function with three derivatives,
the third at most `M` on `[-1,1]`, is at most `M |x|³ / 6` there. -/
theorem abs_sub_taylor_le (h1 : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt f (f₁ x) x)
    (h2 : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt f₁ (f₂ x) x)
    (h3 : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt f₂ (f₃ x) x)
    (hM : ∀ x ∈ Icc (-1:ℝ) 1, |f₃ x| ≤ M) :
    ∀ x ∈ Icc (-1:ℝ) 1, |f x - (f 0 + f₁ 0 * x + f₂ 0 * x ^ 2 / 2)| ≤ M * |x| ^ 3 / 6 := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (by norm_num))
  have step1 := abs_sub_taylor_one_le (f₁ := f₁) h2 h3 hM
  have step0 := abs_le_of_abs_deriv_le_pow (n := 2) (A := M / 2)
      (g := fun x => f x - (f 0 + f₁ 0 * x + f₂ 0 * x ^ 2 / 2))
      (g' := fun x => f₁ x - (f₁ 0 + f₂ 0 * x))
      (fun x hx => by
        have hq : HasDerivAt (fun x : ℝ => f 0 + f₁ 0 * x + f₂ 0 * x ^ 2 / 2)
            (f₁ 0 + f₂ 0 * x) x := by
          have ha : HasDerivAt (fun x : ℝ => f 0 + f₁ 0 * x) (f₁ 0) x := by
            have := ((hasDerivAt_id x).const_mul (f₁ 0)).const_add (f 0)
            simpa using this
          have hb : HasDerivAt (fun x : ℝ => f₂ 0 * x ^ 2 / 2) (f₂ 0 * x) x := by
            have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
              have := hasDerivAt_pow 2 x
              simpa using this
            have h2' := (hp.const_mul (f₂ 0)).div_const (2:ℝ)
            have heq : f₂ 0 * (2 * x) / 2 = f₂ 0 * x := by ring
            rw [heq] at h2'
            exact h2'
          exact ha.add hb
        exact (h1 x hx).sub hq)
      (by simp)
      (fun x hx => by
        have := step1 x hx
        rw [show x ^ 2 = |x| ^ 2 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at this
        calc |f₁ x - (f₁ 0 + f₂ 0 * x)| ≤ M * |x| ^ 2 / 2 := this
          _ = M / 2 * |x| ^ 2 := by ring)
  intro x hx
  have h := step0 x hx
  have heq : M / 2 * |x| ^ (2 + 1) / ((2:ℕ) + 1) = M * |x| ^ 3 / 6 := by
    push_cast
    ring
  rwa [heq] at h

end OrientedLines
