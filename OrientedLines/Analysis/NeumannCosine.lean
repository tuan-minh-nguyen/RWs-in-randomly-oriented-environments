module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring

/-!
# The cosine eigenfunctions of the discrete Neumann Laplacian

Step 1 of Proposition `contract` solves a weighted Neumann equation on a rectangle and records
its spectrum:

> Its product cosine eigenvalues are `4 s̄^{-1} ∑_i σ̄_ii sin²(π n_i / (2 R_i))`.

This module proves the one-dimensional statement those products are built from. The eigenfunction
is the half-shifted cosine `φ_n(k) = cos(π n (k + ½) / N)`, whose half-integer shift is exactly
what makes the Neumann condition hold at both ends with no condition on `n`: at the left end the
cosine is even about `-½`, and at the right end it is even about `N - ½` because the shift there
is an integer multiple of `π`. On the interior the product-to-sum formula gives the eigenvalue,
and `1 - cos θ = 2 sin²(θ/2)` puts it in the manuscript's form.

Taking products over the coordinates and weighting each by `σ̄_ii` gives the displayed
eigenvalues, which is the second half of this module.

## Main results

* `OrientedLines.neumannCos_pred_add_succ`: the three-point recursion.
* `OrientedLines.neumannCos_neg_one` and `OrientedLines.neumannCos_end`: the Neumann conditions
  at the two ends.
* `OrientedLines.neumannLap_neumannCos`: the eigenvalue `4 sin²(π n / (2N))`.
* `OrientedLines.neumannLap₃_cosProd`: the weighted sum of the three directional Laplacians
  multiplies the product eigenfunction by `∑ᵢ wᵢ · 4 sin²(π nᵢ / (2Nᵢ))`, which is the
  manuscript's display once `wᵢ = σ̄ᵢᵢ / s̄`.
-/

@[expose] public section

namespace OrientedLines

open Real

/-- the half-shifted cosine `φ_n(k) = cos(π n (k + ½) / N)` -/
noncomputable def neumannCos (N n : ℕ) (k : ℤ) : ℝ :=
  Real.cos (π * n * ((k : ℝ) + 1 / 2) / N)

theorem one_sub_cos (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul' (x / 2)
  rw [show 2 * (x / 2) = x from by ring] at h
  nlinarith [Real.sin_sq_add_cos_sq (x / 2)]

/-- **the three-point recursion**: the two neighbours of a site add up to twice the site, scaled
by `cos(π n / N)`. This is the product-to-sum formula. -/
theorem neumannCos_pred_add_succ (N n : ℕ) (k : ℤ) :
    neumannCos N n (k - 1) + neumannCos N n (k + 1)
      = 2 * Real.cos (π * n / N) * neumannCos N n k := by
  rcases eq_or_ne (N : ℝ) 0 with hN | hN
  · rw [neumannCos, neumannCos, neumannCos, hN]
    norm_num
  have hbase : π * n * ((k : ℝ) + 1 / 2) / N = π * n * ((k : ℝ) + 1 / 2) / N := rfl
  have hprev : π * n * (((k - 1 : ℤ) : ℝ) + 1 / 2) / N
      = π * n * ((k : ℝ) + 1 / 2) / N - π * n / N := by
    push_cast
    field_simp
    ring
  have hnext : π * n * (((k + 1 : ℤ) : ℝ) + 1 / 2) / N
      = π * n * ((k : ℝ) + 1 / 2) / N + π * n / N := by
    push_cast
    field_simp
    ring
  rw [neumannCos, neumannCos, neumannCos, hprev, hnext, Real.cos_sub, Real.cos_add, hbase]
  ring

/-- **the Neumann condition at the left end**: the eigenfunction is even about `-½`. -/
theorem neumannCos_neg_one (N n : ℕ) : neumannCos N n (-1) = neumannCos N n 0 := by
  rw [neumannCos, neumannCos]
  push_cast
  rw [show π * n * (-1 + 1 / 2) / N = -(π * n * ((0:ℝ) + 1 / 2) / N) from by ring,
    Real.cos_neg]

/-- **the Neumann condition at the right end**: the eigenfunction is even about `N - ½`, because
the shift between the two ends is an integer multiple of `π`. -/
theorem neumannCos_end (N n : ℕ) :
    neumannCos N n (N : ℤ) = neumannCos N n ((N : ℤ) - 1) := by
  rcases eq_or_ne (N : ℝ) 0 with hN | hN
  · rw [neumannCos, neumannCos, hN]
    simp
  have hsplit : ∀ t : ℝ, π * n * (t + 1 / 2) / N
      = (n : ℝ) * π + π * n * (t + 1 / 2 - N) / N := by
    intro t
    field_simp
    ring
  rw [neumannCos, neumannCos, hsplit, hsplit, Real.cos_add, Real.cos_add,
    Real.sin_nat_mul_pi]
  push_cast
  rw [show π * n * ((N : ℝ) + 1 / 2 - N) / N = π * n * (1 / 2) / N from by ring,
    show π * n * ((N : ℝ) - 1 + 1 / 2 - N) / N = -(π * n * (1 / 2) / N) from by ring,
    Real.cos_neg]
  ring

/-- the discrete Neumann Laplacian at an interior site -/
noncomputable def neumannLap (f : ℤ → ℝ) (k : ℤ) : ℝ := 2 * f k - f (k - 1) - f (k + 1)

/-- **the eigenvalue**: `4 sin²(π n / (2N))`, as the manuscript records. -/
theorem neumannLap_neumannCos (N n : ℕ) (k : ℤ) :
    neumannLap (neumannCos N n) k
      = 4 * Real.sin (π * n / (2 * N)) ^ 2 * neumannCos N n k := by
  have hrec := neumannCos_pred_add_succ N n k
  have h2 : (1 : ℝ) - Real.cos (π * n / N) = 2 * Real.sin (π * n / N / 2) ^ 2 :=
    one_sub_cos _
  rw [show π * (n : ℝ) / N / 2 = π * n / (2 * N) from by ring] at h2
  calc neumannLap (neumannCos N n) k
      = 2 * neumannCos N n k - (neumannCos N n (k - 1) + neumannCos N n (k + 1)) := by
        rw [neumannLap]; ring
    _ = 2 * neumannCos N n k - 2 * Real.cos (π * n / N) * neumannCos N n k := by rw [hrec]
    _ = (2 * (1 - Real.cos (π * n / N))) * neumannCos N n k := by ring
    _ = (2 * (2 * Real.sin (π * n / (2 * N)) ^ 2)) * neumannCos N n k := by rw [h2]
    _ = 4 * Real.sin (π * n / (2 * N)) ^ 2 * neumannCos N n k := by ring

/-! ### The product eigenfunctions -/

/-- the product of three half-shifted cosines, one in each coordinate -/
noncomputable def cosProd (N₁ N₂ N₃ n₁ n₂ n₃ : ℕ) (k₁ k₂ k₃ : ℤ) : ℝ :=
  neumannCos N₁ n₁ k₁ * neumannCos N₂ n₂ k₂ * neumannCos N₃ n₃ k₃

/-- **the product eigenvalue**: the weighted sum of the three directional Neumann Laplacians
multiplies the product eigenfunction by the weighted sum of the one-dimensional eigenvalues,
which is the display `4 s̄^{-1} ∑ᵢ σ̄ᵢᵢ sin²(π nᵢ / (2Rᵢ))` of Proposition 4.1. -/
theorem neumannLap₃_cosProd (w₁ w₂ w₃ : ℝ) (N₁ N₂ N₃ n₁ n₂ n₃ : ℕ) (k₁ k₂ k₃ : ℤ) :
    w₁ * (2 * cosProd N₁ N₂ N₃ n₁ n₂ n₃ k₁ k₂ k₃
          - cosProd N₁ N₂ N₃ n₁ n₂ n₃ (k₁ - 1) k₂ k₃
          - cosProd N₁ N₂ N₃ n₁ n₂ n₃ (k₁ + 1) k₂ k₃)
      + w₂ * (2 * cosProd N₁ N₂ N₃ n₁ n₂ n₃ k₁ k₂ k₃
          - cosProd N₁ N₂ N₃ n₁ n₂ n₃ k₁ (k₂ - 1) k₃
          - cosProd N₁ N₂ N₃ n₁ n₂ n₃ k₁ (k₂ + 1) k₃)
      + w₃ * (2 * cosProd N₁ N₂ N₃ n₁ n₂ n₃ k₁ k₂ k₃
          - cosProd N₁ N₂ N₃ n₁ n₂ n₃ k₁ k₂ (k₃ - 1)
          - cosProd N₁ N₂ N₃ n₁ n₂ n₃ k₁ k₂ (k₃ + 1))
      = (w₁ * (4 * Real.sin (π * n₁ / (2 * N₁)) ^ 2)
          + w₂ * (4 * Real.sin (π * n₂ / (2 * N₂)) ^ 2)
          + w₃ * (4 * Real.sin (π * n₃ / (2 * N₃)) ^ 2))
        * cosProd N₁ N₂ N₃ n₁ n₂ n₃ k₁ k₂ k₃ := by
  have e₁ := neumannLap_neumannCos N₁ n₁ k₁
  have e₂ := neumannLap_neumannCos N₂ n₂ k₂
  have e₃ := neumannLap_neumannCos N₃ n₃ k₃
  rw [neumannLap] at e₁ e₂ e₃
  simp only [cosProd]
  linear_combination (w₁ * neumannCos N₂ n₂ k₂ * neumannCos N₃ n₃ k₃) * e₁
    + (w₂ * neumannCos N₁ n₁ k₁ * neumannCos N₃ n₃ k₃) * e₂
    + (w₃ * neumannCos N₁ n₁ k₁ * neumannCos N₂ n₂ k₂) * e₃

/-- the Neumann conditions hold for the product too, in each coordinate separately. -/
theorem cosProd_neg_one (N₁ N₂ N₃ n₁ n₂ n₃ : ℕ) (k₂ k₃ : ℤ) :
    cosProd N₁ N₂ N₃ n₁ n₂ n₃ (-1) k₂ k₃ = cosProd N₁ N₂ N₃ n₁ n₂ n₃ 0 k₂ k₃ := by
  rw [cosProd, cosProd, neumannCos_neg_one]

/-- and at the far end. -/
theorem cosProd_end (N₁ N₂ N₃ n₁ n₂ n₃ : ℕ) (k₂ k₃ : ℤ) :
    cosProd N₁ N₂ N₃ n₁ n₂ n₃ (N₁ : ℤ) k₂ k₃
      = cosProd N₁ N₂ N₃ n₁ n₂ n₃ ((N₁ : ℤ) - 1) k₂ k₃ := by
  rw [cosProd, cosProd, neumannCos_end]

end OrientedLines
