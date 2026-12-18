module

public import OrientedLines.Analysis.LoomisWhitney

/-!
# Splitting a weighted pairing into its mean and centred parts

Step 1 of Proposition 4.1 writes

`‖f‖² = s̄⁻¹ ∑_Q (|Q|/|U|)[⟨∇h⟩_Q·ŝ⟨∇z⟩_Q + ⟨∇h - ⟨∇h⟩_Q, ŝ(∇z - ⟨∇z⟩_Q)⟩_Q]`,

that is, it splits both edge fields into their weighted means on the side-`a` cubes and the
centred remainders, estimates the two terms separately, and divides by `‖f‖` to reach
`(anpoin)`. This file proves the three pieces of that argument that do not depend on the
model: the splitting itself, the weighted Cauchy–Schwarz that bounds the centred pairing, and
the division at the end.

## Main results

* `OrientedLines.Discrete.wMean`: the weighted mean.
* `OrientedLines.Discrete.sum_mul_sub_wMean_eq_zero`: the centred part has weighted mean zero.
* `OrientedLines.Discrete.sum_mul_mul_eq_wMean_add`: the splitting of a weighted pairing.
* `OrientedLines.Discrete.abs_sum_weighted_le`: weighted Cauchy–Schwarz.
* `OrientedLines.Discrete.le_of_sq_le_mul`: the division by `‖f‖` at the end of `(anpoin)`.
-/

@[expose] public section

namespace OrientedLines.Discrete

open Finset

variable {ι : Type*}

/-- the weighted mean of `A` over `s`. -/
noncomputable def wMean (s : Finset ι) (w A : ι → ℝ) : ℝ :=
  (∑ x ∈ s, w x * A x) / ∑ x ∈ s, w x

/-- **the centred part has weighted mean zero**. -/
theorem sum_mul_sub_wMean_eq_zero (s : Finset ι) (w A : ι → ℝ)
    (hW : (∑ x ∈ s, w x) ≠ 0) : ∑ x ∈ s, w x * (A x - wMean s w A) = 0 := by
  have hexp : ∑ x ∈ s, w x * (A x - wMean s w A)
      = (∑ x ∈ s, w x * A x) - (∑ x ∈ s, w x) * wMean s w A := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hexp, wMean, mul_div_cancel₀ _ hW, sub_self]

/-- **the splitting of a weighted pairing** into the product of the means and the pairing of
the centred parts. -/
theorem sum_mul_mul_eq_wMean_add (s : Finset ι) (w A B : ι → ℝ)
    (hW : (∑ x ∈ s, w x) ≠ 0) :
    ∑ x ∈ s, w x * (A x * B x)
      = (∑ x ∈ s, w x) * (wMean s w A * wMean s w B)
        + ∑ x ∈ s, w x * ((A x - wMean s w A) * (B x - wMean s w B)) := by
  have hA : (∑ x ∈ s, w x * A x) = (∑ x ∈ s, w x) * wMean s w A := by
    rw [wMean, mul_div_cancel₀ _ hW]
  have hB : (∑ x ∈ s, w x * B x) = (∑ x ∈ s, w x) * wMean s w B := by
    rw [wMean, mul_div_cancel₀ _ hW]
  have hexp : (∑ x ∈ s, w x * (A x * B x)) - wMean s w B * (∑ x ∈ s, w x * A x)
        - wMean s w A * (∑ x ∈ s, w x * B x)
        + wMean s w A * wMean s w B * (∑ x ∈ s, w x)
      = ∑ x ∈ s, w x * ((A x - wMean s w A) * (B x - wMean s w B)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [← hexp, hA, hB]
  ring

/-! ### Weighted Cauchy–Schwarz -/

/-- **weighted Cauchy–Schwarz**, the bound applied to the centred pairing. -/
theorem abs_sum_weighted_le (s : Finset ι) (w A B : ι → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) :
    |∑ x ∈ s, w x * (A x * B x)|
      ≤ Real.sqrt (∑ x ∈ s, w x * A x ^ 2) * Real.sqrt (∑ x ∈ s, w x * B x ^ 2) := by
  have hcs := _root_.OrientedLines.sum_mul_le_sqrt_mul_sqrt s
    (fun x => Real.sqrt (w x) * |A x|) (fun x => Real.sqrt (w x) * |B x|)
    (fun x _ => by positivity) (fun x _ => by positivity)
  have hsq : ∀ C : ι → ℝ, ∑ x ∈ s, (Real.sqrt (w x) * |C x|) ^ 2 = ∑ x ∈ s, w x * C x ^ 2 := by
    intro C
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [mul_pow, Real.sq_sqrt (hw x hx), sq_abs]
  rw [hsq, hsq] at hcs
  refine le_trans ?_ hcs
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  have hwx : Real.sqrt (w x) * Real.sqrt (w x) = w x := Real.mul_self_sqrt (hw x hx)
  have key : Real.sqrt (w x) * |A x| * (Real.sqrt (w x) * |B x|) = w x * (|A x| * |B x|) := by
    rw [show Real.sqrt (w x) * |A x| * (Real.sqrt (w x) * |B x|)
        = Real.sqrt (w x) * Real.sqrt (w x) * (|A x| * |B x|) from by ring, hwx]
  rw [abs_mul, abs_mul, abs_of_nonneg (hw x hx), key]

/-! ### The division at the end of `(anpoin)` -/

/-- **the division by `‖f‖`**: a nonnegative quantity whose square is at most `K` times itself
is at most `K`. -/
theorem le_of_sq_le_mul {x K : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K) (h : x ^ 2 ≤ K * x) : x ≤ K := by
  rcases hx.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_right (by nlinarith : x * x ≤ K * x) hpos
  · rw [← hzero]
    exact hK

end OrientedLines.Discrete
