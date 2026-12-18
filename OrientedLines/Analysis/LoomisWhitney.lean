module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The discrete Loomis-Whitney inequality in three dimensions

Step 3 of Proposition 5.1 bounds the maximum of a potential by Moser iteration, whose input is
the discrete Sobolev inequality on `ℤ³`. The combinatorial heart of that inequality is the
Loomis-Whitney bound: a function on a product of three sets, each factor of which is constant in
one coordinate, has a sum controlled by the geometric mean of the three partial sums.

The proof is two applications of Cauchy-Schwarz. Summing in the first coordinate pairs the two
factors that depend on it and leaves the third untouched; what remains is a sum over the other
two coordinates of a product of two factors, to which Cauchy-Schwarz applies again. Nothing here
is special to the lattice: only the product structure is used.

## Main results

* `OrientedLines.sum_sqrt_mul_sqrt_le`: Cauchy-Schwarz as a bound on a sum of geometric means.
* `OrientedLines.sum_sqrt_mul_sqrt_mul_sqrt_le`: the Loomis-Whitney inequality.
* `OrientedLines.two_mul_abs_le_sum_abs_sub`: the other input, that a sequence vanishing at both
  ends is at most half the total variation of its increments.
-/

@[expose] public section

namespace OrientedLines

/-- **Cauchy-Schwarz**, in the form used below: the sum of the geometric means of two
nonnegative families is at most the geometric mean of their sums. -/
theorem sum_sqrt_mul_sqrt_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, Real.sqrt (f i) * Real.sqrt (g i))
      ≤ Real.sqrt (∑ i ∈ s, f i) * Real.sqrt (∑ i ∈ s, g i) := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => Real.sqrt (f i) * Real.sqrt (g i)) hf hg
    (fun i hi => le_of_eq (by
      rw [mul_pow, Real.sq_sqrt (hf i hi), Real.sq_sqrt (hg i hi)]))
  have hnn : (0:ℝ) ≤ ∑ i ∈ s, Real.sqrt (f i) * Real.sqrt (g i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq hnn, Real.sqrt_mul (Finset.sum_nonneg hf)] at hsq

/-- **the line bound**: a sequence vanishing at both ends of an interval is at most half the
sum of the absolute increments, because it is both the sum of the increments before it and
minus the sum of those after it. This is what makes each factor of the Loomis-Whitney product
depend on only two of the three coordinates. -/
theorem two_mul_abs_le_sum_abs_sub {n : ℕ} (u : ℕ → ℝ) (h0 : u 0 = 0) (hn : u n = 0)
    {k : ℕ} (hk : k ≤ n) :
    2 * |u k| ≤ ∑ t ∈ Finset.range n, |u (t + 1) - u t| := by
  have hhead : (∑ t ∈ Finset.range k, (u (t + 1) - u t)) = u k := by
    rw [Finset.sum_range_sub, h0, sub_zero]
  have hsplit : (∑ t ∈ Finset.range k, (u (t + 1) - u t))
      + ∑ t ∈ Finset.Ico k n, (u (t + 1) - u t)
      = ∑ t ∈ Finset.range n, (u (t + 1) - u t) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact Finset.sum_Ico_consecutive _ (Nat.zero_le k) hk
  have htotal : (∑ t ∈ Finset.range n, (u (t + 1) - u t)) = 0 := by
    rw [Finset.sum_range_sub, h0, hn, sub_zero]
  have htail : (∑ t ∈ Finset.Ico k n, (u (t + 1) - u t)) = -u k := by
    have := hsplit
    rw [hhead, htotal] at this
    linarith
  have hb1 : |u k| ≤ ∑ t ∈ Finset.range k, |u (t + 1) - u t| := by
    rw [← hhead]
    exact Finset.abs_sum_le_sum_abs _ _
  have hb2 : |u k| ≤ ∑ t ∈ Finset.Ico k n, |u (t + 1) - u t| := by
    have h := Finset.abs_sum_le_sum_abs (fun t => u (t + 1) - u t) (Finset.Ico k n)
    rwa [htail, abs_neg] at h
  have hsum : (∑ t ∈ Finset.range k, |u (t + 1) - u t|)
      + ∑ t ∈ Finset.Ico k n, |u (t + 1) - u t|
      = ∑ t ∈ Finset.range n, |u (t + 1) - u t| := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact Finset.sum_Ico_consecutive _ (Nat.zero_le k) hk
  linarith

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- **the discrete Loomis-Whitney inequality**: each factor misses one coordinate, and the sum
of the product of their square roots is at most the product of the square roots of their
sums. -/
theorem sum_sqrt_mul_sqrt_mul_sqrt_le (g₁ : β × γ → ℝ) (g₂ : α × γ → ℝ) (g₃ : α × β → ℝ)
    (h₁ : ∀ p, 0 ≤ g₁ p) (h₂ : ∀ p, 0 ≤ g₂ p) (h₃ : ∀ p, 0 ≤ g₃ p) :
    (∑ x : α, ∑ y : β, ∑ z : γ,
        Real.sqrt (g₁ (y, z)) * Real.sqrt (g₂ (x, z)) * Real.sqrt (g₃ (x, y)))
      ≤ Real.sqrt (∑ p, g₁ p) * Real.sqrt (∑ p, g₂ p) * Real.sqrt (∑ p, g₃ p) := by
  classical
  set G₂ : γ → ℝ := fun z => ∑ x : α, g₂ (x, z) with hG₂def
  set G₃ : β → ℝ := fun y => ∑ x : α, g₃ (x, y) with hG₃def
  have hG₂ : ∀ z, 0 ≤ G₂ z := fun z => Finset.sum_nonneg fun x _ => h₂ _
  have hG₃ : ∀ y, 0 ≤ G₃ y := fun y => Finset.sum_nonneg fun x _ => h₃ _
  have hsum₂ : (∑ z : γ, G₂ z) = ∑ p : α × γ, g₂ p := by
    rw [hG₂def, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hsum₃ : (∑ y : β, G₃ y) = ∑ p : α × β, g₃ p := by
    rw [hG₃def, Fintype.sum_prod_type]
    exact Finset.sum_comm
  calc (∑ x : α, ∑ y : β, ∑ z : γ,
        Real.sqrt (g₁ (y, z)) * Real.sqrt (g₂ (x, z)) * Real.sqrt (g₃ (x, y)))
      = ∑ y : β, ∑ z : γ, ∑ x : α,
          Real.sqrt (g₁ (y, z)) * Real.sqrt (g₂ (x, z)) * Real.sqrt (g₃ (x, y)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y : β, ∑ z : γ, Real.sqrt (g₁ (y, z)) *
          ∑ x : α, Real.sqrt (g₂ (x, z)) * Real.sqrt (g₃ (x, y)) := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ y : β, ∑ z : γ, Real.sqrt (g₁ (y, z)) * (Real.sqrt (G₂ z) * Real.sqrt (G₃ y)) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
        exact mul_le_mul_of_nonneg_left
          (sum_sqrt_mul_sqrt_le Finset.univ (fun x => g₂ (x, z)) (fun x => g₃ (x, y))
            (fun x _ => h₂ _) (fun x _ => h₃ _))
          (Real.sqrt_nonneg _)
    _ = ∑ p : β × γ, Real.sqrt (g₁ p) * Real.sqrt (G₂ p.2 * G₃ p.1) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        rw [Real.sqrt_mul (hG₂ z)]
    _ ≤ Real.sqrt (∑ p : β × γ, g₁ p) * Real.sqrt (∑ p : β × γ, G₂ p.2 * G₃ p.1) :=
        sum_sqrt_mul_sqrt_le Finset.univ _ _ (fun p _ => h₁ p)
          (fun p _ => mul_nonneg (hG₂ _) (hG₃ _))
    _ = Real.sqrt (∑ p, g₁ p) * Real.sqrt (∑ p, g₂ p) * Real.sqrt (∑ p, g₃ p) := by
        have hprod : (∑ p : β × γ, G₂ p.2 * G₃ p.1)
            = (∑ z : γ, G₂ z) * ∑ y : β, G₃ y := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
        rw [hprod, hsum₂, hsum₃,
          Real.sqrt_mul (Finset.sum_nonneg fun p _ => h₂ p), ← mul_assoc]

end OrientedLines
