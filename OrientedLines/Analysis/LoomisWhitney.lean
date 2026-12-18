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
* `OrientedLines.sum_sqrt_cube_le`: the discrete Sobolev inequality on a box, in its
  Gagliardo-Nirenberg form.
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

/-- **the discrete Loomis-Whitney inequality**: each factor misses one of the three coordinates,
and the sum over a box of the product of their square roots is at most the product of the square
roots of their sums over the three faces. -/
theorem sum_sqrt_mul_sqrt_mul_sqrt_le {α β γ : Type*}
    (s : Finset α) (t : Finset β) (r : Finset γ)
    (g₁ : β → γ → ℝ) (g₂ : α → γ → ℝ) (g₃ : α → β → ℝ)
    (h₁ : ∀ y z, 0 ≤ g₁ y z) (h₂ : ∀ x z, 0 ≤ g₂ x z) (h₃ : ∀ x y, 0 ≤ g₃ x y) :
    (∑ x ∈ s, ∑ y ∈ t, ∑ z ∈ r,
        Real.sqrt (g₁ y z) * Real.sqrt (g₂ x z) * Real.sqrt (g₃ x y))
      ≤ Real.sqrt (∑ y ∈ t, ∑ z ∈ r, g₁ y z) * Real.sqrt (∑ x ∈ s, ∑ z ∈ r, g₂ x z)
        * Real.sqrt (∑ x ∈ s, ∑ y ∈ t, g₃ x y) := by
  classical
  set G₂ : γ → ℝ := fun z => ∑ x ∈ s, g₂ x z with hG₂def
  set G₃ : β → ℝ := fun y => ∑ x ∈ s, g₃ x y with hG₃def
  have hG₂ : ∀ z, 0 ≤ G₂ z := fun z => Finset.sum_nonneg fun x _ => h₂ _ _
  have hG₃ : ∀ y, 0 ≤ G₃ y := fun y => Finset.sum_nonneg fun x _ => h₃ _ _
  have hsum₂ : (∑ z ∈ r, G₂ z) = ∑ x ∈ s, ∑ z ∈ r, g₂ x z := by
    rw [hG₂def]; exact Finset.sum_comm
  have hsum₃ : (∑ y ∈ t, G₃ y) = ∑ x ∈ s, ∑ y ∈ t, g₃ x y := by
    rw [hG₃def]; exact Finset.sum_comm
  calc (∑ x ∈ s, ∑ y ∈ t, ∑ z ∈ r,
        Real.sqrt (g₁ y z) * Real.sqrt (g₂ x z) * Real.sqrt (g₃ x y))
      = ∑ y ∈ t, ∑ z ∈ r, ∑ x ∈ s,
          Real.sqrt (g₁ y z) * Real.sqrt (g₂ x z) * Real.sqrt (g₃ x y) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y ∈ t, ∑ z ∈ r, Real.sqrt (g₁ y z) *
          ∑ x ∈ s, Real.sqrt (g₂ x z) * Real.sqrt (g₃ x y) := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ y ∈ t, ∑ z ∈ r, Real.sqrt (g₁ y z) * (Real.sqrt (G₂ z) * Real.sqrt (G₃ y)) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
        exact mul_le_mul_of_nonneg_left
          (sum_sqrt_mul_sqrt_le s (fun x => g₂ x z) (fun x => g₃ x y)
            (fun x _ => h₂ _ _) (fun x _ => h₃ _ _))
          (Real.sqrt_nonneg _)
    _ = ∑ p ∈ t ×ˢ r, Real.sqrt (g₁ p.1 p.2) * Real.sqrt (G₂ p.2 * G₃ p.1) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        rw [Real.sqrt_mul (hG₂ z)]
    _ ≤ Real.sqrt (∑ p ∈ t ×ˢ r, g₁ p.1 p.2)
          * Real.sqrt (∑ p ∈ t ×ˢ r, G₂ p.2 * G₃ p.1) :=
        sum_sqrt_mul_sqrt_le _ _ _ (fun p _ => h₁ _ _)
          (fun p _ => mul_nonneg (hG₂ _) (hG₃ _))
    _ = Real.sqrt (∑ y ∈ t, ∑ z ∈ r, g₁ y z) * Real.sqrt (∑ x ∈ s, ∑ z ∈ r, g₂ x z)
          * Real.sqrt (∑ x ∈ s, ∑ y ∈ t, g₃ x y) := by
        have hprod : (∑ p ∈ t ×ˢ r, G₂ p.2 * G₃ p.1)
            = (∑ z ∈ r, G₂ z) * ∑ y ∈ t, G₃ y := by
          rw [Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
        rw [Finset.sum_product, hprod, hsum₂, hsum₃,
          Real.sqrt_mul (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => h₂ _ _),
          ← mul_assoc]

/-- half the total variation of a line of `f` in the first coordinate -/
noncomputable def lineVar₁ (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (y z : ℕ) : ℝ :=
  (∑ t ∈ Finset.range n, |f (t + 1) y z - f t y z|) / 2

/-- half the total variation of a line of `f` in the second coordinate -/
noncomputable def lineVar₂ (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (x z : ℕ) : ℝ :=
  (∑ t ∈ Finset.range n, |f x (t + 1) z - f x t z|) / 2

/-- half the total variation of a line of `f` in the third coordinate -/
noncomputable def lineVar₃ (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (x y : ℕ) : ℝ :=
  (∑ t ∈ Finset.range n, |f x y (t + 1) - f x y t|) / 2

theorem lineVar₁_nonneg (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (y z : ℕ) : 0 ≤ lineVar₁ n f y z := by
  rw [lineVar₁]
  exact div_nonneg (Finset.sum_nonneg fun t _ => abs_nonneg _) (by norm_num)

theorem lineVar₂_nonneg (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (x z : ℕ) : 0 ≤ lineVar₂ n f x z := by
  rw [lineVar₂]
  exact div_nonneg (Finset.sum_nonneg fun t _ => abs_nonneg _) (by norm_num)

theorem lineVar₃_nonneg (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (x y : ℕ) : 0 ≤ lineVar₃ n f x y := by
  rw [lineVar₃]
  exact div_nonneg (Finset.sum_nonneg fun t _ => abs_nonneg _) (by norm_num)

/-- **the discrete Sobolev inequality on a box**, in its Gagliardo-Nirenberg form: for a function
vanishing on the boundary slices of a box of `ℤ³`, the sum of `|f|^{3/2}` is at most the product
over the three directions of the square root of half the total variation in that direction.

This is the inequality the Moser iteration of Step 3 of Proposition 5.1 takes as input: the line
bound makes each factor depend on only two coordinates, and Loomis-Whitney sums the product. -/
theorem sum_sqrt_cube_le (n₁ n₂ n₃ : ℕ) (f : ℕ → ℕ → ℕ → ℝ)
    (h₁0 : ∀ y z, f 0 y z = 0) (h₁n : ∀ y z, f n₁ y z = 0)
    (h₂0 : ∀ x z, f x 0 z = 0) (h₂n : ∀ x z, f x n₂ z = 0)
    (h₃0 : ∀ x y, f x y 0 = 0) (h₃n : ∀ x y, f x y n₃ = 0) :
    (∑ x ∈ Finset.range n₁, ∑ y ∈ Finset.range n₂, ∑ z ∈ Finset.range n₃,
        Real.sqrt |f x y z| ^ 3)
      ≤ Real.sqrt (∑ y ∈ Finset.range n₂, ∑ z ∈ Finset.range n₃, lineVar₁ n₁ f y z)
        * Real.sqrt (∑ x ∈ Finset.range n₁, ∑ z ∈ Finset.range n₃, lineVar₂ n₂ f x z)
        * Real.sqrt (∑ x ∈ Finset.range n₁, ∑ y ∈ Finset.range n₂, lineVar₃ n₃ f x y) := by
  have habs₁ : ∀ x y z, x ≤ n₁ → |f x y z| ≤ lineVar₁ n₁ f y z := by
    intro x y z hx
    have := two_mul_abs_le_sum_abs_sub (n := n₁) (fun t => f t y z) (h₁0 y z) (h₁n y z) hx
    rw [lineVar₁]
    linarith
  have habs₂ : ∀ x y z, y ≤ n₂ → |f x y z| ≤ lineVar₂ n₂ f x z := by
    intro x y z hy
    have := two_mul_abs_le_sum_abs_sub (n := n₂) (fun t => f x t z) (h₂0 x z) (h₂n x z) hy
    rw [lineVar₂]
    linarith
  have habs₃ : ∀ x y z, z ≤ n₃ → |f x y z| ≤ lineVar₃ n₃ f x y := by
    intro x y z hz
    have := two_mul_abs_le_sum_abs_sub (n := n₃) (fun t => f x y t) (h₃0 x y) (h₃n x y) hz
    rw [lineVar₃]
    linarith
  have hpoint : ∀ x ∈ Finset.range n₁, ∀ y ∈ Finset.range n₂, ∀ z ∈ Finset.range n₃,
      Real.sqrt |f x y z| ^ 3
        ≤ Real.sqrt (lineVar₁ n₁ f y z) * Real.sqrt (lineVar₂ n₂ f x z)
          * Real.sqrt (lineVar₃ n₃ f x y) := by
    intro x hx y hy z hz
    have hx' : x ≤ n₁ := le_of_lt (Finset.mem_range.1 hx)
    have hy' : y ≤ n₂ := le_of_lt (Finset.mem_range.1 hy)
    have hz' : z ≤ n₃ := le_of_lt (Finset.mem_range.1 hz)
    have e₁ := Real.sqrt_le_sqrt (habs₁ x y z hx')
    have e₂ := Real.sqrt_le_sqrt (habs₂ x y z hy')
    have e₃ := Real.sqrt_le_sqrt (habs₃ x y z hz')
    have hnn : (0:ℝ) ≤ Real.sqrt |f x y z| := Real.sqrt_nonneg _
    calc Real.sqrt |f x y z| ^ 3
        = Real.sqrt |f x y z| * Real.sqrt |f x y z| * Real.sqrt |f x y z| := by ring
      _ ≤ Real.sqrt (lineVar₁ n₁ f y z) * Real.sqrt (lineVar₂ n₂ f x z)
            * Real.sqrt (lineVar₃ n₃ f x y) := by
          gcongr
  refine le_trans (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
    Finset.sum_le_sum fun z hz => hpoint x hx y hy z hz) ?_
  exact sum_sqrt_mul_sqrt_mul_sqrt_le _ _ _ _ _ _
    (fun y z => lineVar₁_nonneg n₁ f y z) (fun x z => lineVar₂_nonneg n₂ f x z)
    (fun x y => lineVar₃_nonneg n₃ f x y)

end OrientedLines
