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
* `OrientedLines.sixSum_le`: and in its `L⁶` form, which is what Step 3 uses.
* `OrientedLines.sixSum_le_sum_cube`: the same with the three energies combined, which is
  `‖f‖₆ ≤ C‖∇f‖₂`.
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

/-- the increment of a sequence between two points of `[0,n]` is at most its total
variation. -/
theorem abs_sub_le_sum_abs_sub {n : ℕ} (u : ℕ → ℝ) {j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) :
    |u k - u j| ≤ ∑ t ∈ Finset.range n, |u (t + 1) - u t| := by
  have step : ∀ a b : ℕ, a ≤ b → b ≤ n →
      |u b - u a| ≤ ∑ t ∈ Finset.range n, |u (t + 1) - u t| := by
    intro a b hab hbn
    have htel : (∑ t ∈ Finset.Ico a b, (u (t + 1) - u t)) = u b - u a := by
      rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]
      ring
    calc |u b - u a| = |∑ t ∈ Finset.Ico a b, (u (t + 1) - u t)| := by rw [htel]
      _ ≤ ∑ t ∈ Finset.Ico a b, |u (t + 1) - u t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range n, |u (t + 1) - u t| :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun t ht => Finset.mem_range.2
              (lt_of_lt_of_le (Finset.mem_Ico.1 ht).2 hbn))
            (fun _ _ _ => abs_nonneg _)
  rcases le_total j k with h | h
  · exact step j k h hk
  · rw [abs_sub_comm]
    exact step k j h hj

/-- **the line bound without vanishing endpoints**: a value of a sequence on `[0,n]` is at most
its mean plus its total variation.  Replacing the vanishing endpoints by this bound is what
produces the extra `‖z‖₂` term in the manuscript's application of the Sobolev inequality to a
function that does not vanish on the boundary. -/
theorem abs_le_mean_add_variation {n : ℕ} (u : ℕ → ℝ) {k : ℕ} (hk : k ≤ n) :
    |u k| ≤ (∑ j ∈ Finset.range (n + 1), |u j|) / (n + 1)
      + ∑ t ∈ Finset.range n, |u (t + 1) - u t| := by
  have hpos : (0:ℝ) < (n : ℝ) + 1 := by positivity
  have hpt : ∀ j ∈ Finset.range (n + 1),
      |u k| ≤ |u j| + ∑ t ∈ Finset.range n, |u (t + 1) - u t| := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    calc |u k| = |u j + (u k - u j)| := by ring_nf
      _ ≤ |u j| + |u k - u j| := abs_add_le _ _
      _ ≤ |u j| + ∑ t ∈ Finset.range n, |u (t + 1) - u t| := by
          linarith [abs_sub_le_sum_abs_sub u hjn hk]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [div_add' _ _ _ (ne_of_gt hpos), le_div_iff₀ hpos]
  push_cast at hsum ⊢
  linarith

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

/-- **the Loomis–Whitney step in the form it is used**: any three nonnegative line bounds
for `|f|` give the Gagliardo–Nirenberg inequality on the box. -/
theorem sum_sqrt_cube_le_of_bounds (n₁ n₂ n₃ : ℕ) (f : ℕ → ℕ → ℕ → ℝ)
    (b₁ b₂ b₃ : ℕ → ℕ → ℝ)
    (hb₁ : ∀ y z, 0 ≤ b₁ y z) (hb₂ : ∀ x z, 0 ≤ b₂ x z) (hb₃ : ∀ x y, 0 ≤ b₃ x y)
    (habs₁ : ∀ x y z, x ≤ n₁ → |f x y z| ≤ b₁ y z)
    (habs₂ : ∀ x y z, y ≤ n₂ → |f x y z| ≤ b₂ x z)
    (habs₃ : ∀ x y z, z ≤ n₃ → |f x y z| ≤ b₃ x y) :
    (∑ x ∈ Finset.range n₁, ∑ y ∈ Finset.range n₂, ∑ z ∈ Finset.range n₃,
        Real.sqrt |f x y z| ^ 3)
      ≤ Real.sqrt (∑ y ∈ Finset.range n₂, ∑ z ∈ Finset.range n₃, b₁ y z)
        * Real.sqrt (∑ x ∈ Finset.range n₁, ∑ z ∈ Finset.range n₃, b₂ x z)
        * Real.sqrt (∑ x ∈ Finset.range n₁, ∑ y ∈ Finset.range n₂, b₃ x y) := by
  have hpoint : ∀ x ∈ Finset.range n₁, ∀ y ∈ Finset.range n₂, ∀ z ∈ Finset.range n₃,
      Real.sqrt |f x y z| ^ 3
        ≤ Real.sqrt (b₁ y z) * Real.sqrt (b₂ x z)
          * Real.sqrt (b₃ x y) := by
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
      _ ≤ Real.sqrt (b₁ y z) * Real.sqrt (b₂ x z)
            * Real.sqrt (b₃ x y) := by
          gcongr
  refine le_trans (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
    Finset.sum_le_sum fun z hz => hpoint x hx y hy z hz) ?_
  exact sum_sqrt_mul_sqrt_mul_sqrt_le _ _ _ _ _ _
    hb₁ hb₂ hb₃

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
  refine sum_sqrt_cube_le_of_bounds n₁ n₂ n₃ f _ _ _
    (fun y z => lineVar₁_nonneg n₁ f y z) (fun x z => lineVar₂_nonneg n₂ f x z)
    (fun x y => lineVar₃_nonneg n₃ f x y) ?_ ?_ ?_
  · intro x y z hx
    have := two_mul_abs_le_sum_abs_sub (n := n₁) (fun t => f t y z) (h₁0 y z) (h₁n y z) hx
    rw [lineVar₁]
    linarith
  · intro x y z hy
    have := two_mul_abs_le_sum_abs_sub (n := n₂) (fun t => f x t z) (h₂0 x z) (h₂n x z) hy
    rw [lineVar₂]
    linarith
  · intro x y z hz
    have := two_mul_abs_le_sum_abs_sub (n := n₃) (fun t => f x y t) (h₃0 x y) (h₃n x y) hz
    rw [lineVar₃]
    linarith

/-! ### Without vanishing boundary values -/

/-- the line bound of `abs_le_mean_add_variation` in the first coordinate. -/
noncomputable def lineBound₁ (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (y z : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (n + 1), |f j y z|) / (n + 1)
    + ∑ t ∈ Finset.range n, |f (t + 1) y z - f t y z|

/-- the same in the second coordinate. -/
noncomputable def lineBound₂ (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (x z : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (n + 1), |f x j z|) / (n + 1)
    + ∑ t ∈ Finset.range n, |f x (t + 1) z - f x t z|

/-- the same in the third coordinate. -/
noncomputable def lineBound₃ (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (x y : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (n + 1), |f x y j|) / (n + 1)
    + ∑ t ∈ Finset.range n, |f x y (t + 1) - f x y t|

theorem lineBound₁_nonneg (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (y z : ℕ) : 0 ≤ lineBound₁ n f y z := by
  rw [lineBound₁]
  have h₁ : 0 ≤ ∑ j ∈ Finset.range (n + 1), |f j y z| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h₂ : 0 ≤ ∑ t ∈ Finset.range n, |f (t + 1) y z - f t y z| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  positivity

theorem lineBound₂_nonneg (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (x z : ℕ) : 0 ≤ lineBound₂ n f x z := by
  rw [lineBound₂]
  have h₁ : 0 ≤ ∑ j ∈ Finset.range (n + 1), |f x j z| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h₂ : 0 ≤ ∑ t ∈ Finset.range n, |f x (t + 1) z - f x t z| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  positivity

theorem lineBound₃_nonneg (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (x y : ℕ) : 0 ≤ lineBound₃ n f x y := by
  rw [lineBound₃]
  have h₁ : 0 ≤ ∑ j ∈ Finset.range (n + 1), |f x y j| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h₂ : 0 ≤ ∑ t ∈ Finset.range n, |f x y (t + 1) - f x y t| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  positivity

/-- **the shift of an index in a sum, with its boundary correction**: without vanishing
endpoints the shift costs the two end values.  This correction is what the manuscript's extra
`‖z‖₂` term in the `L⁶` form comes from. -/
theorem shift_sum_sub_add {n : ℕ} (u : ℕ → ℝ) (m : ℕ) :
    (∑ t ∈ Finset.range n, u (t + 1) ^ m)
      = (∑ t ∈ Finset.range n, u t ^ m) - u 0 ^ m + u n ^ m := by
  have e1 := Finset.sum_range_succ' (fun t => u t ^ m) n
  have e2 := Finset.sum_range_succ (fun t => u t ^ m) n
  rw [e2] at e1
  linarith

/-- **the Gagliardo–Nirenberg inequality on a box without boundary conditions**: the manuscript
applies the Sobolev inequality to a function that does not vanish on the boundary, and this is
the form that then holds, each factor carrying the mean of the line beside its variation. -/
theorem sum_sqrt_cube_le_of_mean (n₁ n₂ n₃ : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ x ∈ Finset.range n₁, ∑ y ∈ Finset.range n₂, ∑ z ∈ Finset.range n₃,
        Real.sqrt |f x y z| ^ 3)
      ≤ Real.sqrt (∑ y ∈ Finset.range n₂, ∑ z ∈ Finset.range n₃, lineBound₁ n₁ f y z)
        * Real.sqrt (∑ x ∈ Finset.range n₁, ∑ z ∈ Finset.range n₃, lineBound₂ n₂ f x z)
        * Real.sqrt (∑ x ∈ Finset.range n₁, ∑ y ∈ Finset.range n₂, lineBound₃ n₃ f x y) := by
  refine sum_sqrt_cube_le_of_bounds n₁ n₂ n₃ f _ _ _
    (fun y z => lineBound₁_nonneg n₁ f y z) (fun x z => lineBound₂_nonneg n₂ f x z)
    (fun x y => lineBound₃_nonneg n₃ f x y) ?_ ?_ ?_
  · exact fun x y z hx => abs_le_mean_add_variation (n := n₁) (fun t => f t y z) hx
  · exact fun x y z hy => abs_le_mean_add_variation (n := n₂) (fun t => f x t z) hy
  · exact fun x y z hz => abs_le_mean_add_variation (n := n₃) (fun t => f x y t) hz

/-! ### The `L⁶` form -/

theorem sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, u i * v i) ≤ Real.sqrt (∑ i ∈ s, u i ^ 2) * Real.sqrt (∑ i ∈ s, v i ^ 2) := by
  have h := sum_sqrt_mul_sqrt_le s (fun i => u i ^ 2) (fun i => v i ^ 2)
    (fun i _ => sq_nonneg _) (fun i _ => sq_nonneg _)
  refine le_trans (le_of_eq ?_) h
  exact Finset.sum_congr rfl fun i hi => by
    rw [Real.sqrt_sq (hu i hi), Real.sqrt_sq (hv i hi)]

theorem abs_pow_four_sub_le (a b : ℝ) : |a ^ 4 - b ^ 4| ≤ 4 * (|a| ^ 3 + |b| ^ 3) * |a - b| := by
  have hfac : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
  have hx : (0:ℝ) ≤ |a| := abs_nonneg a
  have hy : (0:ℝ) ≤ |b| := abs_nonneg b
  have h1 : |a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3|
      ≤ |a| ^ 3 + |a| ^ 2 * |b| + |a| * |b| ^ 2 + |b| ^ 3 := by
    calc |a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3|
        ≤ |a ^ 3 + a ^ 2 * b + a * b ^ 2| + |b ^ 3| := abs_add_le _ _
      _ ≤ |a ^ 3 + a ^ 2 * b| + |a * b ^ 2| + |b ^ 3| := by
          have := abs_add_le (a ^ 3 + a ^ 2 * b) (a * b ^ 2); linarith
      _ ≤ |a ^ 3| + |a ^ 2 * b| + |a * b ^ 2| + |b ^ 3| := by
          have := abs_add_le (a ^ 3) (a ^ 2 * b); linarith
      _ = |a| ^ 3 + |a| ^ 2 * |b| + |a| * |b| ^ 2 + |b| ^ 3 := by
          rw [abs_pow, abs_pow, abs_mul, abs_mul, abs_pow, abs_pow]
  have h2 : |a| ^ 3 + |a| ^ 2 * |b| + |a| * |b| ^ 2 + |b| ^ 3 ≤ 4 * (|a| ^ 3 + |b| ^ 3) := by
    nlinarith [sq_nonneg (|a| - |b|), sq_nonneg (|a| + |b|), mul_nonneg hx hy,
      mul_nonneg (mul_nonneg hx hx) hy, mul_nonneg hx (mul_nonneg hy hy)]
  calc |a ^ 4 - b ^ 4| = |a - b| * |a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3| := by
        rw [hfac, abs_mul]
    _ ≤ |a - b| * (4 * (|a| ^ 3 + |b| ^ 3)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
    _ = 4 * (|a| ^ 3 + |b| ^ 3) * |a - b| := by ring


theorem shift_sum {n : ℕ} (u : ℕ → ℝ) (h0 : u 0 = 0) (hn : u n = 0) {m : ℕ} (hm : m ≠ 0) :
    (∑ t ∈ Finset.range n, u (t + 1) ^ m) = ∑ t ∈ Finset.range n, u t ^ m := by
  have e1 := Finset.sum_range_succ' (fun t => u t ^ m) n
  have e2 := Finset.sum_range_succ (fun t => u t ^ m) n
  simp only [h0, hn, zero_pow hm, add_zero] at e1 e2
  rw [← e1, e2]

theorem sum_lineVar_pow_four_le {ι : Type*} (s : Finset ι) (n : ℕ) (F : ι → ℕ → ℝ)
    (h0 : ∀ i, F i 0 = 0) (hn : ∀ i, F i n = 0) :
    (∑ i ∈ s, (∑ t ∈ Finset.range n, |F i (t + 1) ^ 4 - F i t ^ 4|) / 2)
      ≤ 4 * Real.sqrt (∑ i ∈ s, ∑ t ∈ Finset.range n, F i t ^ 6)
        * Real.sqrt (∑ i ∈ s, ∑ t ∈ Finset.range n, (F i (t + 1) - F i t) ^ 2) := by
  classical
  set T : ℝ := ∑ i ∈ s, ∑ t ∈ Finset.range n, F i t ^ 6 with hTdef
  set Q : ℝ := ∑ i ∈ s, ∑ t ∈ Finset.range n, (F i (t + 1) - F i t) ^ 2 with hQdef
  set U : ι × ℕ → ℝ := fun p => |F p.1 (p.2 + 1)| ^ 3 + |F p.1 p.2| ^ 3 with hUdef
  set V : ι × ℕ → ℝ := fun p => |F p.1 (p.2 + 1) - F p.1 p.2| with hVdef
  have hsix : ∀ y : ℝ, (|y| ^ 3) ^ 2 = y ^ 6 := fun y => by
    rw [show (|y| ^ 3) ^ 2 = (|y| ^ 2) ^ 3 from by ring, sq_abs]; ring
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => by positivity
  have hstep1 : (∑ i ∈ s, (∑ t ∈ Finset.range n, |F i (t + 1) ^ 4 - F i t ^ 4|) / 2)
      ≤ 2 * ∑ p ∈ s ×ˢ Finset.range n, U p * V p := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hterm : (∑ t ∈ Finset.range n, |F i (t + 1) ^ 4 - F i t ^ 4|)
        ≤ ∑ t ∈ Finset.range n, 4 * (U (i, t) * V (i, t)) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have h := abs_pow_four_sub_le (F i (t + 1)) (F i t)
      rw [hUdef, hVdef]
      calc |F i (t + 1) ^ 4 - F i t ^ 4|
          ≤ 4 * (|F i (t + 1)| ^ 3 + |F i t| ^ 3) * |F i (t + 1) - F i t| := h
        _ = 4 * ((|F i (t + 1)| ^ 3 + |F i t| ^ 3) * |F i (t + 1) - F i t|) := by ring
    have hmul : (∑ t ∈ Finset.range n, 4 * (U (i, t) * V (i, t)))
        = 4 * ∑ t ∈ Finset.range n, U (i, t) * V (i, t) := (Finset.mul_sum _ _ _).symm
    rw [hmul] at hterm
    linarith
  have hcs : (∑ p ∈ s ×ˢ Finset.range n, U p * V p)
      ≤ Real.sqrt (∑ p ∈ s ×ˢ Finset.range n, U p ^ 2)
        * Real.sqrt (∑ p ∈ s ×ˢ Finset.range n, V p ^ 2) :=
    sum_mul_le_sqrt_mul_sqrt _ _ _ (fun p _ => by rw [hUdef]; positivity)
      (fun p _ => by rw [hVdef]; exact abs_nonneg _)
  have hV2 : (∑ p ∈ s ×ˢ Finset.range n, V p ^ 2) = Q := by
    rw [hQdef, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by
      rw [hVdef]; exact sq_abs _
  have hU2 : (∑ p ∈ s ×ˢ Finset.range n, U p ^ 2) ≤ 4 * T := by
    have hpt : ∀ p ∈ s ×ˢ Finset.range n,
        U p ^ 2 ≤ 2 * (F p.1 (p.2 + 1) ^ 6 + F p.1 p.2 ^ 6) := by
      intro p _
      rw [hUdef, ← hsix (F p.1 (p.2 + 1)), ← hsix (F p.1 p.2)]
      nlinarith [sq_nonneg (|F p.1 (p.2 + 1)| ^ 3 - |F p.1 p.2| ^ 3)]
    refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_product]
    have hinner : ∀ i ∈ s, (∑ t ∈ Finset.range n, (F i (t + 1) ^ 6 + F i t ^ 6))
        = 2 * ∑ t ∈ Finset.range n, F i t ^ 6 := by
      intro i _
      rw [Finset.sum_add_distrib, shift_sum (F i) (h0 i) (hn i) (by norm_num : (6:ℕ) ≠ 0)]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hTdef]
    ring
  have hsqrt4 : Real.sqrt (4 * T) = 2 * Real.sqrt T := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show (4:ℝ) = 2 ^ 2 from by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have hfinal : Real.sqrt (∑ p ∈ s ×ˢ Finset.range n, U p ^ 2) ≤ 2 * Real.sqrt T := by
    rw [← hsqrt4]; exact Real.sqrt_le_sqrt hU2
  calc (∑ i ∈ s, (∑ t ∈ Finset.range n, |F i (t + 1) ^ 4 - F i t ^ 4|) / 2)
      ≤ 2 * ∑ p ∈ s ×ˢ Finset.range n, U p * V p := hstep1
    _ ≤ 2 * (Real.sqrt (∑ p ∈ s ×ˢ Finset.range n, U p ^ 2) * Real.sqrt Q) := by
        rw [← hV2]; linarith
    _ ≤ 2 * (2 * Real.sqrt T * Real.sqrt Q) := by
        have hQ : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg _
        nlinarith [hfinal, hQ]
    _ = 4 * Real.sqrt T * Real.sqrt Q := by ring

/-- the sum of the sixth power over the box -/
noncomputable def sixSum (n₁ n₂ n₃ : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ x ∈ Finset.range n₁, ∑ y ∈ Finset.range n₂, ∑ z ∈ Finset.range n₃, f x y z ^ 6

/-- the Dirichlet energy in the first direction -/
noncomputable def gradSq₁ (n₁ n₂ n₃ : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ y ∈ Finset.range n₂, ∑ z ∈ Finset.range n₃, ∑ x ∈ Finset.range n₁,
    (f (x + 1) y z - f x y z) ^ 2

/-- the Dirichlet energy in the second direction -/
noncomputable def gradSq₂ (n₁ n₂ n₃ : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ x ∈ Finset.range n₁, ∑ z ∈ Finset.range n₃, ∑ y ∈ Finset.range n₂,
    (f x (y + 1) z - f x y z) ^ 2

/-- the Dirichlet energy in the third direction -/
noncomputable def gradSq₃ (n₁ n₂ n₃ : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ x ∈ Finset.range n₁, ∑ y ∈ Finset.range n₂, ∑ z ∈ Finset.range n₃,
    (f x y (z + 1) - f x y z) ^ 2

theorem sixSum_nonneg (n₁ n₂ n₃ : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : 0 ≤ sixSum n₁ n₂ n₃ f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by positivity

theorem gradSq₁_nonneg (n₁ n₂ n₃ : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : 0 ≤ gradSq₁ n₁ n₂ n₃ f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gradSq₂_nonneg (n₁ n₂ n₃ : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : 0 ≤ gradSq₂ n₁ n₂ n₃ f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gradSq₃_nonneg (n₁ n₂ n₃ : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : 0 ≤ gradSq₃ n₁ n₂ n₃ f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **the discrete Sobolev inequality in its `L⁶` form**: on a box of `ℤ³`, a function vanishing
on the boundary slices satisfies

`∑ |f|⁶ ≤ 4096 (∑|∇₁f|²)(∑|∇₂f|²)(∑|∇₃f|²)`.

This is the inequality Step 3 of Proposition 5.1 feeds to the Moser iteration. It follows from
the Gagliardo-Nirenberg form applied to `f⁴`: the fourth power turns each line variation into a
pairing of `|f|³` with the gradient, Cauchy-Schwarz bounds that by the sixth-power sum times the
Dirichlet energy, and the resulting self-improving inequality `T² ≤ 64 T^{3/2} B₁B₂B₃` closes by
squaring twice. -/
theorem sixSum_le (n₁ n₂ n₃ : ℕ) (f : ℕ → ℕ → ℕ → ℝ)
    (h₁0 : ∀ y z, f 0 y z = 0) (h₁n : ∀ y z, f n₁ y z = 0)
    (h₂0 : ∀ x z, f x 0 z = 0) (h₂n : ∀ x z, f x n₂ z = 0)
    (h₃0 : ∀ x y, f x y 0 = 0) (h₃n : ∀ x y, f x y n₃ = 0) :
    sixSum n₁ n₂ n₃ f
      ≤ 4096 * (gradSq₁ n₁ n₂ n₃ f * gradSq₂ n₁ n₂ n₃ f * gradSq₃ n₁ n₂ n₃ f) := by
  classical
  set g : ℕ → ℕ → ℕ → ℝ := fun x y z => f x y z ^ 4 with hgdef
  set T : ℝ := sixSum n₁ n₂ n₃ f with hTdef
  set Q₁ : ℝ := gradSq₁ n₁ n₂ n₃ f with hQ₁def
  set Q₂ : ℝ := gradSq₂ n₁ n₂ n₃ f with hQ₂def
  set Q₃ : ℝ := gradSq₃ n₁ n₂ n₃ f with hQ₃def
  have hT : 0 ≤ T := sixSum_nonneg _ _ _ _
  have hQ₁ : 0 ≤ Q₁ := gradSq₁_nonneg _ _ _ _
  have hQ₂ : 0 ≤ Q₂ := gradSq₂_nonneg _ _ _ _
  have hQ₃ : 0 ≤ Q₃ := gradSq₃_nonneg _ _ _ _
  set S₁ : ℝ := ∑ y ∈ Finset.range n₂, ∑ z ∈ Finset.range n₃, lineVar₁ n₁ g y z with hS₁def
  set S₂ : ℝ := ∑ x ∈ Finset.range n₁, ∑ z ∈ Finset.range n₃, lineVar₂ n₂ g x z with hS₂def
  set S₃ : ℝ := ∑ x ∈ Finset.range n₁, ∑ y ∈ Finset.range n₂, lineVar₃ n₃ g x y with hS₃def
  have hS₁nn : 0 ≤ S₁ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lineVar₁_nonneg _ _ _ _
  have hS₂nn : 0 ≤ S₂ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lineVar₂_nonneg _ _ _ _
  have hS₃nn : 0 ≤ S₃ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lineVar₃_nonneg _ _ _ _
  -- the Gagliardo-Nirenberg inequality applied to `f⁴`
  have hgns : T ≤ Real.sqrt S₁ * Real.sqrt S₂ * Real.sqrt S₃ := by
    have h := sum_sqrt_cube_le n₁ n₂ n₃ g
      (fun y z => by rw [hgdef]; simp [h₁0 y z]) (fun y z => by rw [hgdef]; simp [h₁n y z])
      (fun x z => by rw [hgdef]; simp [h₂0 x z]) (fun x z => by rw [hgdef]; simp [h₂n x z])
      (fun x y => by rw [hgdef]; simp [h₃0 x y]) (fun x y => by rw [hgdef]; simp [h₃n x y])
    refine le_trans (le_of_eq ?_) h
    rw [hTdef, sixSum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => ?_
    rw [hgdef, abs_of_nonneg (by positivity : (0:ℝ) ≤ f x y z ^ 4),
      show f x y z ^ 4 = (f x y z ^ 2) ^ 2 from by ring,
      Real.sqrt_sq (sq_nonneg _)]
    ring
  -- each face sum is controlled by the sixth-power sum and the Dirichlet energy
  have hS₁ : S₁ ≤ 4 * Real.sqrt T * Real.sqrt Q₁ := by
    have h := sum_lineVar_pow_four_le (Finset.range n₂ ×ˢ Finset.range n₃) n₁
      (fun p t => f t p.1 p.2) (fun p => h₁0 p.1 p.2) (fun p => h₁n p.1 p.2)
    have hL : (∑ p ∈ Finset.range n₂ ×ˢ Finset.range n₃,
        (∑ t ∈ Finset.range n₁, |f (t + 1) p.1 p.2 ^ 4 - f t p.1 p.2 ^ 4|) / 2) = S₁ := by
      rw [hS₁def, Finset.sum_product]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => rfl
    have hT₁ : (∑ p ∈ Finset.range n₂ ×ˢ Finset.range n₃,
        ∑ t ∈ Finset.range n₁, f t p.1 p.2 ^ 6) = T := by
      rw [Finset.sum_product, hTdef, sixSum,
        show (∑ y ∈ Finset.range n₂, ∑ z ∈ Finset.range n₃,
              ∑ t ∈ Finset.range n₁, f t y z ^ 6)
            = ∑ y ∈ Finset.range n₂, ∑ t ∈ Finset.range n₁,
              ∑ z ∈ Finset.range n₃, f t y z ^ 6
          from Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
      exact Finset.sum_comm
    have hQ : (∑ p ∈ Finset.range n₂ ×ˢ Finset.range n₃,
        ∑ t ∈ Finset.range n₁, (f (t + 1) p.1 p.2 - f t p.1 p.2) ^ 2) = Q₁ := by
      rw [hQ₁def, gradSq₁, Finset.sum_product]
    rwa [hL, hT₁, hQ] at h
  have hS₂ : S₂ ≤ 4 * Real.sqrt T * Real.sqrt Q₂ := by
    have h := sum_lineVar_pow_four_le (Finset.range n₁ ×ˢ Finset.range n₃) n₂
      (fun p t => f p.1 t p.2) (fun p => h₂0 p.1 p.2) (fun p => h₂n p.1 p.2)
    have hL : (∑ p ∈ Finset.range n₁ ×ˢ Finset.range n₃,
        (∑ t ∈ Finset.range n₂, |f p.1 (t + 1) p.2 ^ 4 - f p.1 t p.2 ^ 4|) / 2) = S₂ := by
      rw [hS₂def, Finset.sum_product]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => rfl
    have hT₂ : (∑ p ∈ Finset.range n₁ ×ˢ Finset.range n₃,
        ∑ t ∈ Finset.range n₂, f p.1 t p.2 ^ 6) = T := by
      rw [Finset.sum_product, hTdef, sixSum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hQ : (∑ p ∈ Finset.range n₁ ×ˢ Finset.range n₃,
        ∑ t ∈ Finset.range n₂, (f p.1 (t + 1) p.2 - f p.1 t p.2) ^ 2) = Q₂ := by
      rw [hQ₂def, gradSq₂, Finset.sum_product]
    rwa [hL, hT₂, hQ] at h
  have hS₃ : S₃ ≤ 4 * Real.sqrt T * Real.sqrt Q₃ := by
    have h := sum_lineVar_pow_four_le (Finset.range n₁ ×ˢ Finset.range n₂) n₃
      (fun p t => f p.1 p.2 t) (fun p => h₃0 p.1 p.2) (fun p => h₃n p.1 p.2)
    have hL : (∑ p ∈ Finset.range n₁ ×ˢ Finset.range n₂,
        (∑ t ∈ Finset.range n₃, |f p.1 p.2 (t + 1) ^ 4 - f p.1 p.2 t ^ 4|) / 2) = S₃ := by
      rw [hS₃def, Finset.sum_product]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => rfl
    have hT₃ : (∑ p ∈ Finset.range n₁ ×ˢ Finset.range n₂,
        ∑ t ∈ Finset.range n₃, f p.1 p.2 t ^ 6) = T := by
      rw [Finset.sum_product, hTdef, sixSum]
    have hQ : (∑ p ∈ Finset.range n₁ ×ˢ Finset.range n₂,
        ∑ t ∈ Finset.range n₃, (f p.1 p.2 (t + 1) - f p.1 p.2 t) ^ 2) = Q₃ := by
      rw [hQ₃def, gradSq₃, Finset.sum_product]
    rwa [hL, hT₃, hQ] at h
  -- close by squaring twice
  set A : ℝ := Real.sqrt T with hAdef
  set B₁ : ℝ := Real.sqrt Q₁ with hB₁def
  set B₂ : ℝ := Real.sqrt Q₂ with hB₂def
  set B₃ : ℝ := Real.sqrt Q₃ with hB₃def
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB₁ : 0 ≤ B₁ := Real.sqrt_nonneg _
  have hB₂ : 0 ≤ B₂ := Real.sqrt_nonneg _
  have hB₃ : 0 ≤ B₃ := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = T := Real.sq_sqrt hT
  have hB₁2 : B₁ ^ 2 = Q₁ := Real.sq_sqrt hQ₁
  have hB₂2 : B₂ ^ 2 = Q₂ := Real.sq_sqrt hQ₂
  have hB₃2 : B₃ ^ 2 = Q₃ := Real.sq_sqrt hQ₃
  have hTsq : T ^ 2 ≤ S₁ * S₂ * S₃ := by
    have h := mul_self_le_mul_self hT hgns
    calc T ^ 2 = T * T := by ring
      _ ≤ (Real.sqrt S₁ * Real.sqrt S₂ * Real.sqrt S₃)
            * (Real.sqrt S₁ * Real.sqrt S₂ * Real.sqrt S₃) := h
      _ = (Real.sqrt S₁ ^ 2) * (Real.sqrt S₂ ^ 2) * (Real.sqrt S₃ ^ 2) := by ring
      _ = S₁ * S₂ * S₃ := by
          rw [Real.sq_sqrt hS₁nn, Real.sq_sqrt hS₂nn, Real.sq_sqrt hS₃nn]
  have hprod : S₁ * S₂ * S₃ ≤ 64 * (A ^ 3 * (B₁ * B₂ * B₃)) := by
    have e₁ : S₁ ≤ 4 * A * B₁ := hS₁
    have e₂ : S₂ ≤ 4 * A * B₂ := hS₂
    have e₃ : S₃ ≤ 4 * A * B₃ := hS₃
    calc S₁ * S₂ * S₃ ≤ (4 * A * B₁) * (4 * A * B₂) * (4 * A * B₃) := by
          gcongr
      _ = 64 * (A ^ 3 * (B₁ * B₂ * B₃)) := by ring
  have hA4 : A ^ 4 ≤ 64 * (A ^ 3 * (B₁ * B₂ * B₃)) := by
    calc A ^ 4 = T ^ 2 := by rw [← hA2]; ring
      _ ≤ S₁ * S₂ * S₃ := hTsq
      _ ≤ _ := hprod
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have : T = 0 := by rw [← hA2, ← hA0]; ring
    rw [this]
    have : 0 ≤ Q₁ * Q₂ * Q₃ := by positivity
    linarith
  · have hAle : A ≤ 64 * (B₁ * B₂ * B₃) := by
      have h3 : 0 < A ^ 3 := by positivity
      nlinarith [hA4, h3, hApos]
    have : T ≤ 4096 * (Q₁ * Q₂ * Q₃) := by
      have hsq := mul_self_le_mul_self hA hAle
      rw [← hA2]
      calc A ^ 2 = A * A := by ring
        _ ≤ (64 * (B₁ * B₂ * B₃)) * (64 * (B₁ * B₂ * B₃)) := hsq
        _ = 4096 * ((B₁ ^ 2) * (B₂ ^ 2) * (B₃ ^ 2)) := by ring
        _ = 4096 * (Q₁ * Q₂ * Q₃) := by rw [hB₁2, hB₂2, hB₃2]
    linarith

theorem mul_mul_le_div_three_cube {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c), sq_nonneg (a + b + c),
    mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc,
    mul_nonneg (mul_nonneg ha hb) hc,
    mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)),
    mul_nonneg hc (sq_nonneg (a - b))]

/-- **the Sobolev inequality in its familiar shape**: combining the three directional energies
by the inequality between the geometric and the arithmetic mean,

`∑ |f|⁶ ≤ (4096/27) (∑ |∇f|²)³`,

which is `‖f‖₆ ≤ C ‖∇f‖₂` for a function vanishing on the boundary slices of a box. -/
theorem sixSum_le_sum_cube (n₁ n₂ n₃ : ℕ) (f : ℕ → ℕ → ℕ → ℝ)
    (h₁0 : ∀ y z, f 0 y z = 0) (h₁n : ∀ y z, f n₁ y z = 0)
    (h₂0 : ∀ x z, f x 0 z = 0) (h₂n : ∀ x z, f x n₂ z = 0)
    (h₃0 : ∀ x y, f x y 0 = 0) (h₃n : ∀ x y, f x y n₃ = 0) :
    sixSum n₁ n₂ n₃ f
      ≤ 4096 / 27 * (gradSq₁ n₁ n₂ n₃ f + gradSq₂ n₁ n₂ n₃ f + gradSq₃ n₁ n₂ n₃ f) ^ 3 := by
  have h := sixSum_le n₁ n₂ n₃ f h₁0 h₁n h₂0 h₂n h₃0 h₃n
  have hmean := mul_mul_le_div_three_cube (gradSq₁_nonneg n₁ n₂ n₃ f)
    (gradSq₂_nonneg n₁ n₂ n₃ f) (gradSq₃_nonneg n₁ n₂ n₃ f)
  calc sixSum n₁ n₂ n₃ f
      ≤ 4096 * (gradSq₁ n₁ n₂ n₃ f * gradSq₂ n₁ n₂ n₃ f * gradSq₃ n₁ n₂ n₃ f) := h
    _ ≤ 4096 * ((gradSq₁ n₁ n₂ n₃ f + gradSq₂ n₁ n₂ n₃ f + gradSq₃ n₁ n₂ n₃ f) / 3) ^ 3 := by
        linarith
    _ = 4096 / 27 * (gradSq₁ n₁ n₂ n₃ f + gradSq₂ n₁ n₂ n₃ f + gradSq₃ n₁ n₂ n₃ f) ^ 3 := by
        ring

end OrientedLines
