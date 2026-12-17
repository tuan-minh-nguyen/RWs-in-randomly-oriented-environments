module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Grids on an interval and the additivity of the weights

A grid is a strictly increasing finite sequence of cut points `c 0 < c 1 < ⋯ < c m` of `ℤ`.
It is one axis of the aligned rectangular partitions of the manuscript, whose cells "have
disjoint interiors and share a common grid".

The weight of a point `t` in the cell `[c j, c (j+1)]` is one half when `t` is an endpoint,
one when `t` lies strictly inside, and zero when `t` is outside. The manuscript's statement
that "for every vertex, edge, or plaquette, the sum of its weights over the cells containing
it equals its weight in `U`" factorises over the axes, and on one axis it is
`Grid.sum_cellWeight` here: the weights of a point of `[c 0, c m]` add up to one half at an
endpoint of the whole interval and to one inside it, whatever the cut points are.

The proof is a telescoping: twice the weight in the cell `j` is `D j - D (j+1)`, where
`D j = [c j ≤ t] + [c j < t]`.
-/

@[expose] public section

namespace OrientedLines.Discrete

/-- a grid of `m` cells on `[c 0, c m]` -/
structure Grid where
  /-- the number of cells -/
  m : ℕ
  /-- the cut points -/
  c : ℕ → ℤ
  /-- the cut points increase -/
  lt : ∀ k, k < m → c k < c (k + 1)

namespace Grid

variable (g : Grid)

theorem c_le_c {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ g.m) : g.c j ≤ g.c k := by
  induction k with
  | zero => simp_all
  | succ n ih =>
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · exact le_trans (ih (Nat.lt_succ_iff.1 h) (Nat.le_of_succ_le hk))
        (le_of_lt (g.lt n (Nat.lt_of_succ_le hk)))
    · have : j = n + 1 := le_antisymm hjk h
      simp [this]

theorem c_lt_c {j k : ℕ} (hjk : j < k) (hk : k ≤ g.m) : g.c j < g.c k :=
  lt_of_lt_of_le (g.lt j (lt_of_lt_of_le hjk hk)) (g.c_le_c hjk hk)

/-- the weight of `t` in the cell `[c j, c (j+1)]`: one half at an endpoint, one strictly
inside, zero outside -/
noncomputable def cellWeight (t : ℤ) (j : ℕ) : ℝ :=
  if g.c j ≤ t ∧ t ≤ g.c (j + 1) then (if t = g.c j ∨ t = g.c (j + 1) then 1 / 2 else 1) else 0

/-- the telescoping quantity `[c j ≤ t] + [c j < t]` -/
noncomputable def tel (t : ℤ) (j : ℕ) : ℝ :=
  (if g.c j ≤ t then 1 else 0) + (if g.c j < t then 1 else 0)

/-- twice the weight in a cell is the decrease of `tel` across it -/
theorem two_cellWeight_eq (t : ℤ) {j : ℕ} (hj : j < g.m) :
    2 * g.cellWeight t j = g.tel t j - g.tel t (j + 1) := by
  have hlt : g.c j < g.c (j + 1) := g.lt j hj
  unfold cellWeight tel
  rcases lt_trichotomy t (g.c j) with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
    ring
  · subst h
    rw [if_pos ⟨le_refl _, le_of_lt hlt⟩, if_pos (Or.inl rfl), if_pos (le_refl _),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  · rcases lt_trichotomy t (g.c (j + 1)) with h' | h' | h'
    · rw [if_pos ⟨le_of_lt h, le_of_lt h'⟩, if_neg (by omega), if_pos (le_of_lt h),
        if_pos h, if_neg (by omega), if_neg (by omega)]
      ring
    · subst h'
      rw [if_pos ⟨le_of_lt h, le_refl _⟩, if_pos (Or.inr rfl), if_pos (le_of_lt h),
        if_pos h, if_pos (le_refl _), if_neg (by omega)]
      ring
    · rw [if_neg (by omega), if_pos (le_of_lt h), if_pos h, if_pos (le_of_lt h'),
        if_pos h']
      ring

/-- **the weights of a point add up over the cells of a grid**: one half at an endpoint of
the whole interval, one strictly inside. -/
theorem sum_cellWeight (hmpos : 0 < g.m) {t : ℤ} (h0 : g.c 0 ≤ t) (hm : t ≤ g.c g.m) :
    ∑ j ∈ Finset.range g.m, g.cellWeight t j
      = if t = g.c 0 ∨ t = g.c g.m then 1 / 2 else 1 := by
  have hsum : ∑ j ∈ Finset.range g.m, 2 * g.cellWeight t j
      = g.tel t 0 - g.tel t g.m := by
    rw [Finset.sum_congr rfl fun j hj => g.two_cellWeight_eq t (Finset.mem_range.1 hj)]
    exact Finset.sum_range_sub' (g.tel t) g.m
  rw [← Finset.mul_sum] at hsum
  have hc0m : g.c 0 < g.c g.m := g.c_lt_c hmpos (le_refl _)
  unfold tel at hsum
  by_cases hlow : t = g.c 0
  · subst hlow
    rw [if_pos (Or.inl rfl)]
    rw [if_pos (le_refl _), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hsum
    linarith
  by_cases hhigh : t = g.c g.m
  · subst hhigh
    rw [if_pos (Or.inr rfl)]
    rw [if_pos h0, if_pos (by omega), if_pos (le_refl _), if_neg (by omega)] at hsum
    linarith
  · rw [if_neg (by tauto)]
    rw [if_pos h0, if_pos (by omega), if_neg (by omega), if_neg (by omega)] at hsum
    linarith

/-! ### Edges -/

/-- one when the edge from `t` to `t + 1` lies in the cell `j`, zero otherwise -/
noncomputable def edgeIndicator (t : ℤ) (j : ℕ) : ℝ :=
  if g.c j ≤ t ∧ t + 1 ≤ g.c (j + 1) then 1 else 0

/-- the edge indicator is the decrease of `[c j ≤ t]` across the cell -/
theorem edgeIndicator_eq (t : ℤ) {j : ℕ} (hj : j < g.m) :
    g.edgeIndicator t j
      = (if g.c j ≤ t then 1 else 0) - (if g.c (j + 1) ≤ t then (1 : ℝ) else 0) := by
  have hlt : g.c j < g.c (j + 1) := g.lt j hj
  unfold edgeIndicator
  by_cases h1 : g.c j ≤ t
  · by_cases h2 : t + 1 ≤ g.c (j + 1)
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_neg (by omega)]
      ring
    · rw [if_neg (by omega), if_pos h1, if_pos (by omega)]
      ring
  · rw [if_neg (by omega), if_neg h1, if_neg (by omega)]
    ring

/-- **an edge of the interval lies in exactly one cell of the grid.** -/
theorem sum_edgeIndicator {t : ℤ} (h0 : g.c 0 ≤ t)
    (hm : t + 1 ≤ g.c g.m) : ∑ j ∈ Finset.range g.m, g.edgeIndicator t j = 1 := by
  rw [Finset.sum_congr rfl fun j hj => g.edgeIndicator_eq t (Finset.mem_range.1 hj)]
  rw [Finset.sum_range_sub' (fun j => if g.c j ≤ t then (1 : ℝ) else 0) g.m]
  rw [if_pos h0, if_neg (by omega)]
  ring

end Grid

end OrientedLines.Discrete
