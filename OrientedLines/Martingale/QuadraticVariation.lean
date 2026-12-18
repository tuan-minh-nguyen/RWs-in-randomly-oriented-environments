module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic

/-!
# The discrete quadratic variation, and its polarisation

Lemma `jumps` computes the brackets of the three coordinate martingales and obtains the cross
brackets by polarisation. For a discrete-time process the bracket is the sum of the squared
increments, so that identity is algebraic: the increment of a sum is the sum of the increments,
and the square of a sum exceeds the sum of the squares by twice the cross term.

Nothing here is probabilistic. The process is an arbitrary family indexed by time, and the
statements hold pointwise; the martingale property and the predictable compensator are what the
manuscript's estimates need beyond this, and are not proved here.

## Main results

* `OrientedLines.Martingale.two_mul_crossVar_eq`: the polarisation identity.
* `OrientedLines.Martingale.sq_sub_le_quadVar`: every squared jump is at most the bracket.
* `OrientedLines.Martingale.quadVar_mono`: the bracket increases with time.
-/

@[expose] public section

namespace OrientedLines.Martingale

open Finset

variable {Ω : Type*}

/-- the discrete quadratic variation: the sum of the squared increments -/
noncomputable def quadVar (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, (M (k + 1) ω - M k ω) ^ 2

/-- the discrete cross variation of two processes -/
noncomputable def crossVar (M N : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, (M (k + 1) ω - M k ω) * (N (k + 1) ω - N k ω)

theorem crossVar_self (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    crossVar M M n ω = quadVar M n ω :=
  Finset.sum_congr rfl fun _ _ => by rw [sq]

theorem crossVar_comm (M N : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    crossVar M N n ω = crossVar N M n ω :=
  Finset.sum_congr rfl fun _ _ => by ring

theorem quadVar_nonneg (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ quadVar M n ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **the polarisation identity**: twice the cross variation is the bracket of the sum less the
two brackets. -/
theorem two_mul_crossVar_eq (M N : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    2 * crossVar M N n ω
      = quadVar (fun k ω => M k ω + N k ω) n ω - quadVar M n ω - quadVar N n ω := by
  rw [quadVar, quadVar, quadVar, crossVar, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **every squared jump is at most the bracket**, the other terms being nonnegative. -/
theorem sq_sub_le_quadVar (M : ℕ → Ω → ℝ) {k n : ℕ} (hk : k < n) (ω : Ω) :
    (M (k + 1) ω - M k ω) ^ 2 ≤ quadVar M n ω :=
  Finset.single_le_sum (f := fun j => (M (j + 1) ω - M j ω) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.2 hk)

/-- **the bracket increases with time**. -/
theorem quadVar_mono (M : ℕ → Ω → ℝ) (ω : Ω) : Monotone fun n => quadVar M n ω := by
  intro m n hmn
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hmn)
    fun j _ _ => sq_nonneg _

end OrientedLines.Martingale
