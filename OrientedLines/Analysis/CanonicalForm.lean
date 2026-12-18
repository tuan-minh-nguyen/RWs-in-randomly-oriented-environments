module

public import OrientedLines.Analysis.Polarisation

/-!
# The shape `(canon)` of an invariant form

Proposition 2.4 determines the expected pure-flux block from three symmetries of the line
environments. Reflection in an axis kills the entries off the diagonal; permutation of two
oriented axes makes their diagonal entries equal; and the free-direction identity fixes the
remaining entries at `ν⁻¹`. The conclusion `(canon)` is that the expected matrix is

`diag(s̄ I_{d_fix}, ŝ⁻¹)`,  `ŝ = diag(s̄ I_{d_fix}, ν I_{3-d_fix})`.

`OrientedLines.Analysis.BlockSymmetry` proves the three transfers at the level of a bilinear
form. This file assembles them: a symmetric form all of whose off-diagonal entries vanish *is*
the diagonal form, and under the symmetries of the proposition that diagonal is constant on the
oriented block and constant on the free block.

## Main results

* `OrientedLines.Analysis.diagEntry`: the diagonal of a form in the standard basis.
* `OrientedLines.Analysis.apply_eq_sum_diag`: a form with no off-diagonal entries is diagonal.
* `OrientedLines.Analysis.apply_eq_sum_diag_of_signFlip`: reflection invariance suffices.
* `OrientedLines.Analysis.diagEntry_eq_of_swap`: two oriented entries agree.
* `OrientedLines.Analysis.apply_eq_canon`: the shape `(canon)` itself.
-/

@[expose] public section

namespace OrientedLines.Analysis

open Finset

variable {d : ℕ} {M : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ}

/-- the diagonal of a form in the standard basis. -/
def diagEntry (M : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ) (i : Fin d) : ℝ :=
  M (Pi.single i 1) (Pi.single i 1)

/-- **a form with no off-diagonal entries is the diagonal form**. -/
theorem apply_eq_sum_diag (hoff : ∀ i j : Fin d, i ≠ j → M (Pi.single i 1) (Pi.single j 1) = 0)
    (v w : Fin d → ℝ) : M v w = ∑ i, diagEntry M i * (v i * w i) := by
  classical
  rw [apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun b _ hb => by rw [hoff i b (Ne.symm hb)]; ring)
    (fun h => absurd (Finset.mem_univ i) h)]
  rw [diagEntry]
  ring

/-- **reflection invariance alone makes a symmetric form diagonal**. -/
theorem apply_eq_sum_diag_of_signFlip (hsymm : ∀ v w, M v w = M w v)
    (hflip : ∀ (i : Fin d) v, M (signFlip i v) (signFlip i v) = M v v) (v w : Fin d → ℝ) :
    M v w = ∑ i, diagEntry M i * (v i * w i) :=
  apply_eq_sum_diag
    (fun _ _ hij => apply_single_eq_zero_of_signFlip hsymm (hflip _) (Ne.symm hij)) v w

/-- **two diagonal entries agree** when their transposition is a symmetry. -/
theorem diagEntry_eq_of_swap {i j : Fin d}
    (hinv : ∀ v, M (permAct (Equiv.swap i j) v) (permAct (Equiv.swap i j) v) = M v v) :
    diagEntry M i = diagEntry M j :=
  apply_single_eq_of_permAct hinv (Equiv.swap_apply_right i j)

/-- **the shape `(canon)`**: a symmetric form invariant under every reflection, with diagonal
entry `c` on the oriented directions and `n` on the free ones, splits into the two blocks. -/
theorem apply_eq_canon {dfix : ℕ} {c n : ℝ} (hsymm : ∀ v w, M v w = M w v)
    (hflip : ∀ (i : Fin d) v, M (signFlip i v) (signFlip i v) = M v v)
    (hor : ∀ i : Fin d, (i : ℕ) < dfix → diagEntry M i = c)
    (hfree : ∀ i : Fin d, dfix ≤ (i : ℕ) → diagEntry M i = n) (v w : Fin d → ℝ) :
    M v w = c * ∑ i ∈ univ.filter fun i : Fin d => (i : ℕ) < dfix, v i * w i
      + n * ∑ i ∈ univ.filter fun i : Fin d => ¬ (i : ℕ) < dfix, v i * w i := by
  classical
  rw [apply_eq_sum_diag_of_signFlip hsymm hflip,
    ← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin d => (i : ℕ) < dfix)
      (fun i => diagEntry M i * (v i * w i)),
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by
      rw [hor i (Finset.mem_filter.1 hi).2]
  · exact Finset.sum_congr rfl fun i hi => by
      rw [hfree i (not_lt.1 (Finset.mem_filter.1 hi).2)]

end OrientedLines.Analysis
