module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Symmetric forms invariant under reflections and permutations

Proposition 2.2 of the manuscript reads off the shape of the expected coarse-grained matrices
from their invariance: a reflection of one coordinate kills the entries off the diagonal, and
a permutation of two coordinates makes the corresponding diagonal entries equal. Both steps
are linear algebra about a symmetric bilinear form, and are proved here for any form with
those invariances, whatever the invariances come from.

## Main results

* `OrientedLines.Analysis.two_mul_apply_eq_quadratic`: polarisation.
* `OrientedLines.Analysis.apply_eq_of_quadratic_invariant`: a quadratic invariance is a
  bilinear one, by polarisation.
* `OrientedLines.Analysis.apply_single_eq_zero_of_signFlip`: the entries off the diagonal
  vanish.
* `OrientedLines.Analysis.apply_single_eq_of_permAct`: the diagonal entries are equal.
-/

@[expose] public section

namespace OrientedLines.Analysis

variable {d : ℕ}

/-- the reflection of one coordinate -/
def signFlip (i : Fin d) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun v := fun k => if k = i then -v k else v k
  map_add' v w := by
    funext k
    by_cases h : k = i
    · simp [h]
      ring
    · simp [h]
  map_smul' c v := by
    funext k
    by_cases h : k = i <;> simp [h]

@[simp] theorem signFlip_apply (i : Fin d) (v : Fin d → ℝ) (k : Fin d) :
    signFlip i v k = if k = i then -v k else v k :=
  rfl

/-- the action of a permutation of the coordinates -/
def permAct (τ : Equiv.Perm (Fin d)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun v := fun k => v (τ k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem permAct_apply (τ : Equiv.Perm (Fin d)) (v : Fin d → ℝ) (k : Fin d) :
    permAct τ v k = v (τ k) :=
  rfl

variable {M : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ}

/-- **polarisation**: a symmetric bilinear form is recovered from its quadratic form.  This is
the step the manuscript takes when it polarises `(comm)` for two gradients. -/
theorem two_mul_apply_eq_quadratic (hsymm : ∀ v w, M v w = M w v) (a b : Fin d → ℝ) :
    2 * M a b = M (a + b) (a + b) - M a a - M b b := by
  simp only [map_add, LinearMap.add_apply]
  rw [hsymm b a]
  ring

/-- **a quadratic invariance is a bilinear one**, by polarisation. -/
theorem apply_eq_of_quadratic_invariant (hsymm : ∀ v w, M v w = M w v)
    {F : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)} (hinv : ∀ v, M (F v) (F v) = M v v)
    (v w : Fin d → ℝ) : M (F v) (F w) = M v w := by
  have hpol : ∀ a b : Fin d → ℝ, 2 * M a b = M (a + b) (a + b) - M a a - M b b :=
    two_mul_apply_eq_quadratic hsymm
  have h1 := hpol (F v) (F w)
  have h2 := hpol v w
  rw [← map_add, hinv (v + w), hinv v, hinv w] at h1
  linarith

/-- **the entries off the diagonal vanish** for a form invariant under the reflection of one
coordinate. -/
theorem apply_single_eq_zero_of_signFlip (hsymm : ∀ v w, M v w = M w v) {i j : Fin d}
    (hinv : ∀ v, M (signFlip i v) (signFlip i v) = M v v) (hij : j ≠ i) :
    M (Pi.single i 1) (Pi.single j 1) = 0 := by
  classical
  have hbil := apply_eq_of_quadratic_invariant hsymm hinv (Pi.single i 1) (Pi.single j 1)
  have hi : signFlip i (Pi.single i (1 : ℝ)) = -Pi.single i 1 := by
    funext k
    by_cases h : k = i
    · subst h
      simp
    · simp [h]
  have hj : signFlip i (Pi.single j (1 : ℝ)) = Pi.single j 1 := by
    funext k
    by_cases h : k = i
    · subst h
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · simp [h]
  rw [hi, hj, map_neg, LinearMap.neg_apply] at hbil
  linarith

/-- **the diagonal entries are equal** for a form invariant under a permutation of the
coordinates that exchanges them. -/
theorem apply_single_eq_of_permAct {τ : Equiv.Perm (Fin d)} {i j : Fin d}
    (hinv : ∀ v, M (permAct τ v) (permAct τ v) = M v v) (hτ : τ j = i) :
    M (Pi.single i 1) (Pi.single i 1) = M (Pi.single j 1) (Pi.single j 1) := by
  classical
  have hperm : permAct τ (Pi.single i (1 : ℝ)) = Pi.single j 1 := by
    funext k
    by_cases h : k = j
    · subst h
      simp [hτ]
    · have hne : τ k ≠ i := by
        rw [← hτ]
        exact fun hc => h (τ.injective hc)
      simp [h, Pi.single_eq_of_ne hne]
  have := hinv (Pi.single i 1)
  rw [hperm] at this
  exact this.symm

end OrientedLines.Analysis
