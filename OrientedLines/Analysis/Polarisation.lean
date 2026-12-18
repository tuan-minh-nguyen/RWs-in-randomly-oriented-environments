module

public import OrientedLines.Analysis.BlockSymmetry

/-!
# Polarisation on the coordinate data

Lemma `matbounds` closes by passing from scalar estimates to a matrix estimate:

> The trial fields depend linearly on `c`, so their energies form a quadratic matrix.
> Polarization on the six coordinate data and their pairwise sums bounds its operator norm by
> a fixed multiple of the corresponding scalar estimates.

That passage is proved here. Polarisation expresses an entry of a symmetric form by the three
diagonal values at the two basis vectors and at their sum, so a bound on the quadratic form at
the coordinate data and at their pairwise sums bounds every entry by `3/2` of it; expanding in
the basis then bounds the form itself.

## Main results

* `OrientedLines.Analysis.two_mul_apply_eq`: the polarisation identity.
* `OrientedLines.Analysis.abs_apply_single_le`: hence a bound on every entry.
* `OrientedLines.Analysis.abs_apply_le`: hence a bound on the form.
-/

@[expose] public section

namespace OrientedLines.Analysis

variable {d : ℕ} {M : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ}

/-- **polarisation**: twice an entry of a symmetric form is the value at the sum less the two
values at the summands. -/
theorem two_mul_apply_eq (hsymm : ∀ v w, M v w = M w v) (a b : Fin d → ℝ) :
    2 * M a b = M (a + b) (a + b) - M a a - M b b := by
  simp only [map_add, LinearMap.add_apply]
  rw [hsymm b a]
  ring

/-- **every entry is bounded** by the values of the quadratic form at the coordinate data and
at their pairwise sums. -/
theorem abs_apply_single_le (hsymm : ∀ v w, M v w = M w v) {m : ℝ}
    (hdiag : ∀ i : Fin d, |M (Pi.single i 1) (Pi.single i 1)| ≤ m)
    (hpair : ∀ i j : Fin d,
      |M (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 + Pi.single j 1)| ≤ m)
    (i j : Fin d) : |M (Pi.single i 1) (Pi.single j 1)| ≤ 3 * m / 2 := by
  have h := two_mul_apply_eq hsymm (Pi.single i (1:ℝ)) (Pi.single j 1)
  have d1 := abs_le.1 (hdiag i)
  have d2 := abs_le.1 (hdiag j)
  have d3 := abs_le.1 (hpair i j)
  rw [abs_le]
  constructor <;> linarith [h]

theorem apply_eq_sum (v w : Fin d → ℝ) :
    M v w = ∑ i, ∑ j, v i * w j * M (Pi.single i 1) (Pi.single j 1) := by
  classical
  have hbasis : ∀ u : Fin d → ℝ, u = ∑ i, u i • (Pi.single i (1:ℝ)) := by
    intro u
    funext k
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [fun h : b = k => hb h])
      (fun h => absurd (Finset.mem_univ k) h)]
    simp
  calc M v w = ∑ j, w j * M v (Pi.single j 1) := by
        conv_lhs => rw [hbasis w]
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ j, w j * ∑ i, v i * M (Pi.single i 1) (Pi.single j 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        conv_lhs => rw [hbasis v]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = ∑ j, ∑ i, v i * w j * M (Pi.single i 1) (Pi.single j 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, ∑ j, v i * w j * M (Pi.single i 1) (Pi.single j 1) := Finset.sum_comm

/-- **the form itself is bounded** by the same multiple, times the `ℓ¹` norms. -/
theorem abs_apply_le (hsymm : ∀ v w, M v w = M w v) {m : ℝ}
    (hdiag : ∀ i : Fin d, |M (Pi.single i 1) (Pi.single i 1)| ≤ m)
    (hpair : ∀ i j : Fin d,
      |M (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 + Pi.single j 1)| ≤ m)
    (v w : Fin d → ℝ) :
    |M v w| ≤ 3 * m / 2 * ((∑ i, |v i|) * ∑ j, |w j|) := by
  classical
  calc |M v w| = |∑ i, ∑ j, v i * w j * M (Pi.single i 1) (Pi.single j 1)| := by
        rw [apply_eq_sum]
    _ ≤ ∑ i, ∑ j, |v i * w j * M (Pi.single i 1) (Pi.single j 1)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |v i| * |w j| * (3 * m / 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_apply_single_le hsymm hdiag hpair i j)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = 3 * m / 2 * ((∑ i, |v i|) * ∑ j, |w j|) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

end OrientedLines.Analysis
