module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import OrientedLines.Discrete.Coarse

/-!
# The coarse-grained matrix

The `2d`-dimensional matrix `A(U)` of the manuscript, as a matrix indexed by
`Fin d ⊕ Fin d`: the matrix of the bilinear form of `OrientedLines.Discrete.Box.coarseBil`,
read through the identification of a datum `P = (p, q)` with a vector. Its quadratic form is
the infimum of `(energy)`, it is symmetric, and it is positive definite.

## Main results

* `OrientedLines.Discrete.Box.dotProduct_coarseMatrix`: `P · A(U) P` is the coarse-grained
  form, hence the infimum of `(energy)`.
* `OrientedLines.Discrete.Box.coarseMatrix_posDef`: `A(U)` is symmetric positive definite.
-/

@[expose] public section

open Matrix

namespace OrientedLines.Discrete

/-- a datum `(p, q)` as a vector indexed by `Fin d ⊕ Fin d` -/
noncomputable def datumEquiv (d : ℕ) : (Fin d ⊕ Fin d → ℝ) ≃ₗ[ℝ] Datum d :=
  LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin d) ℝ ℝ

namespace Box

variable {d : ℕ} (U : Box d)

/-- **the coarse-grained matrix `A(U)`** -/
noncomputable def coarseMatrix (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  LinearMap.BilinForm.toMatrix'
    ((U.coarseBil hU hσ κ).compl₁₂ (datumEquiv d).toLinearMap (datumEquiv d).toLinearMap)

theorem toBilin'_coarseMatrix (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) :
    Matrix.toBilin' (U.coarseMatrix hU hσ κ)
      = (U.coarseBil hU hσ κ).compl₁₂ (datumEquiv d).toLinearMap (datumEquiv d).toLinearMap :=
  LinearEquiv.symm_apply_apply _ _

/-- **`P · A(U) P` is the coarse-grained form**, so it is the infimum of `(energy)`. -/
theorem dotProduct_coarseMatrix (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (P : Fin d ⊕ Fin d → ℝ) :
    P ⬝ᵥ (U.coarseMatrix hU hσ κ *ᵥ P)
      = U.coarseForm σ κ (datumEquiv d P).1 (datumEquiv d P).2 := by
  rw [← Matrix.toBilin'_apply', U.toBilin'_coarseMatrix hU hσ κ,
    U.coarseForm_eq_coarseBil hU hσ κ]
  rfl

theorem coarseMatrix_isSymm (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) :
    (U.coarseMatrix hU hσ κ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, coarseMatrix, LinearMap.BilinForm.toMatrix'_apply,
    LinearMap.BilinForm.toMatrix'_apply]
  exact U.coarseBil_comm hU hσ κ _ _

/-- **`A(U)` is symmetric positive definite.** -/
theorem coarseMatrix_posDef (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) : (U.coarseMatrix hU hσ κ).PosDef := by
  have hherm : (U.coarseMatrix hU hσ κ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact U.coarseMatrix_isSymm hU hσ κ
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨hherm, fun P hP => ?_⟩
  have hstar : star P = P := rfl
  rw [hstar, U.dotProduct_coarseMatrix hU hσ κ P]
  refine U.coarseForm_pos hsize hσ κ (P := datumEquiv d P) fun h => hP ?_
  have := congrArg (datumEquiv d).symm h
  rwa [LinearEquiv.symm_apply_apply, map_zero] at this

end Box

end OrientedLines.Discrete
