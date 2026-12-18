module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Stability of a minimiser under a nilpotent change of variables

Proposition 3.2 restricts the line variables to an enlarged transverse projection of a cell.
In the transformed coordinates the restriction changes the problem by `I + B` with `B² = 0`,
and the step of the proof that converts a bound on `‖B‖` into a bound on the change of the
minimiser is pure linear algebra on an inner product space.

Writing `T = I + B` and `Y` for the original minimiser, the restricted minimiser is
`T(Y + z)` with `z` in the variation space, and its Euler equation says that `T(Y+z)` pairs
with `T v` exactly as `Y` pairs with `v`. Testing at `v = z` and using `T⁻¹ = I - B`, which
is where `B² = 0` enters, gives

`‖z‖ ≤ (1+‖B‖)² (2‖B‖+‖B‖²) ‖Y‖`,  `‖T(Y+z) - Y‖ ≤ 3 ‖B‖ (1+‖B‖)⁴ ‖Y‖`,

the display `(stable)` of the manuscript before its moments are taken.

## Main results

* `OrientedLines.Analysis.shearOp`: the map `I + B`.
* `OrientedLines.Analysis.norm_le_of_euler`: the bound on the correction `z`.
* `OrientedLines.Analysis.norm_sub_le_of_euler`: the bound on the change of the minimiser.
* `OrientedLines.Analysis.shearOp_apply_sub` and `OrientedLines.Analysis.sub_shearOp_apply`:
  the inverse of `I + B` is `I - B`, which is the identity `(I + sL_b)^{-1} = I - sL_b` of
  `(Lb)`.
* `OrientedLines.Analysis.blockLower_apply_self`: the operators of `(Lb)` are nilpotent,
  being strictly block lower triangular.
-/

@[expose] public section

namespace OrientedLines.Analysis

open RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- the change of variables `I + B` -/
noncomputable def shearOp (B : H →L[ℝ] H) : H →L[ℝ] H := ContinuousLinearMap.id ℝ H + B

@[simp] theorem shearOp_apply (B : H →L[ℝ] H) (x : H) : shearOp B x = x + B x := rfl

theorem norm_shearOp_apply_le (B : H →L[ℝ] H) (x : H) :
    ‖shearOp B x‖ ≤ (1 + ‖B‖) * ‖x‖ := by
  calc ‖shearOp B x‖ = ‖x + B x‖ := rfl
    _ ≤ ‖x‖ + ‖B x‖ := norm_add_le _ _
    _ ≤ ‖x‖ + ‖B‖ * ‖x‖ := by gcongr; exact B.le_opNorm x
    _ = (1 + ‖B‖) * ‖x‖ := by ring

/-- **`I - B` inverts `I + B`** when `B² = 0`, so the change of variables does not shrink
lengths by more than `1 + ‖B‖`. -/
theorem norm_le_norm_shearOp (B : H →L[ℝ] H) (hB : ∀ x, B (B x) = 0) (x : H) :
    ‖x‖ ≤ (1 + ‖B‖) * ‖shearOp B x‖ := by
  have hinv : shearOp B x - B (shearOp B x) = x := by
    show x + B x - B (x + B x) = x
    rw [map_add, hB x]
    abel
  calc ‖x‖ = ‖shearOp B x - B (shearOp B x)‖ := by rw [hinv]
    _ ≤ ‖shearOp B x‖ + ‖B (shearOp B x)‖ := norm_sub_le _ _
    _ ≤ ‖shearOp B x‖ + ‖B‖ * ‖shearOp B x‖ := by gcongr; exact B.le_opNorm _
    _ = (1 + ‖B‖) * ‖shearOp B x‖ := by ring

variable {B : H →L[ℝ] H} {Y z : H}

/-- **the bound on the correction**: the Euler equation tested at the correction itself. -/
theorem norm_le_of_euler (hB : ∀ x, B (B x) = 0)
    (heuler : ⟪shearOp B (Y + z), shearOp B z⟫ = ⟪Y, z⟫) :
    ‖z‖ ≤ (1 + ‖B‖) ^ 2 * (2 * ‖B‖ + ‖B‖ ^ 2) * ‖Y‖ := by
  have hBnn : (0:ℝ) ≤ ‖B‖ := norm_nonneg B
  -- expand the Euler equation
  have hexp : ‖shearOp B z‖ ^ 2
      = -⟪Y, B z⟫ - ⟪B Y, z⟫ - ⟪B Y, B z⟫ := by
    have h1 : ⟪shearOp B (Y + z), shearOp B z⟫
        = ⟪shearOp B Y, shearOp B z⟫ + ⟪shearOp B z, shearOp B z⟫ := by
      rw [show shearOp B (Y + z) = shearOp B Y + shearOp B z from map_add _ _ _,
        inner_add_left]
    have h2 : ⟪shearOp B Y, shearOp B z⟫
        = ⟪Y, z⟫ + ⟪Y, B z⟫ + ⟪B Y, z⟫ + ⟪B Y, B z⟫ := by
      show ⟪Y + B Y, z + B z⟫ = _
      rw [inner_add_left, inner_add_right, inner_add_right]
      ring
    rw [h1, h2] at heuler
    rw [← real_inner_self_eq_norm_sq]
    linarith [heuler]
  -- bound the right-hand side
  have hbd : ‖shearOp B z‖ ^ 2 ≤ (2 * ‖B‖ + ‖B‖ ^ 2) * ‖Y‖ * ‖z‖ := by
    have e1 : |⟪Y, B z⟫| ≤ ‖Y‖ * (‖B‖ * ‖z‖) := by
      calc |⟪Y, B z⟫| ≤ ‖Y‖ * ‖B z‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖Y‖ * (‖B‖ * ‖z‖) := by gcongr; exact B.le_opNorm z
    have e2 : |⟪B Y, z⟫| ≤ (‖B‖ * ‖Y‖) * ‖z‖ := by
      calc |⟪B Y, z⟫| ≤ ‖B Y‖ * ‖z‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖B‖ * ‖Y‖) * ‖z‖ := by gcongr; exact B.le_opNorm Y
    have e3 : |⟪B Y, B z⟫| ≤ (‖B‖ * ‖Y‖) * (‖B‖ * ‖z‖) := by
      calc |⟪B Y, B z⟫| ≤ ‖B Y‖ * ‖B z‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖B‖ * ‖Y‖) * (‖B‖ * ‖z‖) := by
            gcongr
            · exact B.le_opNorm Y
            · exact B.le_opNorm z
    rw [hexp]
    have a1 := abs_le.1 e1
    have a2 := abs_le.1 e2
    have a3 := abs_le.1 e3
    nlinarith [a1.1, a2.1, a3.1]
  -- combine with the lower bound on the shear
  rcases eq_or_lt_of_le (norm_nonneg z) with hz | hz
  · rw [← hz]
    positivity
  · have hlow := norm_le_norm_shearOp B hB z
    have hsq : ‖z‖ ^ 2 ≤ (1 + ‖B‖) ^ 2 * ‖shearOp B z‖ ^ 2 := by
      have := norm_nonneg (shearOp B z)
      nlinarith [hlow]
    have : ‖z‖ ^ 2 ≤ (1 + ‖B‖) ^ 2 * ((2 * ‖B‖ + ‖B‖ ^ 2) * ‖Y‖ * ‖z‖) := by
      nlinarith [hbd, sq_nonneg (1 + ‖B‖)]
    nlinarith [this, hz]

/-- **the bound on the change of the minimiser**, the display `(stable)`. -/
theorem norm_sub_le_of_euler (hB : ∀ x, B (B x) = 0)
    (heuler : ⟪shearOp B (Y + z), shearOp B z⟫ = ⟪Y, z⟫) :
    ‖shearOp B (Y + z) - Y‖ ≤ 3 * ‖B‖ * (1 + ‖B‖) ^ 4 * ‖Y‖ := by
  have hBnn : (0:ℝ) ≤ ‖B‖ := norm_nonneg B
  have hYnn : (0:ℝ) ≤ ‖Y‖ := norm_nonneg Y
  have hz := norm_le_of_euler hB heuler
  have hsplit : shearOp B (Y + z) - Y = B Y + shearOp B z := by
    show Y + z + B (Y + z) - Y = B Y + (z + B z)
    rw [map_add]
    abel
  calc ‖shearOp B (Y + z) - Y‖ = ‖B Y + shearOp B z‖ := by rw [hsplit]
    _ ≤ ‖B Y‖ + ‖shearOp B z‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ‖Y‖ + (1 + ‖B‖) * ‖z‖ := by
        gcongr
        · exact B.le_opNorm Y
        · exact norm_shearOp_apply_le B z
    _ ≤ ‖B‖ * ‖Y‖
        + (1 + ‖B‖) * ((1 + ‖B‖) ^ 2 * (2 * ‖B‖ + ‖B‖ ^ 2) * ‖Y‖) := by gcongr
    _ ≤ 3 * ‖B‖ * (1 + ‖B‖) ^ 4 * ‖Y‖ := by
        have hcoef : ‖B‖ + (1 + ‖B‖) * ((1 + ‖B‖) ^ 2 * (2 * ‖B‖ + ‖B‖ ^ 2))
            ≤ 3 * ‖B‖ * (1 + ‖B‖) ^ 4 := by
          nlinarith [pow_nonneg hBnn 2, pow_nonneg hBnn 3, pow_nonneg hBnn 4,
            pow_nonneg hBnn 5, hBnn]
        nlinarith [hcoef, hYnn]

/-! ### The inverse of a shear, and where the nilpotency comes from -/

section Inverse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **the inverse of `I + B` is `I - B`** when `B² = 0`. -/
theorem shearOp_apply_sub {B : H →L[ℝ] H} (hB : ∀ x, B (B x) = 0) (x : H) :
    shearOp B (x - B x) = x := by
  rw [shearOp]
  simp only [add_apply, ContinuousLinearMap.id_apply, map_sub, hB x]
  abel

/-- and on the other side. -/
theorem sub_shearOp_apply {B : H →L[ℝ] H} (hB : ∀ x, B (B x) = 0) (x : H) :
    shearOp B x - B (shearOp B x) = x := by
  rw [shearOp]
  simp only [add_apply, ContinuousLinearMap.id_apply, map_add, hB x]
  abel

end Inverse

section Block

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- the strictly block lower triangular map `(x, y) ↦ (0, A x)`, the shape of the operators
`L_b` of `(Lb)`. -/
noncomputable def blockLower (A : V →L[ℝ] W) : (V × W) →L[ℝ] (V × W) :=
  (ContinuousLinearMap.inr ℝ V W).comp (A.comp (ContinuousLinearMap.fst ℝ V W))

@[simp] theorem blockLower_apply (A : V →L[ℝ] W) (p : V × W) :
    blockLower A p = (0, A p.1) := rfl

/-- **such an operator is nilpotent**, which is the hypothesis `L_bL_c = 0` of `(Lb)` in the
case `b = c`. -/
theorem blockLower_apply_self (A : V →L[ℝ] W) (p : V × W) :
    blockLower A (blockLower A p) = 0 := by
  simp

end Block

end OrientedLines.Analysis
