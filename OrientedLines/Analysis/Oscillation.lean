module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The trial expansion of `(trial)` and the oscillation of a character

Lemma 4.7 corrects an admissible pair cell by cell and then expands the resulting energy,

`∑_Q (|Q|/|U|)‖Y_Q + E_Q - D_Q‖²_Q
   = ∑_Q (|Q|/|U|)[‖Y_Q‖²_Q + 2⟨Y_Q,E_Q⟩_Q - 2⟨Y_Q,D_Q⟩_Q + ‖E_Q - D_Q‖²_Q]`,

which is the display `(trial)`. The expansion is the polarisation identity in an inner product
space, and is proved here term by term.

The error `E_Q` is then estimated in `(oscerr)` by the observation that *a translation by
`x - y` multiplies the Fourier coefficient by `e^{iξ·(x-y)} - 1`, whose absolute value is at
most `C|x-y|/ρ`*. The bound behind that observation is `‖e^{iθ} - 1‖ ≤ |θ|`, proved here both
for the real pair `(cos θ - 1, sin θ)` that Parseval sees and for the complex exponential.

## Main results

* `OrientedLines.Analysis.norm_add_sub_sq`: the expansion `(trial)`.
* `OrientedLines.Analysis.norm_add_sq_le_of_pos`: Young's inequality, the step before
  `(matbounds)`.
* `OrientedLines.Analysis.sq_character_sub_one_le`: the oscillation in real form.
* `OrientedLines.Analysis.norm_exp_mul_I_sub_one_le`: the same for `e^{iθ} - 1`.
-/

@[expose] public section

namespace OrientedLines.Analysis

open RealInnerProductSpace

/-! ### The expansion `(trial)` -/

/-- **the expansion `(trial)`**: correcting a field by `E - D` changes its energy by the two
cross terms and the energy of the correction. -/
theorem norm_add_sub_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y E D : H) :
    ‖Y + E - D‖ ^ 2
      = ‖Y‖ ^ 2 + 2 * ⟪Y, E⟫ - 2 * ⟪Y, D⟫ + ‖E - D‖ ^ 2 := by
  have h : Y + E - D = Y + (E - D) := by abel
  rw [h, norm_add_sq_real, inner_sub_right]
  ring

/-- **Young's inequality in an inner product space**, the step before `(matbounds)`: a
perturbation of a field costs a factor `1 + η` on the field and `1 + η⁻¹` on the perturbation. -/
theorem norm_add_sq_le_of_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {η : ℝ} (hη : 0 < η) (a c : H) :
    ‖a + c‖ ^ 2 ≤ (1 + η) * ‖a‖ ^ 2 + (1 + η⁻¹) * ‖c‖ ^ 2 := by
  have hkey : 2 * (‖a‖ * ‖c‖) ≤ η * ‖a‖ ^ 2 + η⁻¹ * ‖c‖ ^ 2 := by
    rw [← sub_nonneg]
    have key : η * ‖a‖ ^ 2 + η⁻¹ * ‖c‖ ^ 2 - 2 * (‖a‖ * ‖c‖)
        = η⁻¹ * (η * ‖a‖ - ‖c‖) ^ 2 := by
      field_simp
      ring
    rw [key]
    positivity
  have hinner : ⟪ a, c ⟫ ≤ ‖a‖ * ‖c‖ := real_inner_le_norm a c
  rw [norm_add_sq_real]
  linarith

/-- the perturbation itself is controlled by its two halves. -/
theorem norm_sub_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : H) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_sub_le x y
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x - y)]

/-! ### The oscillation of a character -/

/-- **the oscillation of a character, in real form**: the squared modulus of `e^{iθ} - 1` is
`2(1 - cos θ)`, and that is at most `θ²`. -/
theorem sq_character_sub_one_le (θ : ℝ) :
    (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 ≤ θ ^ 2 := by
  have hpy := Real.sin_sq_add_cos_sq θ
  have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
  nlinarith

/-- **the oscillation of a character**: `‖e^{iθ} - 1‖ ≤ |θ|`. -/
theorem norm_exp_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (θ * Complex.I) - 1‖ ≤ |θ| := by
  have hre : (Complex.exp (θ * Complex.I) - 1).re = Real.cos θ - 1 := by
    rw [Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him : (Complex.exp (θ * Complex.I) - 1).im = Real.sin θ := by
    rw [Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsq : ‖Complex.exp (θ * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sq_abs]
    have := sq_character_sub_one_le θ
    nlinarith [this]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg θ) two_ne_zero).1 hsq

end OrientedLines.Analysis
