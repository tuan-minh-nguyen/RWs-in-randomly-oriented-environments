module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A single cutoff sequence for the one-direction proof

The initial terms are clipped to one. At large dyadic indices the
cutoff square is exactly (2^n/(n+1)^4).
-/

@[expose] public section
open Filter
open scoped Topology
namespace OrientedLines

/-- The cutoff radius used at time (2^n). -/
noncomputable def axialDyadicRadius (n : ℕ) : ℝ :=
  Real.sqrt (max 1 ((2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 4))

theorem axialDyadicRadius_sq (n : ℕ) :
    axialDyadicRadius n ^ 2 = max 1 ((2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 4) :=
  Real.sq_sqrt (zero_le_one.trans (le_max_left _ _))

theorem axialDyadicRadius_ge_one (n : ℕ) : 1 ≤ axialDyadicRadius n := by
  apply le_of_sq_le_sq _ (show 0 ≤ axialDyadicRadius n from Real.sqrt_nonneg _)
  rw [axialDyadicRadius_sq, one_pow]
  exact le_max_left _ _

theorem axialDyadicRadius_sq_lower (n : ℕ) :
    (2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 4 ≤ axialDyadicRadius n ^ 2 := by
  rw [axialDyadicRadius_sq]
  exact le_max_right _ _

theorem axialDyadicRadius_sq_corrector_bound (n : ℕ) :
    axialDyadicRadius n ^ 2 ≤ (2 : ℝ) ^ n / ((n : ℝ)+1) := by
  have hn : n + 1 ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have hn' : (n : ℝ)+1 ≤ 2^n := by exact_mod_cast hn
  rw [axialDyadicRadius_sq, max_le_iff]
  constructor
  · rw [le_div_iff₀ (by positivity), one_mul]
    exact hn'
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have h : 1 ≤ (n : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    calc
      (n : ℝ) + 1 = ((n : ℝ) + 1)^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ h (by decide)

private theorem eventually_dyadic_dominates_sixth :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)^6 ≤ 2^n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 6 (r := (2 : ℝ)) (by norm_num)
  have h' := (tendsto_const_nhds (x := (2 : ℝ))).mul (h.comp (tendsto_add_atTop_nat 1))
  have hh : Tendsto (fun n : ℕ => ((n : ℝ) + 1)^6 / (2 : ℝ)^n) atTop (𝓝 0) := by
    rw [mul_zero] at h'
    refine h'.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  filter_upwards [hh.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with n hn
  have h := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^n)).1 hn
  simpa using h.le

theorem eventually_axialDyadicRadius_sq_formula :
    ∀ᶠ n : ℕ in atTop, axialDyadicRadius n ^ 2 = (2 : ℝ)^n / ((n : ℝ)+1)^4 := by
  filter_upwards [eventually_dyadic_dominates_sixth] with n hn
  rw [axialDyadicRadius_sq, max_eq_right]
  rw [le_div_iff₀ (by positivity), one_mul]
  exact (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by decide : 4 ≤ 6)).trans hn

theorem eventually_axialDyadicRadius_sq_bounds :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)+1 ≤ axialDyadicRadius n ^ 2 ∧
      axialDyadicRadius n ^ 2 ≤ (2 : ℝ)^n / ((n : ℝ)+1)^2 := by
  filter_upwards [eventually_axialDyadicRadius_sq_formula, eventually_dyadic_dominates_sixth]
    with n hn h₆
  let S := (n : ℝ) + 1
  have hS : 1 ≤ S := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  have T₀ : 0 ≤ (2 : ℝ)^n := by positivity
  rw [hn]
  change S ≤ (2 : ℝ)^n / S^4 ∧ _
  constructor
  · rw [le_div_iff₀ (pow_pos hS₀ _)]
    calc
      S * S ^ 4 = S^5 := by ring
      _ ≤ S^6 := pow_le_pow_right₀ hS (by decide)
      _ ≤ _ := h₆
  · exact div_le_div_of_nonneg_left T₀ (pow_pos hS₀ _) (pow_le_pow_right₀ hS (by decide))

theorem tendsto_log_axialDyadicRadius :
    Tendsto (fun n : ℕ => Real.log (axialDyadicRadius n) / ((n : ℝ) + 1))
      atTop (𝓝 (Real.log 2 / 2)) := by
  have h₁ : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h₂ := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp h₁
  have h₃ : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ)+1)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_inv_atTop_zero).comp h₁)
    rw [sub_zero] at hh
    exact hh.congr fun n => by
      dsimp
      field_simp [show (n : ℝ)+1 ≠ 0 by positivity]
      ring
  have h := ((tendsto_const_nhds (x := Real.log 2 / 2)).mul h₃).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul h₂)
  rw [mul_one, mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_axialDyadicRadius_sq_formula] with n hn
  have hS : 0 < (n : ℝ)+1 := by positivity
  have hT : 0 < (2 : ℝ)^n := by positivity
  have hp : 0 < axialDyadicRadius n := zero_lt_one.trans_le (axialDyadicRadius_ge_one n)
  have he := congrArg Real.log hn
  rw [Real.log_pow, Real.log_div hT.ne' (pow_pos hS _).ne', Real.log_pow, Real.log_pow] at he
  change (Real.log 2 / 2) * ((n : ℝ) / ((n : ℝ)+1)) -
    2 * (Real.log ((n : ℝ)+1) / ((n : ℝ)+1)) =
    Real.log (axialDyadicRadius n) / ((n : ℝ)+1)
  field_simp [hS.ne']
  norm_num at he ⊢
  linarith only [he]

end OrientedLines
