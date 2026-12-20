module

public import OrientedLines.Model.MultiplierField
import OrientedLines.Analysis.FourierEnergy

/-!
# Quantitative moments of the real Fourier corrector

The three estimates in `(onevar)` of Section 6.3, with explicit constants.
-/

@[expose] public section

open MeasureTheory Set OrientedLines.Analysis

namespace OrientedLines

local instance positivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- All three bounds in `(onevar)` for the real sharp-cutoff corrector. -/
theorem realFourierCorrector_onevar {dfix : ℕ} (i : OrientedAxis dfix)
    {R : ℝ} (hR : 1 ≤ R) :
    let K := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ i.1} => by norm_num :
        ∀ _ : {j : Axis // j ≠ i.1}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le hR))
    let u := realFourierCorrector i K
    let E := ∑ j : {j : Axis // j ≠ i.1}, ‖transLp (unitVec j.1) u - u‖ ^ 2
    ‖u‖ ^ 2 ≤ Real.pi ^ 3 / 16 * R ^ 2 ∧
    (0 ≤ E - (2 / Real.pi) * Real.log R ∧ E - (2 / Real.pi) * Real.log R ≤ Real.pi ^ 2) ∧
    (∫ ω, (∑ j : {j : Axis // j ≠ i.1},
      |(transLp (unitVec j.1) u - u) ω| ^ 2) ^ 2 ∂environmentLaw dfix) ≤
      96 * Real.exp (1 / 2) * (2 / Real.pi + Real.pi ^ 2) ^ 2 * (1 + Real.log R) ^ 2 := by
  classical
  let J := {j : Axis // j ≠ i.1}
  have hJ : Fintype.card J = 2 := by
    change Fintype.card {j : Axis // ¬ j = i.1} = 2
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    decide
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hinv : 0 < R⁻¹ := inv_pos.mpr hp
  have ha : 0 < R⁻¹ ^ 2 := by positivity
  have hi : R⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hR
  have ha1 : R⁻¹ ^ 2 ≤ 1 := by nlinarith only [hi, hinv, mul_nonneg hinv.le (sub_nonneg.mpr hi)]
  have hsqrt : Real.sqrt (R⁻¹ ^ 2) = R⁻¹ := Real.sqrt_sq hinv.le
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : J => by norm_num : ∀ _ : J, 0 < (1 / 2 : ℝ)) hinv
  let u := realFourierCorrector i K
  let E := ∑ j : J, ‖transLp (unitVec j.1) u - u‖ ^ 2
  have hK : ∀ θ, -θ ∈ K.set ↔ θ ∈ K.set :=
    ballComplCutoff_neg_mem _ hinv
  have hK' : ballComplCutoff (T := 2 * Real.pi)
    (fun _ : J => by norm_num : ∀ _ : J, 0 < (1 / 2 : ℝ)) (Real.sqrt_pos.2 ha) = K := by
    unfold K
    have hr : (⟨Real.sqrt (R⁻¹ ^ 2), Real.sqrt_pos.2 ha⟩ : {r : ℝ // 0 < r}) =
        ⟨R⁻¹, hinv⟩ := Subtype.ext hsqrt
    exact congrArg (fun r : {r : ℝ // 0 < r} =>
      ballComplCutoff (T := 2 * Real.pi)
        (fun _ : J => by norm_num : ∀ _ : J, 0 < (1 / 2 : ℝ)) r.2) hr
  have hlog : Real.pi⁻¹ * Real.log (1 / (R⁻¹ ^ 2)) =
      (2 / Real.pi) * Real.log R := by
    rw [one_div, ← inv_pow, inv_inv, Real.log_pow]
    ring
  have hgrad := cutoff_gradientEnergy hJ ha ha1
  dsimp only at hgrad
  rw [hK', hlog, ← sum_norm_sq_realFourierCorrector_grad K hK] at hgrad
  have hgrad' : 0 ≤ E - (2 / Real.pi) * Real.log R ∧
      E - (2 / Real.pi) * Real.log R ≤ Real.pi ^ 2 := hgrad
  have hnorm := cutoff_inverseEnergy_le hJ ha ha1
  dsimp only at hnorm
  rw [hK', ← inv_pow, inv_inv] at hnorm
  have heq : (fun θ => ‖inverseCutMul K θ‖ ^ 2) =
      K.set.indicator (fun θ => (denom (fun _ => (1 / 2 : ℝ)) θ)⁻¹ ^ 2) := by
    funext θ
    by_cases hθ : θ ∈ K.set
    · rw [inverseCutMul, indicator_of_mem hθ, indicator_of_mem hθ,
        ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · rw [inverseCutMul, indicator_of_notMem hθ, indicator_of_notMem hθ, norm_zero]
      norm_num
  have hu : ‖u‖ ^ 2 ≤ Real.pi ^ 3 / 16 * R ^ 2 := by
    dsimp only [u]
    rw [norm_sq_realFourierCorrector_integral K hK, heq]
    exact hnorm
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL0 := Real.log_nonneg hR
  have hE : E ≤ (2 / Real.pi + Real.pi ^ 2) * (1 + Real.log R) := by
    have h₁ := hgrad'.2
    have h₂ : 0 ≤ Real.pi ^ 2 * Real.log R := by positivity
    have h₃ : 0 ≤ 2 / Real.pi := by positivity
    linarith only [h₁, h₂, h₃]
  refine ⟨hu, hgrad', ?_⟩
  exact (integral_fourth_realFourierCorrector_grad K).trans (by
    have hh : E ^ 2 ≤ ((2 / Real.pi + Real.pi ^ 2) * (1 + Real.log R)) ^ 2 := by gcongr
    calc
      _ ≤ 96 * Real.exp (1 / 2) *
          ((2 / Real.pi + Real.pi ^ 2) * (1 + Real.log R)) ^ 2 :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring)

private theorem integral_sq_envL2 {dfix : ℕ} (u : EnvL2 dfix) :
    (∫ ω, u ω ^ 2 ∂environmentLaw dfix) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [Real.inner_apply, pow_two]

/-- The real moment formulation of `(onevar)` in the manuscript. -/
theorem realFourierCorrector_onevar_integrals {dfix : ℕ} (i : OrientedAxis dfix)
    {R : ℝ} (hR : 1 ≤ R) :
    let K := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ i.1} => by norm_num :
        ∀ _ : {j : Axis // j ≠ i.1}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le hR))
    let u := realFourierCorrector i K
    let E := ∫ ω, ∑ j : {j : Axis // j ≠ i.1},
      |(transLp (unitVec j.1) u - u) ω| ^ 2 ∂environmentLaw dfix
    (∫ ω, u ω ^ 2 ∂environmentLaw dfix) ≤ Real.pi ^ 3 / 16 * R ^ 2 ∧
    (0 ≤ E - (2 / Real.pi) * Real.log R ∧ E - (2 / Real.pi) * Real.log R ≤ Real.pi ^ 2) ∧
    (∫ ω, (∑ j : {j : Axis // j ≠ i.1},
      |(transLp (unitVec j.1) u - u) ω| ^ 2) ^ 2 ∂environmentLaw dfix) ≤
      96 * Real.exp (1 / 2) * (2 / Real.pi + Real.pi ^ 2) ^ 2 * (1 + Real.log R) ^ 2 := by
  dsimp only
  simp_rw [sq_abs]
  rw [integral_sq_envL2, integral_finsetSum]
  · simp_rw [integral_sq_envL2]
    have h := realFourierCorrector_onevar i hR
    dsimp only at h
    simp_rw [sq_abs] at h
    exact h
  · intro j _
    exact (Lp.memLp _).integrable_sq

/-- The variance of the real low-frequency remainder in Section 6.3. -/
theorem realLowFreqDrift_secondMoment {dfix : ℕ} (i : OrientedAxis dfix)
    {R : ℝ} (hR : 1 ≤ R) :
    let K := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ i.1} => by norm_num :
        ∀ _ : {j : Axis // j ≠ i.1}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le hR))
    (∫ ω, (realPartLp (lowFreqDrift i K) ω) ^ 2 ∂environmentLaw dfix) =
      R⁻¹ ^ 2 / (4 * Real.pi) := by
  classical
  let J := {j : Axis // j ≠ i.1}
  have hJ : Fintype.card J = 2 := by
    change Fintype.card {j : Axis // ¬ j = i.1} = 2
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    decide
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hinv : 0 < R⁻¹ := inv_pos.mpr hp
  have ha : 0 < R⁻¹ ^ 2 := by positivity
  have hi : R⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hR
  have ha1 : R⁻¹ ^ 2 ≤ 1 := by nlinarith only [hi, hinv, mul_nonneg hinv.le (sub_nonneg.mpr hi)]
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : J => by norm_num : ∀ _ : J, 0 < (1 / 2 : ℝ)) hinv
  have hK : ∀ θ, -θ ∈ K.set ↔ θ ∈ K.set := ballComplCutoff_neg_mem _ hinv
  have hh := cutoff_compl_measure_real hJ ha ha1
  dsimp only at hh
  have hr : (⟨Real.sqrt (R⁻¹ ^ 2), Real.sqrt_pos.2 ha⟩ : {r : ℝ // 0 < r}) =
      ⟨R⁻¹, hinv⟩ := Subtype.ext (Real.sqrt_sq hinv.le)
  have hKr : ballComplCutoff (T := 2 * Real.pi)
    (fun _ : J => by norm_num : ∀ _ : J, 0 < (1 / 2 : ℝ)) (Real.sqrt_pos.2 ha) = K :=
    congrArg (fun r : {r : ℝ // 0 < r} => ballComplCutoff (T := 2 * Real.pi)
      (fun _ : J => by norm_num : ∀ _ : J, 0 < (1 / 2 : ℝ)) r.2) hr
  rw [hKr] at hh
  dsimp only
  rw [integral_sq_envL2, norm_sq_realLowFreqDrift K hK]
  exact hh

end OrientedLines
