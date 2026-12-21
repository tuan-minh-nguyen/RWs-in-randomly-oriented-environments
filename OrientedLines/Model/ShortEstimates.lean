module

public import OrientedLines.Model.DyadicGauge

/-! # Uniform scalar estimates for the short comparison -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

theorem meanStepF_bounds (dfix : ℕ) (hν : 3 ≤ ν) (hs : ν ≤ S) :
    0 < meanStepF dfix S ν ∧ meanStepF dfix S ν ≤ 2*ν⁻¹ := by
  have hν₀ : 0 < ν := by linarith
  have hs₀ : 0 < S := hν₀.trans_le hs
  have ht : 0 < meanStepT dfix S ν := lt_of_lt_of_le (by positivity) (meanStepT_bounds hν hs dfix).1
  have hlog := Real.log_nonneg (by linarith : 1 ≤ S)
  unfold meanStepF
  refine ⟨by positivity,?_⟩
  have h1 : ν*Real.log S/S ≤ ν := (div_le_iff₀ hs₀).mpr
    (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hs₀]) hν₀.le)
  calc
    _ ≤ (ν^2)⁻¹*(2*ν) := mul_le_mul (meanStepT_le_inv_sq dfix hν₀ hs)
      (by linarith) (by positivity) (by positivity)
    _ = _ := by field_simp

theorem meanStepB_nonneg (dfix n : ℕ) (hν : 3 ≤ ν) (hs : ν ≤ S) :
    0 ≤ meanStepB dfix S ν n := by
  have hν₀ : 0 < ν := by linarith
  have hs₀ : 0 < S := hν₀.trans_le hs
  have ht : 0 < meanStepT dfix S ν := lt_of_lt_of_le (by positivity) (meanStepT_bounds hν hs dfix).1
  unfold meanStepB
  positivity

theorem meanStepB_add_T_le (dfix : ℕ) (hν : 3 ≤ ν) (hs : ν ≤ S) {n : ℕ}
    (hgap : (n:ℝ)*Real.log 2 ≤ 198*Real.log S + Real.log 2) :
    meanStepB dfix S ν n + meanStepT dfix S ν ≤ 400*meanStepF dfix S ν := by
  have hν₀ : 0 < ν := by linarith
  have hs₀ : 0 < S := hν₀.trans_le hs
  have ht : 0 < meanStepT dfix S ν := lt_of_lt_of_le (by positivity) (meanStepT_bounds hν hs dfix).1
  have hlog := Real.log_nonneg (by linarith : 1 ≤ S)
  have h1 : (n:ℝ)*Real.log 2 ≤ 200*Real.log S := by
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ S)]
  have hb : meanStepB dfix S ν n ≤ 2*(200*Real.log S)*ν*meanStepT dfix S ν/S := by
    unfold meanStepB
    have hpi : S ≤ Real.pi*S := le_mul_of_one_le_left hs₀.le (by linarith [Real.pi_gt_three])
    gcongr
  unfold meanStepF
  refine (add_le_add_left hb _).trans ?_
  field_simp
  nlinarith [mul_pos hs₀ ht]

/-- The same small parameter controls the defect, the inverse jump rate and f. -/
theorem exists_short_threshold {η : ℝ} (hη : 0 < η) :
    ∃ ν₀ : ℝ, 3 ≤ ν₀ ∧ ∀ {S ν : ℝ}, ν₀ ≤ ν → ν ≤ S →
      S^(-(1:ℝ)/8) ≤ η ∧ ν⁻¹ ≤ η := by
  have h := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)
  obtain ⟨A,hA⟩ := eventually_atTop.1 ((tendsto_order.1 h).2 η hη)
  refine ⟨max 3 (max A η⁻¹),le_max_left _ _,?_⟩
  intro S ν hν hs
  have hν₀ : 0 < ν := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) ((le_max_left _ _).trans hν)
  rw [neg_div]
  exact ⟨(hA S ((le_max_left _ _).trans ((le_max_right _ _).trans (hν.trans hs)))).le,
    (inv_le_comm₀ hν₀ hη).2 ((le_max_right _ _).trans ((le_max_right _ _).trans hν))⟩

/-- Simultaneous estimates for the errors in the trace and the normalization. -/
theorem short_step_errors {C G δ b t f η : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hν : 0 < ν) (hδ : 0 ≤ δ) (hb : 0 ≤ b) (ht : 0 < t) (hf : 0 < f)
    (hbt : b+t ≤ 400*f) (hδη : δ ≤ η) (hνη : ν⁻¹ ≤ η) (hfη : f ≤ 2*η)
    (hsmall : 800*η ≤ 1) (hscale : 3*(1+400*C)*η ≤ 1) :
    let A := 1+400*C
    let X := b+t+δ/ν^2
    let e := δ+C*X
    let Y := η*δ+f
    δ ≤ 1 ∧ b ≤ 1 ∧ 0 ≤ e ∧ e ≤ 1 ∧ e ≤ A*(δ+f) ∧
      X ≤ 400*Y ∧ δ^2+X ≤ 401*Y ∧ 3*e^2+G*e/ν ≤ ((9*A+G)*A)*Y := by
  intro A X e Y
  have hη : 0 ≤ η := hδ.trans hδη
  have hη' : η ≤ 1 := by linarith
  have hx : 0 ≤ X := by dsimp [X]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hi : δ/ν^2 ≤ η*δ := by
    rw [div_eq_mul_inv,← inv_pow,mul_comm η]
    exact mul_le_mul_of_nonneg_left (by nlinarith [inv_pos.mpr hν]) hδ
  have hxy : X ≤ 400*Y := by
    unfold X Y
    linarith only [hi,hbt,mul_nonneg hη hδ]
  have hy : Y ≤ δ+f := add_le_add_left (mul_le_of_le_one_left hδ hη') _
  have heA : e ≤ A*(δ+f) := by
    have := mul_le_mul_of_nonneg_left (hxy.trans (mul_le_mul_of_nonneg_left hy (by norm_num))) hC
    unfold e A
    linarith only [this,hf]
  have heη := heA.trans (mul_le_mul_of_nonneg_left (by linarith : δ+f ≤ 3*η) hA.le)
  have he₁ : e ≤ 1 := by change 3*A*η ≤ 1 at hscale; linarith only [hscale,heη]
  refine ⟨by linarith,by linarith,he,he₁,heA,hxy,?_,?_⟩
  · unfold Y at hxy ⊢
    linarith only [hxy,mul_le_mul_of_nonneg_right hδη hδ,hf]
  · have h1 : η*e ≤ A*Y := by
      have h2 : η*(δ+f) ≤ Y := by unfold Y; nlinarith
      linarith only [mul_le_mul_of_nonneg_left heA hη,mul_le_mul_of_nonneg_left h2 hA.le]
    rw [div_eq_mul_inv]
    have hg := mul_le_mul_of_nonneg_left hνη (mul_nonneg hG he)
    linarith only [hg,mul_le_mul_of_nonneg_right heη he,
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ 9*A+G by positivity)]

end OrientedLines
