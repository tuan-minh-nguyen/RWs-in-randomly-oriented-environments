module

public import OrientedLines.Model.MatrixMomentBound

/-! # Scale estimates for Lemma 4.5 -/

@[expose] public section
namespace OrientedLines
open Analysis Discrete

/-- The upper bound on log L follows from the range at R and b ≤ 1. -/
theorem log_dyadic_cutoff_le {dfix R l n : ℕ} (hdyad : R = 2^l)
    {C S ν : ℝ} (hC : 0 < C) (hν : 3 ≤ ν) (hs : ν ≤ S)
    (hRange : if dfix=2 then 1+Real.log (R:ℝ) ≤ C*Real.sqrt ν*S^(3/2:ℝ)
      else 1+Real.log (R:ℝ) ≤ C*S^2)
    (hb : 2*((n:ℝ)*Real.log 2)*ν*meanStepT dfix S ν/(Real.pi*S) ≤ 1) :
    Real.log ((2:ℝ)^(l+n)) ≤ (C+Real.pi)*S^2 := by
  have hν₀ : 0 < ν := by linarith
  have hS : 0 < S := hν₀.trans_le hs
  have hR : Real.log (R:ℝ) ≤ C*S^2 := by
    split at hRange
    · have he : Real.sqrt S * S^(3/2:ℝ) = S^2 := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_add hS,show (1:ℝ)/2 + 3/2 = 2 by norm_num,Real.rpow_two]
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) hC.le)
        (show 0 ≤ S^(3/2:ℝ) by positivity)
      rw [mul_assoc C (Real.sqrt S),he] at h
      linarith only [h,hRange]
    · linarith only [hRange]
  rw [hdyad] at hR
  push_cast at hR
  have hstep := mul_le_mul_of_nonneg_left (meanStepT_bounds hν hs dfix).2.1
    (show 0 ≤ 2*((n:ℝ)*Real.log 2)*ν by positivity)
  have h := hstep.trans ((div_le_iff₀ (by positivity : 0 < Real.pi*S)).mp hb)
  field_simp at h
  have hr := log_dyadic_ratio l n
  rw [Real.log_div (by positivity) (by positivity)] at hr
  linarith only [hR,h,hr,show 0 ≤ Real.pi*S^2 by positivity]

/-- Young's inequality is applied with α equal to the square root of
the squared correction scale. We keep the constants independent of k. -/
theorem matrix_moment_scale {A B C D S ν t δ b k : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hν : 3 ≤ ν) (hs : ν ≤ S) (hk : 2 ≤ k) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (ht : (S^2)⁻¹ ≤ t) (ht' : (ν*S)⁻¹ ≤ t) (ht₁ : t ≤ 1) :
    let α := Real.sqrt (t + δ/ν^2)
    let F := δ + A*Real.sqrt (k*b) + B*(k*b) + 1/S^6
    let E := C*k*t
    let Y := D*k^2*((ν*S)⁻¹+δ/ν^2) + 1/S^6
    2*((1+α)*F + 2*(1+α⁻¹)*(E+Y) + α) ≤
      (2*(3*(3+A+B) + 6*(C+D+1) + 1))*k^2*(δ + Real.sqrt b + α) := by
  intro α F E Y
  have hs₁ : 1 ≤ S := by linarith
  have hs₀ : 0 < S := by linarith
  have hk₁ : 1 ≤ k := by linarith
  have hk₂ : k ≤ k^2 := le_self_pow₀ hk₁ (by decide)
  have hk₀ : 0 < k := by linarith
  have ht₀ := lt_of_lt_of_le (show 0 < (S^2)⁻¹ by positivity) ht
  have hα : 0 < α := by unfold α; positivity
  have ha : α^2 = t + δ/ν^2 := Real.sq_sqrt (by positivity)
  have ha₂ : α ≤ 2 := by
    have hd : δ/ν^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith only [hν,hδ']
    nlinarith only [ha,hd,ht₁]
  have htα : t ≤ α^2 := ha.symm ▸ le_add_of_nonneg_right (by positivity)
  have hsmall : 1/S^6 ≤ α^2 := by
    rw [one_div]
    exact (inv_le_inv₀ (by positivity) (by positivity)).2
      (pow_le_pow_right₀ hs₁ (by decide : 2 ≤ 6)) |>.trans (ht.trans htα)
  let X := k^2 * (δ + Real.sqrt b + α)
  have hxα : k^2*α ≤ X :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)
  have hαX : α ≤ X := (le_mul_of_one_le_left hα.le (hk₁.trans hk₂)).trans hxα
  have hxδ : δ ≤ X := (le_mul_of_one_le_left hδ (hk₁.trans hk₂)).trans
    (mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg b]) (sq_nonneg _))
  have hxb : k^2*Real.sqrt b ≤ X :=
    mul_le_mul_of_nonneg_left (by linarith only [hδ,hα]) (sq_nonneg _)
  have hxr : Real.sqrt (k*b) ≤ X := by
    rw [Real.sqrt_mul hk₀.le]
    exact (mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff.mpr ⟨hk₀.le,hk₂⟩).trans hk₂)
      (Real.sqrt_nonneg _)).trans hxb
  have hxk : k*b ≤ X :=
    (mul_le_mul hk₂ (Real.le_sqrt_of_sq_le (by nlinarith)) hb (sq_nonneg _)).trans hxb
  have hF : F ≤ (3+A+B)*X := by
    have hx : 1/S^6 ≤ 2*X := hsmall.trans (by nlinarith only [ha₂,hα,hαX])
    unfold F
    linarith only [hxδ,mul_le_mul_of_nonneg_left hxr hA,mul_le_mul_of_nonneg_left hxk hB,hx]
  have hEY : E+Y ≤ (C+D+1)*k^2*α^2 := by
    have h₁ : C*k*t ≤ C*k^2*α^2 := by gcongr
    have ht₂ : (ν*S)⁻¹+δ/ν^2 ≤ α^2 := by rw [ha]; exact add_le_add ht' le_rfl
    have h₂ := mul_le_mul_of_nonneg_left ht₂ (show 0 ≤ D*k^2 by positivity)
    have h₃ := hsmall.trans (le_mul_of_one_le_left (sq_nonneg _) (hk₁.trans hk₂))
    unfold E Y
    linarith only [h₁,h₂,h₃]
  have hEY' : 2*(1+α⁻¹)*(E+Y) ≤ 6*(C+D+1)*X := by
    refine (mul_le_mul_of_nonneg_left hEY (by positivity)).trans ?_
    rw [show 2*(1+α⁻¹)*((C+D+1)*k^2*α^2) =
      2*(α+1)*((C+D+1)*(k^2*α)) by field_simp]
    rw [mul_assoc (6:ℝ)]
    exact mul_le_mul (by linarith only [ha₂]) (mul_le_mul_of_nonneg_left hxα (by positivity))
      (by positivity) (by norm_num)
  have hF' : (1+α)*F ≤ 3*((3+A+B)*X) := by
    refine (mul_le_mul_of_nonneg_left hF (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [ha₂]) (by unfold X; positivity)
  rw [mul_assoc _ (k^2)]
  change _ ≤ _ * X
  linarith only [hF',hEY',hαX]

end OrientedLines
