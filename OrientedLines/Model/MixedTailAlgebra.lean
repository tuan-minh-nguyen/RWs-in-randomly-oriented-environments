module
public import OrientedLines.Model.MixedTimeScales

/-! # Scale estimates for the two terms in the current tail -/
@[expose] public section
namespace OrientedLines

theorem mixed_current_exponential_scale {T s a β D C m ε : ℝ}
    (hT : 0<T) (hs : 0<s) (ha : 0<a) (hD : 0<D) (hC : 0<C)
    (hm : 0≤m) (he : 0<ε) (hnorm : T*s≤D*a^2) :
    ε^2/(32*(C*(m+1)*D+ε))*s^β≤
      (ε*a)^2/(32*(C*(m+1)*T*s^(1-β)+(a*s^(-β))*(ε*a))) := by
  have hpow : s^(1-β)=s*s^(-β) := by
    symm
    nth_rw 1 [←Real.rpow_one s]
    rw [←Real.rpow_add hs]
    congr 1
  rw [hpow]
  have hden : 0<32*(C*(m+1)*T*(s*s^(-β))+(a*s^(-β))*(ε*a)) := by positivity
  have hden' : 0<32*(C*(m+1)*D+ε)*a^2*s^(-β) := by positivity
  have hle : 32*(C*(m+1)*T*(s*s^(-β))+(a*s^(-β))*(ε*a))≤
      32*(C*(m+1)*D+ε)*a^2*s^(-β) := by
    nlinarith only [mul_le_mul_of_nonneg_left hnorm (show 0≤32*C*(m+1)*s^(-β) by positivity)]
  calc
    _ = (ε*a)^2/(32*(C*(m+1)*D+ε)*a^2*s^(-β)) := by
      rw [Real.rpow_neg hs.le]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hden hle

theorem mixed_current_remainder_scale {T R s a β D C m ε : ℝ}
    (hT : 0<T) (hR : 0≤R) (hs : 1≤s) (ha : 0<a) (hD : 0<D) (hC : 0<C)
    (hm : 0≤m) (he : 0<ε) (hβ : β≤1) (hnorm : T*s≤D*a^2)
    (hcut : R^2/T≤(s^204)⁻¹) :
    72*(T*m)*((a*s^(-β))^2)⁻¹*(C*R^2*s^6)/((ε*a)^2)≤
      72*m*C*D^2/ε^2*(s^12)⁻¹ := by
  have hs₀ : 0<s := by linarith
  have h₁ := pow_le_pow_left₀ (show 0≤T*s by positivity) hnorm 2
  have h₂ : (T*s)^2≤D^2*a^4 := by nlinarith only [h₁]
  have hsβ : s^(2*β)≤s^2 := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hs (by push_cast;linarith)
  have heq : ((a*s^(-β))^2)⁻¹=a⁻¹^2*s^(2*β) := by
    rw [mul_pow,mul_inv_rev,mul_comm,inv_pow,←Real.rpow_natCast (s^(-β)) 2,
      ←Real.rpow_mul hs₀.le,←Real.rpow_neg hs₀.le]
    congr 2
    ring
  rw [heq]
  have hS : s^12*s^6*s^(2*β)≤s^204*s^2 := by
    calc
      _ ≤ s^12*s^6*s^2 := mul_le_mul_of_nonneg_left hsβ (by positivity)
      _ = s^20 := by ring
      _ ≤ s^206 := pow_le_pow_right₀ hs (by decide)
      _ = _ := by ring
  have hcut' : R^2*s^204≤T := by
    have h := (div_le_iff₀ hT).1 hcut
    have h' := mul_le_mul_of_nonneg_right h (show 0≤s^204 by positivity)
    field_simp at h'
    nlinarith only [h']
  have hRS : R^2*(s^12*s^6*s^(2*β))≤T*s^2 := by
    calc _ ≤ R^2*(s^204*s^2) := mul_le_mul_of_nonneg_left hS (sq_nonneg _)
         _ = (R^2*s^204)*s^2 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hcut' (sq_nonneg _)
  have hprod : T*R^2*(s^12*s^6*s^(2*β))≤D^2*a^4 := by
    have hmul := mul_le_mul_of_nonneg_left hRS hT.le
    nlinarith only [hmul,h₂]
  calc
    _ = 72*m*C*(T*R^2*(s^12*s^6*s^(2*β)))/(ε^2*a^4*s^12) := by
      field_simp
    _ ≤ 72*m*C*(D^2*a^4)/(ε^2*a^4*s^12) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod (by positivity)) (by positivity)
    _ = _ := by field_simp

end OrientedLines
