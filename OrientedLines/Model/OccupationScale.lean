module
public import OrientedLines.Model.OccupationDyadic

/-! # Scaling of the occupation probability estimate -/
@[expose] public section
namespace OrientedLines

/-- The logarithmic term is absorbed by half a power of the time-scale
ratio. This needs no upper bound on the observation time. -/
theorem ratio_mul_one_add_log_le {x m : ℝ} (hx : 0<x) (hx₁ : x≤1) (hm : 0≤m) :
    x*(1+Real.log (1+m/x))≤(1+2*Real.sqrt (1+m))*Real.sqrt x := by
  have hpos : 0≤1+m/x := by positivity
  have h := Real.log_le_rpow_div hpos (show 0<(1/2:ℝ) by norm_num)
  rw [←Real.sqrt_eq_rpow] at h
  have hs : Real.sqrt x≤1 := by simpa using Real.sqrt_le_sqrt hx₁
  have hsx : x≤Real.sqrt x := by
    nlinarith only [Real.sq_sqrt hx.le,Real.sqrt_nonneg x,hs,mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr hs)]
  have harg : 1+m/x≤(1+m)/x := by
    rw [le_div_iff₀ hx]
    calc
      _ = x+m := by field_simp
      _ ≤ _ := by linarith
  have hroot : x*Real.sqrt (1+m/x)≤Real.sqrt (1+m)*Real.sqrt x := by
    calc
      _ ≤ x*Real.sqrt ((1+m)/x) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg) hx.le
      _ = _ := by rw [Real.sqrt_div (by positivity)]; field_simp [show Real.sqrt x≠0 from (Real.sqrt_pos.2 hx).ne']; nlinarith only [Real.sq_sqrt hx.le]
  calc
    _ ≤ x*(1+Real.sqrt (1+m/x)/(1/2)) := mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) h) hx.le
    _ = x+2*(x*Real.sqrt (1+m/x)) := by ring
    _ ≤ Real.sqrt x+2*(Real.sqrt (1+m)*Real.sqrt x) := by gcongr
    _ = _ := by ring

/-- The numerical estimate in Lemma 6.2, with the smaller threshold
T/s, valid for all manuscript exponents beta ≤ one. -/
theorem occupation_three_term_scale_le {T m R D s C : ℝ} (hT : 0<T) (hm : 0≤m)
    (hR : 0<R) (hD : 0<D) (hs : 1≤s) (hC : 0≤C)
    (hDscale : D^2/T≤(s^40)⁻¹) (hRscale : R^2/T≤(s^24)⁻¹)
    (hEscale : s^16*Real.sqrt (R/D)≤(s^13)⁻¹) :
    107136*(T*m)*D^2*(1+Real.log (1+T*m/D^2))*(C*s^6)/(T/(3*s))^2+
      72*(T*m)*(C*R^2*s^10)/(T/(3*s))^2+
      (T*m)*(C*s^16*Real.sqrt (R/D))/(T/(3*s))≤
      C*m*(964224*(1+2*Real.sqrt (1+m))+648+3)*(s^12)⁻¹ := by
  have hs₀ : 0<s := by linarith
  have hx : 0<D^2/T := by positivity
  have hx₁ : D^2/T≤1 := hDscale.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hs))
  have hA := ratio_mul_one_add_log_le hx hx₁ hm
  rw [show m/(D^2/T)=T*m/D^2 by field_simp <;> ring] at hA
  have hroot : Real.sqrt (D^2/T)≤(s^20)⁻¹ := by
    refine (Real.sqrt_le_sqrt hDscale).trans_eq ?_
    rw [Real.sqrt_inv,show s^40=(s^20)^2 by ring,Real.sqrt_sq (by positivity)]
  have hL := hA.trans (mul_le_mul_of_nonneg_left hroot (by positivity))
  have h₁ :
      107136*(T*m)*D^2*(1+Real.log (1+T*m/D^2))*(C*s^6)/(T/(3*s))^2 ≤
      964224*C*m*(1+2*Real.sqrt (1+m))*(s^12)⁻¹ := by
    calc
      _ = 964224*C*m*s^8*(D^2/T*(1+Real.log (1+T*m/D^2))) := by field_simp <;> ring
      _ ≤ 964224*C*m*s^8*((1+2*Real.sqrt (1+m))*(s^20)⁻¹) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by field_simp <;> ring
  have h₂ :
      72*(T*m)*(C*R^2*s^10)/(T/(3*s))^2≤648*C*m*(s^12)⁻¹ := by
    calc
      _ = 648*C*m*s^12*(R^2/T) := by field_simp <;> ring
      _ ≤ 648*C*m*s^12*(s^24)⁻¹ := mul_le_mul_of_nonneg_left hRscale (by positivity)
      _ = _ := by field_simp <;> ring
  have h₃ :
      (T*m)*(C*s^16*Real.sqrt (R/D))/(T/(3*s))≤3*C*m*(s^12)⁻¹ := by
    calc
      _ = 3*C*m*s*(s^16*Real.sqrt (R/D)) := by field_simp <;> ring
      _ ≤ 3*C*m*s*(s^13)⁻¹ := mul_le_mul_of_nonneg_left hEscale (by positivity)
      _ = _ := by field_simp <;> ring
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

/-- A fixed admissible radius exponent, using the stronger time
separation available in the manuscript. -/
theorem occupation_scales_of_radius {R T s : ℝ} (hR : 0<R) (hT : 0<T)
    (hs : 2≤s) (h : R^2/T≤(s^204)⁻¹) :
    let D := R*s^82
    4*R≤D ∧ D^2/T≤(s^40)⁻¹ ∧ R^2/T≤(s^24)⁻¹ ∧
      s^16*Real.sqrt (R/D)≤(s^13)⁻¹ := by
  dsimp only
  have hs₀ : 0<s := by linarith
  have hs₁ : 1≤s := by linarith
  have h4 : 4≤s^82 := (show 4≤s^2 by nlinarith).trans (pow_le_pow_right₀ hs₁ (by decide))
  refine ⟨by nlinarith only [mul_le_mul_of_nonneg_right h4 hR.le],?_,?_,?_⟩
  · calc
      _ = (R^2/T)*s^164 := by ring
      _ ≤ (s^204)⁻¹*s^164 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by field_simp
  · exact h.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hs₁ (by decide)))
  · rw [show R/(R*s^82)=(s^82)⁻¹ by field_simp,Real.sqrt_inv,
      show s^82=(s^41)^2 by ring,Real.sqrt_sq (by positivity)]
    calc
      _ = (s^25)⁻¹ := by field_simp
      _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hs₁ (by decide))

end OrientedLines
