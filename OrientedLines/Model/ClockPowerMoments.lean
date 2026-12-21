module
public import OrientedLines.Model.ClockScaling
public import OrientedLines.Analysis.PoissonPairPolynomial

/-! # All finite moments of the Poisson jump count -/
@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis

theorem lintegral_count_succ_pow_le {T : ℝ} (hT : 1≤T) (p : ℕ) :
    (∫⁻ g : ClockSpace, (((realizedJumpClock g).count T+1:ℕ):ℝ≥0∞)^p ∂gapLaw)≤
      ENNReal.ofReal ((p.factorial:ℝ)*Real.exp 7*T^p) := by
  let N : ClockSpace→ℕ := fun g=>(realizedJumpClock g).count T
  let f : ℕ→ℝ := fun n=>Real.exp ((n+1:ℕ)/T)
  let r : ℝ≥0 := ⟨3*T,by positivity⟩
  have hp : 0<T := by linarith
  have hf : Measurable f := measurable_of_countable _
  have hmap : gapLaw.map N=poissonMeasure r := map_count_eq_poisson hp.le
  have he : (∫ g,f (N g) ∂gapLaw)=
      Real.exp (1/T+3*T*(Real.exp (1/T)-1)) := by
    rw [←integral_map (measurable_count T).aemeasurable hf.aestronglyMeasurable,hmap]
    have hf' : f=fun n=>Real.exp (1/T)*(Real.exp (1/T))^n := by
      funext n
      dsimp [f]
      rw [←Real.exp_nat_mul,←Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hf',integral_const_mul,poisson_integral_pow,←Real.exp_add]
    rfl
  have hI : Integrable (fun g=>f (N g)) gapLaw := by
    by_contra h
    rw [integral_undef h] at he
    exact (Real.exp_pos _).ne' he.symm
  have hx : 0≤1/T ∧ 1/T≤1 := ⟨by positivity,(div_le_iff₀ hp).2 (by linarith)⟩
  have hExp : Real.exp (1/T)-1≤2*(1/T) := by
    have ha := Real.abs_exp_sub_one_sub_id_le (show |1/T|≤1 by rw [abs_of_nonneg hx.1]; exact hx.2)
    nlinarith only [(le_abs_self (Real.exp (1/T)-1-1/T)).trans ha,
      mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hE : (∫ g,f (N g) ∂gapLaw)≤Real.exp 7 := by
    rw [he,Real.exp_le_exp]
    have hh := mul_le_mul_of_nonneg_left hExp (show 0≤3*T by positivity)
    have heq : 3*T*(2*(1/T))=6 := by field_simp; ring
    rw [heq] at hh
    linarith
  have hpoint (g : ClockSpace) : (((N g+1:ℕ):ℝ)^p)≤
      (p.factorial:ℝ)*T^p*f (N g) := by
    have hh := Real.pow_div_factorial_le_exp (x:=((N g+1:ℕ):ℝ)/T) (by positivity) p
    have hpf : 0<(p.factorial:ℝ) := by positivity
    have h := (div_le_iff₀ hpf).1 hh
    rw [div_pow] at h
    have hh' := (div_le_iff₀ (pow_pos hp p)).1 h
    dsimp [f]
    linarith only [hh',show Real.exp (((N g+1:ℕ):ℝ)/T)*(p.factorial:ℝ)*T^p=
      (p.factorial:ℝ)*T^p*Real.exp (((N g+1:ℕ):ℝ)/T) by ring]
  calc
    _ = ∫⁻ g,ENNReal.ofReal ((((N g+1:ℕ):ℝ)^p)) ∂gapLaw := by
      apply lintegral_congr
      intro g
      rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
    _ ≤ ∫⁻ g,ENNReal.ofReal ((p.factorial:ℝ)*T^p*f (N g)) ∂gapLaw :=
      lintegral_mono fun g=>ENNReal.ofReal_le_ofReal (hpoint g)
    _ = ENNReal.ofReal ((p.factorial:ℝ)*T^p*∫ g,f (N g) ∂gapLaw) := by
      rw [←ofReal_integral_eq_lintegral_ofReal (hI.const_mul _) (Eventually.of_forall fun g=>by positivity [show 0<f (N g) from Real.exp_pos _]),integral_const_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      calc
        _ ≤ (p.factorial:ℝ)*T^p*Real.exp 7 := mul_le_mul_of_nonneg_left hE (by positivity)
        _ = _ := by ring)

end OrientedLines
