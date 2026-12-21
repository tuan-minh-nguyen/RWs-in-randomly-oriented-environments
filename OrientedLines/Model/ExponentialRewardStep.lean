module
public import OrientedLines.Model.ClockReversal
public import OrientedLines.Model.WalkRewardMartingale
public import OrientedLines.Martingale.BoundedFreedmanExponential

/-! # Exponential estimates on a single holding interval -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

namespace OrientedLines

private local instance : IsProbabilityMeasure (expMeasure (3:ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

/-- Integrated hazard identity with an arbitrary nonnegative measurable
function of the elapsed holding time. -/
theorem expMeasure_three_weighted_hazard {a b : ℝ} (ha : 0≤a) (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    3*(∫⁻ x,∫⁻ u in Ioc a b ∩ Iio x,F u ∂volume ∂expMeasure 3) =
      ∫⁻ x in Ioc a b,F x ∂expMeasure 3 := by
  let H : ℝ × ℝ → ℝ≥0∞ := fun p =>
    (Ioc a b ∩ Iio p.1).indicator F p.2
  have hH : Measurable H := by
    let D : Set (ℝ×ℝ) := {p | p.2∈Ioc a b ∧ p.2<p.1}
    have hD : MeasurableSet D := (measurable_snd measurableSet_Ioc).inter
      (measurableSet_lt (measurable_snd : Measurable (Prod.snd : ℝ×ℝ→ℝ)) measurable_fst)
    change Measurable (D.indicator (F ∘ Prod.snd))
    exact (hF.comp measurable_snd).indicator hD
  have h₁ (x : ℝ) : (∫⁻ u,H (x,u) ∂volume)=
      ∫⁻ u in Ioc a b ∩ Iio x,F u ∂volume :=
    lintegral_indicator (measurableSet_Ioc.inter measurableSet_Iio) F
  have h₂ (u : ℝ) : (∫⁻ x,H (x,u) ∂expMeasure 3)=
      (Ioc a b).indicator (fun u => ENNReal.ofReal (Real.exp (-(3*u)))*F u) u := by
    by_cases hu : u∈Ioc a b
    · have he : (fun x => H (x,u))=(Ioi u).indicator (fun _ => F u) := by
        funext x
        simp [H,hu.1,hu.2,Set.indicator_apply,Set.mem_Ioi]
      rw [he,lintegral_indicator measurableSet_Ioi,lintegral_const,Measure.restrict_apply_univ,
        indicator_of_mem hu,expMeasure_three_Ioi (ha.trans hu.1.le),mul_comm]
    · have hu' : ¬(a<u ∧ u≤b) := hu
      simp [H,Set.indicator_apply,hu']
  simp_rw [← h₁]
  rw [← lintegral_prod _ hH.aemeasurable,lintegral_prod_symm _ hH.aemeasurable]
  simp_rw [h₂]
  rw [lintegral_indicator measurableSet_Ioc,← lintegral_const_mul' 3 _ (by norm_num)]
  have hr : expMeasure (3:ℝ)=volume.withDensity (exponentialPDF 3) := rfl
  rw [hr]
  conv_rhs => rw [← lintegral_indicator measurableSet_Ioc]
  have hpdf : Measurable (exponentialPDF (3:ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal _)
  rw [lintegral_withDensity_eq_lintegral_mul volume hpdf (hF.indicator measurableSet_Ioc)]
  have he : exponentialPDF (3:ℝ)*(Ioc a b).indicator F =
      (Ioc a b).indicator (fun u => 3*(ENNReal.ofReal (Real.exp (-(3*u)))*F u)) := by
    funext u
    by_cases hu : u∈Ioc a b
    · simp only [Pi.mul_apply,indicator_of_mem hu]
      rw [exponentialPDF_of_nonneg (ha.trans hu.1.le),ENNReal.ofReal_mul (by norm_num)]
      norm_num
      rw [mul_assoc]
    · simp [hu]
  rw [he,lintegral_indicator measurableSet_Ioc]

/-- The elementary exponential inequality in the manuscript, summed
with the actual spatial jump rates. -/
theorem exponential_rewardRate_le {dfix : ℕ} (ω : Environment dfix)
    (r : Lattice → Choice → ℝ) (b lam : ℝ) (hlam : 0<lam) (hlb : lam*b<3)
    (hr : ∀ x c,|r x c|≤b) (x : Lattice) :
    rewardRate ω (fun y c => Real.exp (lam*r y c)-1) x ≤
      lam*rewardRate ω r x+
        (lam^2/(2*(1-lam*b/3)))*rewardRate ω (fun y c => (r y c)^2) x := by
  unfold rewardRate
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c hc
  have he := BoundedFreedman.exp_le_one_add_add_sq_div (lam*b/3) (lam*r x c)
    (by linarith) (by rw [abs_mul,abs_of_pos hlam]; nlinarith [hr x c])
  have hpt : Real.exp (lam*r x c)-1 ≤
      lam*r x c+(lam^2/(2*(1-lam*b/3)))*(r x c)^2 := by
    calc
      _ ≤ lam*r x c+(lam*r x c)^2/(2*(1-lam*b/3)) := by linarith
      _ = _ := by ring
  calc
    _ ≤ jumpRate ω x c*(lam*r x c+(lam^2/(2*(1-lam*b/3)))*(r x c)^2) :=
      mul_le_mul_of_nonneg_left hpt (jumpRate_nonneg _ _ _)
    _ = _ := by ring

/-- The exponentially weighted mass of a completed exponential holding
time, truncated at a nonnegative time h. -/
theorem lintegral_expMeasure_three_tilted_interval (β h : ℝ) (hh : 0≤h)
    (hβ : 0<3+β) :
    (∫⁻ x in Ioc 0 h,ENNReal.ofReal (Real.exp (-β*x)) ∂expMeasure 3) =
      ENNReal.ofReal (3*(1-Real.exp (-(3+β)*h))/(3+β)) := by
  let F := fun x : ℝ => Real.exp (-β*x)
  have hF : Measurable (fun x => ENNReal.ofReal (F x)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hp : Measurable (exponentialPDF (3:ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal _)
  change (∫⁻ x in Ioc 0 h,ENNReal.ofReal (F x) ∂expMeasure 3)=_
  rw [← lintegral_indicator measurableSet_Ioc,
    show expMeasure (3:ℝ)=volume.withDensity (exponentialPDF 3) from rfl,
    lintegral_withDensity_eq_lintegral_mul volume hp (hF.indicator measurableSet_Ioc)]
  have he : exponentialPDF (3:ℝ)*(Ioc 0 h).indicator (fun x => ENNReal.ofReal (F x)) =
      (Ioc 0 h).indicator (fun x => ENNReal.ofReal (3*Real.exp (-(3+β)*x))) := by
    funext x
    by_cases hx : x∈Ioc 0 h
    · simp only [Pi.mul_apply,indicator_of_mem hx]
      rw [exponentialPDF_of_nonneg hx.1.le,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold F
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring
    · simp [hx]
  rw [he,lintegral_indicator measurableSet_Ioc]
  let g := fun x : ℝ => 3*Real.exp (-(3+β)*x)
  have hg : Continuous g := continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))
  rw [← ofReal_integral_eq_lintegral_ofReal (f:=g) (hg.intervalIntegrable 0 h).1
    (Filter.Eventually.of_forall fun x => by dsimp [g]; positivity),
    ← intervalIntegral.integral_of_le hh]
  congr 1
  unfold g
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left Real.exp (by linarith : -(3+β)≠0),
    integral_exp,mul_zero,Real.exp_zero,smul_eq_mul]
  field_simp
  ring

/-- The exponential factor during a capped holding interval. The
parameter a is the mean exponential of the reward of the next jump. -/
theorem lintegral_expMeasure_three_capped (β h a : ℝ) (hh : 0≤h) (ha : 0<a)
    (hβ : 3*a≤3+β) :
    (∫⁻ x,ENNReal.ofReal (if x≤h then a*Real.exp (-β*x)
      else Real.exp (-β*h)) ∂expMeasure 3) ≤ 1 := by
  have hpos : 0<3+β := lt_of_lt_of_le (by positivity) hβ
  let J := (Ioc 0 h).indicator (fun x => ENNReal.ofReal (a*Real.exp (-β*x)))
  let H := (Ioi h).indicator (fun _ : ℝ => ENNReal.ofReal (Real.exp (-β*h)))
  have hJ : Measurable J := (ENNReal.measurable_ofReal.comp
    (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id)))).indicator measurableSet_Ioc
  have he : (fun x => ENNReal.ofReal (if x≤h then a*Real.exp (-β*x)
      else Real.exp (-β*h))) =ᵐ[expMeasure 3] fun x => J x+H x := by
    filter_upwards [ae_expMeasure_three_pos] with x hx
    by_cases hxh : x≤h
    · simp [J,H,Set.mem_Ioc,Set.mem_Ioi,hx,hxh,not_lt_of_ge hxh]
    · simp [J,H,Set.mem_Ioc,Set.mem_Ioi,hx,hxh,lt_of_not_ge hxh]
  rw [lintegral_congr_ae he,lintegral_add_left hJ,show J=(Ioc 0 h).indicator
    (fun x => ENNReal.ofReal a*ENNReal.ofReal (Real.exp (-β*x))) by
      simp_rw [J,ENNReal.ofReal_mul ha.le],
    show H=(Ioi h).indicator (fun _ : ℝ => ENNReal.ofReal (Real.exp (-β*h))) from rfl,
    lintegral_indicator measurableSet_Ioc,lintegral_indicator measurableSet_Ioi,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_expMeasure_three_tilted_interval β h hh hpos,
    lintegral_const,Measure.restrict_apply_univ,expMeasure_three_Ioi hh,
    ← ENNReal.ofReal_mul ha.le,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  have hE : 0≤1-Real.exp (-(3+β)*h) := sub_nonneg.mpr
    (Real.exp_le_one_iff.2 (by nlinarith))
  have h1 : a*(3*(1-Real.exp (-(3+β)*h))/(3+β))≤ 1-Real.exp (-(3+β)*h) := by
    rw [← mul_div_assoc,div_le_iff₀ hpos]
    calc
      _ = (3*a)*(1-Real.exp (-(3+β)*h)) := by ring
      _ ≤ (3+β)*(1-Real.exp (-(3+β)*h)) := mul_le_mul_of_nonneg_right hβ hE
      _ = _ := by ring
  rw [← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le,← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have hexp : -β*h+-(3*h)=-(3+β)*h := by ring
  rw [hexp]
  linarith

/-- A single capped holding interval and its next jump satisfy the
exponential bound, with the manuscript's Bernstein coefficient. The
integration is under the actual independent exponential holding time
and the original jump distribution at the current vertex. -/
theorem lintegral_capped_reward_step {dfix : ℕ} (ω : Environment dfix)
    (r : Lattice → Choice → ℝ) (b lam h : ℝ) (hlam : 0<lam) (hlb : lam*b<3)
    (hr : ∀ x c,|r x c|≤b) (hh : 0≤h) (x : Lattice) :
    let β := lam*rewardRate ω r x+
      (lam^2/(2*(1-lam*b/3)))*rewardRate ω (fun y c => (r y c)^2) x
    (∫⁻ p : ℝ×Choice,ENNReal.ofReal (if p.1≤h then
      Real.exp (lam*r x p.2-β*p.1) else Real.exp (-β*h))
      ∂(expMeasure 3).prod (choicePMF ω x).toMeasure) ≤ 1 := by
  dsimp only
  let β := lam*rewardRate ω r x+
      (lam^2/(2*(1-lam*b/3)))*rewardRate ω (fun y c => (r y c)^2) x
  let a := ∑ c : Choice, jumpRate ω x c/3*Real.exp (lam*r x c)
  have ha : 0<a := by
    have hpos : ∃ c : Choice,0<jumpRate ω x c := by
      by_contra! h
      have he : (∑ c : Choice,jumpRate ω x c)=0 := by
        apply Finset.sum_eq_zero
        intro c hc
        exact le_antisymm (h c) (jumpRate_nonneg _ _ _)
      rw [jumpRate_sum] at he
      norm_num at he
    obtain ⟨c,hc⟩ := hpos
    apply Finset.sum_pos'
    · exact fun c _ => mul_nonneg (div_nonneg (jumpRate_nonneg _ _ _) (by norm_num)) (Real.exp_pos _).le
    · exact ⟨c,Finset.mem_univ _,mul_pos (div_pos hc (by norm_num)) (Real.exp_pos _)⟩
  have hβ : 3*a≤3+β := by
    have he := exponential_rewardRate_le ω r b lam hlam hlb hr x
    have hs : rewardRate ω (fun y c => Real.exp (lam*r y c)-1) x=3*a-3 := by
      unfold rewardRate a
      simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,jumpRate_sum,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro c hc
      ring
    rw [hs] at he
    linarith
  let F : ℝ×Choice → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (if p.1≤h then Real.exp (lam*r x p.2-β*p.1)
      else Real.exp (-β*h))
  have hF : Measurable F :=
    ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_le measurable_fst measurable_const)
      (Real.measurable_exp.comp ((measurable_const.mul ((measurable_of_countable (r x)).comp
        measurable_snd)).sub (measurable_const.mul measurable_fst))) measurable_const)
  change (∫⁻ p,F p ∂(expMeasure 3).prod (choicePMF ω x).toMeasure)≤1
  rw [lintegral_prod _ hF.aemeasurable]
  have he (u : ℝ) : (∫⁻ c,F (u,c) ∂(choicePMF ω x).toMeasure)=
      ENNReal.ofReal (if u≤h then a*Real.exp (-β*u) else Real.exp (-β*h)) := by
    by_cases hu : u≤h
    · simp only [F,hu,if_true]
      rw [lintegral_fintype,show a*Real.exp (-β*u)=
        ∑ c : Choice, (jumpRate ω x c/3*Real.exp (lam*r x c))*Real.exp (-β*u) from
          Finset.sum_mul _ _ _,
        ENNReal.ofReal_sum_of_nonneg (fun c _ => mul_nonneg (mul_nonneg (div_nonneg (jumpRate_nonneg _ _ _) (by norm_num)) (Real.exp_pos _).le) (Real.exp_pos _).le)]
      apply Finset.sum_congr rfl
      intro c hc
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),choicePMF_apply]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show lam*r x c-β*u=lam*r x c+(-β*u) by ring,Real.exp_add]
      ring
    · simp [F,hu]
  simp_rw [he]
  exact lintegral_expMeasure_three_capped β h a hh ha hβ

end OrientedLines
