module
public import OrientedLines.Model.ShiftedLaplacianL2
public import OrientedLines.Model.AdditiveMaximal

/-! # Resolvent estimate in the independently shifted environment -/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Discrete
variable {dfix R : ℕ} [NeZero R]

theorem map_shiftedEnvAtJump (n : ℕ) :
    (shiftedAnnealedLaw dfix R).map (shiftedEnvAtJump n)=shiftedEnvironmentLaw R dfix := by
  ext s hs
  rw [Measure.map_apply (measurable_shiftedEnvAtJump n) hs]
  let F : ShiftedEnvironment dfix R → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hs
  have hh := lintegral_shifted_clock_mul_envAtJump n (fun _ => 1) measurable_const F hF
  rw [lintegral_const,measure_univ,mul_one,one_mul] at hh
  simp only [F,one_mul] at hh
  change (∫⁻ q,(shiftedEnvAtJump n ⁻¹' s).indicator (fun _ => 1) q ∂shiftedAnnealedLaw dfix R)=
      ∫⁻ w,s.indicator (fun _ => 1) w ∂shiftedEnvironmentLaw R dfix at hh
  rw [lintegral_indicator_const ((measurable_shiftedEnvAtJump n) hs) 1,
    lintegral_indicator_const hs 1,one_mul,one_mul] at hh
  exact hh

theorem ae_shifted_occupationRunningSquare_congr {f g : ShiftedEnvironment dfix R → ℝ}
    (h : f=ᵐ[shiftedEnvironmentLaw R dfix]g) (S : ℝ≥0) :
    (fun q : ShiftedWalkSpace dfix R => occupationRunningSquare
      (fun x => f (shiftedTranslate x (q.1.1,q.2))) S q.1.2)
      =ᵐ[shiftedAnnealedLaw dfix R]
    fun q => occupationRunningSquare (fun x => g (shiftedTranslate x (q.1.1,q.2))) S q.1.2 := by
  have ha : ∀ᵐ q : ShiftedWalkSpace dfix R ∂shiftedAnnealedLaw dfix R,
      ∀ n,f (shiftedEnvAtJump n q)=g (shiftedEnvAtJump n q) :=
    ae_all_iff.2 fun n =>
      (show MeasurePreserving (shiftedEnvAtJump n) (shiftedAnnealedLaw dfix R)
        (shiftedEnvironmentLaw R dfix) from
          ⟨measurable_shiftedEnvAtJump n,map_shiftedEnvAtJump n⟩).quasiMeasurePreserving.ae h
  filter_upwards [ha] with q hq
  unfold occupationRunningSquare
  congr 1
  funext t
  congr 2
  unfold walkOccupation
  apply intervalIntegral.integral_congr
  intro s hs
  exact hq ((realizedJumpClock q.1.2.1).count s)

theorem measurable_shifted_occupationRunningSquare (f : ShiftedEnvironment dfix R → ℝ)
    (hf : Measurable f) (S : ℝ≥0) : Measurable (fun q : ShiftedWalkSpace dfix R =>
      occupationRunningSquare (fun x => f (shiftedTranslate x (q.1.1,q.2))) S q.1.2) := by
  simp_rw [occupationRunningSquare_eq_rat]
  exact Measurable.iSup fun a => ENNReal.measurable_ofReal.comp
    ((measurable_shifted_stationaryOccupation f hf (min S (a:ℝ).toNNReal)).pow_const 2)

theorem lintegral_shifted_occupationRunningSquare_le (f : ShiftedEnvironment dfix R → ℝ)
    (hf : Measurable f) (S : ℝ≥0) :
    (∫⁻ q : ShiftedWalkSpace dfix R,occupationRunningSquare
      (fun x => f (shiftedTranslate x (q.1.1,q.2))) S q.1.2 ∂shiftedAnnealedLaw dfix R)≤
      (S:ℝ≥0∞)^2*∫⁻ w,ENNReal.ofReal ((f w)^2) ∂shiftedEnvironmentLaw R dfix := by
  have h := (ae_good_shiftedAnnealed (dfix:=dfix) (R:=R)).mono fun q hg =>
    occupationRunningSquare_le (fun x => f (shiftedTranslate x (q.1.1,q.2))) S q.1.2 hg
  refine (lintegral_mono_ae h).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_shifted_stationaryOccupation (fun w => (f w)^2) (hf.pow_const 2) (fun _ => sq_nonneg _) S]
  ring

theorem lintegral_shifted_L2_square (f : ShiftedEnvL2 dfix R) :
    (∫⁻ w,ENNReal.ofReal ((f w)^2) ∂shiftedEnvironmentLaw R dfix)=ENNReal.ofReal (‖f‖^2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).integrable_sq (Eventually.of_forall fun _ => sq_nonneg _),
    ← real_inner_self_eq_norm_sq,L2.inner_def]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by simp [pow_two]

theorem lintegral_shifted_gradient_square (f : ShiftedEnvL2 dfix R) (i : Axis) :
    (∫⁻ w,ENNReal.ofReal ((shiftedGradient i f w)^2) ∂shiftedEnvironmentLaw R dfix)=
      ENNReal.ofReal (‖shiftedTransLp (unitVec i) f-f‖^2) := by
  rw [← lintegral_shifted_L2_square]
  apply lintegral_congr_ae
  filter_upwards [Lp.coeFn_sub (shiftedTransLp (unitVec i) f) f,coeFn_shiftedTransLp (unitVec i) f]
    with w h1 h2
  rw [h1,Pi.sub_apply,h2]
  rfl

/-- The manuscript's (maxadd), for the independently shifted stationary environment
and the actual continuous-time walk, with an explicit universal constant. -/
theorem lintegral_shifted_occupationRunningSquare_resolvent_le (f : ShiftedEnvL2 dfix R)
    (S : ℝ≥0) (hS : 0<S) :
    (∫⁻ q : ShiftedWalkSpace dfix R,
      occupationRunningSquare (fun x => f (shiftedTranslate x (q.1.1,q.2))) S q.1.2 ∂shiftedAnnealedLaw dfix R) ≤
      ENNReal.ofReal (72*(S:ℝ)*⟪f,shiftedEnvResolvent (inv_pos.2 (show (0:ℝ)<S from hS)) f⟫) := by
  let lam := (S:ℝ)⁻¹
  have hpos : (0:ℝ)<S := hS
  have hlam : 0<lam := inv_pos.2 hpos
  let h := shiftedEnvResolvent hlam f
  let G := fun ω : ShiftedEnvironment dfix R => lam*h ω
  let V := fun i (ω : ShiftedEnvironment dfix R) => shiftedGradient i h ω/2
  let D := fun ω : ShiftedEnvironment dfix R => shiftedCurrentDivergence V ω
  have hh : Measurable (h : ShiftedEnvironment dfix R → ℝ) := (Lp.stronglyMeasurable h).measurable
  have hG : Measurable G := hh.const_mul _
  have hV i : Measurable (V i) := (measurable_shiftedGradient i hh).div_const _
  have hVI i : MemLp (V i) 2 (shiftedEnvironmentLaw R dfix) := by
    have hgrad := ((Lp.memLp h).comp_measurePreserving (measurePreserving_shiftedTranslate (unitVec i))).sub (Lp.memLp h)
    simpa [V,shiftedGradient,div_eq_mul_inv,mul_comm] using hgrad.const_mul (2:ℝ)⁻¹
  have hsplit : (f : ShiftedEnvironment dfix R → ℝ)=ᵐ[shiftedEnvironmentLaw R dfix] fun ω => G ω+D ω :=
    ae_shiftedEnvResolvent_split hlam f
  rw [lintegral_congr_ae (ae_shifted_occupationRunningSquare_congr hsplit S)]
  let A := fun q : ShiftedWalkSpace dfix R =>
    occupationRunningSquare (fun x => G (shiftedTranslate x (q.1.1,q.2))) S q.1.2
  let B := fun q : ShiftedWalkSpace dfix R =>
    occupationRunningSquare (fun x => D (shiftedTranslate x (q.1.1,q.2))) S q.1.2
  have hA : Measurable A := measurable_shifted_occupationRunningSquare G hG S
  have ha : (∫⁻ q,A q ∂shiftedAnnealedLaw dfix R)≤ENNReal.ofReal (‖h‖^2) := by
    refine (lintegral_shifted_occupationRunningSquare_le G hG S).trans_eq ?_
    have hGsq (ω : ShiftedEnvironment dfix R) : ENNReal.ofReal ((G ω)^2) =
        ENNReal.ofReal (lam^2)*ENNReal.ofReal ((h ω)^2) := by
      rw [show (G ω)^2=lam^2*(h ω)^2 by simp [G,mul_pow],ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [hGsq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_shifted_L2_square,
      ← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_pow S.coe_nonneg,
      ← ENNReal.ofReal_mul (sq_nonneg lam),← ENNReal.ofReal_mul (sq_nonneg (S:ℝ))]
    congr 1
    dsimp [lam]
    field_simp
  have hVsq (i : Axis) :
      (∫⁻ ω,ENNReal.ofReal ((V i ω)^2) ∂shiftedEnvironmentLaw R dfix) =
        ENNReal.ofReal (1/4:ℝ)*ENNReal.ofReal (‖shiftedTransLp (unitVec i) h-h‖^2) := by
    have he (ω : ShiftedEnvironment dfix R) : ENNReal.ofReal ((V i ω)^2) =
        ENNReal.ofReal (1/4:ℝ)*ENNReal.ofReal ((shiftedGradient i h ω)^2) := by
      rw [show (V i ω)^2=(1/4:ℝ)*(shiftedGradient i h ω)^2 by unfold V; ring,
        ENNReal.ofReal_mul (by norm_num)]
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_shifted_gradient_square]
  have hVsum : (∑ i : Axis, ∫⁻ ω,ENNReal.ofReal ((V i ω)^2) ∂shiftedEnvironmentLaw R dfix) =
      ENNReal.ofReal (⟪h,shiftedEnvH h⟫/2) := by
    simp_rw [hVsq]
    rw [← Finset.mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num : 0≤(1/4:ℝ)),inner_shiftedEnvH_self]
    congr 1
    ring
  have hb : (∫⁻ q,B q ∂shiftedAnnealedLaw dfix R)≤
      ENNReal.ofReal (36*(S:ℝ)*⟪h,shiftedEnvH h⟫) := by
    refine (lintegral_shifted_currentDivergenceRunningSquare_le V hV hVI S).trans_eq ?_
    rw [hVsum,← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_ofNat 72,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤72),
      ← ENNReal.ofReal_mul (by positivity : (0:ℝ)≤72*(S:ℝ))]
    congr 1
    ring
  have he : ⟪f,h⟫=lam*‖h‖^2+⟪h,shiftedEnvH h⟫ := inner_shiftedEnvResolvent hlam f
  have hfinal : 2*‖h‖^2+2*(36*(S:ℝ)*⟪h,shiftedEnvH h⟫)≤72*(S:ℝ)*⟪f,h⟫ := by
    rw [he]
    have hn : (S:ℝ)*lam=1 := mul_inv_cancel₀ hpos.ne'
    calc
      _ ≤ 72*‖h‖^2+72*(S:ℝ)*⟪h,shiftedEnvH h⟫ := by nlinarith [sq_nonneg ‖h‖]
      _ = _ := by linear_combination -72*‖h‖^2*hn
  have hpoint (q : ShiftedWalkSpace dfix R) :
    occupationRunningSquare (fun x => G (shiftedTranslate x (q.1.1,q.2))+D (shiftedTranslate x (q.1.1,q.2))) S q.1.2 ≤
        2*A q+2*B q := occupationRunningSquare_add_le _ _ _ _
  calc
    _ ≤ ∫⁻ q,2*A q+2*B q ∂shiftedAnnealedLaw dfix R := lintegral_mono hpoint
    _ = 2*(∫⁻ q,A q ∂shiftedAnnealedLaw dfix R)+2*(∫⁻ q,B q ∂shiftedAnnealedLaw dfix R) := by
      rw [lintegral_add_left (f:=fun q => (2:ℝ≥0∞)*A q) (measurable_const.mul hA),
        lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 2*ENNReal.ofReal (‖h‖^2)+2*ENNReal.ofReal (36*(S:ℝ)*⟪h,shiftedEnvH h⟫) :=
      add_le_add (mul_le_mul_right ha _) (mul_le_mul_right hb _)
    _ = ENNReal.ofReal (2*‖h‖^2+2*(36*(S:ℝ)*⟪h,shiftedEnvH h⟫)) := by
      have hn := inner_shiftedEnvH_nonneg h
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfinal

end OrientedLines
