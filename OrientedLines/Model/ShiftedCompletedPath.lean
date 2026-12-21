module
public import OrientedLines.Model.CurrentExponentialMaximum
public import OrientedLines.Model.ShiftedEnvironment

/-! # Stationarity and reversal with an independent uniform shift -/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete
variable {dfix R : ℕ} [NeZero R]

abbrev ShiftedWalkSpace (dfix R : ℕ) := (Environment dfix × WalkSpace) × CellShift R

noncomputable def shiftedAnnealedLaw (dfix R : ℕ) [NeZero R] :
    Measure (ShiftedWalkSpace dfix R) :=
  (annealedLaw dfix 0).prod (cellShiftLaw R)

instance : IsProbabilityMeasure (shiftedAnnealedLaw dfix R) := by
  unfold shiftedAnnealedLaw
  infer_instance

def shiftedEnvAtJump (n : ℕ) (q : ShiftedWalkSpace dfix R) :
    ShiftedEnvironment dfix R :=
  shiftedTranslate (walkState 0 q.1.2.2 n) (q.1.1,q.2)

theorem measurable_shiftedEnvAtJump (n : ℕ) :
    Measurable (shiftedEnvAtJump (dfix:=dfix) (R:=R) n) := by
  have hm : Measurable (fun p : Lattice × ShiftedEnvironment dfix R =>
      shiftedTranslate p.1 p.2) :=
    measurable_from_prod_countable_right fun x =>
      (measurePreserving_shiftedTranslate (R:=R) (dfix:=dfix) x).measurable
  exact hm.comp (((measurable_walkState 0 n).comp
    (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

/-- A weight depending only on the clock separates from the stationary
shifted environment at each jump index. -/
theorem lintegral_shifted_clock_mul_envAtJump (n : ℕ)
    (A : ClockSpace → ℝ≥0∞) (hA : Measurable A)
    (f : ShiftedEnvironment dfix R → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q,A q.1.2.1*f (shiftedEnvAtJump n q) ∂shiftedAnnealedLaw dfix R)=
      (∫⁻ g,A g ∂gapLaw)*(∫⁻ w,f w ∂shiftedEnvironmentLaw R dfix) := by
  let F : Environment dfix → ℝ≥0∞ := fun ω => ∫⁻ θ,f (ω,θ) ∂cellShiftLaw R
  have hF : Measurable F := hf.lintegral_prod_right'
  have hm : Measurable (fun q : ShiftedWalkSpace dfix R => A q.1.2.1*f (shiftedEnvAtJump n q)) :=
    (hA.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).mul
      (hf.comp (measurable_shiftedEnvAtJump n))
  rw [shiftedAnnealedLaw,lintegral_prod _ hm.aemeasurable,shiftedEnvironmentLaw,
    lintegral_prod _ hf.aemeasurable]
  have he (q : Environment dfix × WalkSpace) :
      (∫⁻ θ,A q.2.1*f (shiftedEnvAtJump n (q,θ)) ∂cellShiftLaw R)=
        A q.2.1*F (annealedEnvAtJump n q) := by
    have hm' : Measurable (fun θ : CellShift R => f (shiftedEnvAtJump n (q,θ))) :=
      hf.comp ((measurable_shiftedEnvAtJump n).comp (measurable_const.prodMk measurable_id))
    rw [lintegral_const_mul _ hm']
    change A q.2.1*(∫⁻ θ,f (annealedEnvAtJump n q,θ+cellResidue R (walkState 0 q.2.2 n)) ∂cellShiftLaw R)=_
    have hh : Measurable (fun θ : CellShift R => f (annealedEnvAtJump n q,θ)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    exact congrArg (fun u => A q.2.1*u)
      ((measurePreserving_cellShift_add R (cellResidue R (walkState 0 q.2.2 n))).lintegral_comp hh)
  simp_rw [he]
  exact lintegral_clock_mul_envAtJump n A hA F hF

/-- The reversed shifted path starts with the translated terminal shift,
and retains this shift when the orientations are reversed. -/
noncomputable def reversedShiftedWalk (S : ℝ≥0) (q : ShiftedWalkSpace dfix R) :
    ShiftedWalkSpace dfix R :=
  ((reverse (translate (continuousPath 0 q.1.2 S) q.1.1),reversedWalk S q.1.2),
    q.2+cellResidue R (continuousPath 0 q.1.2 S))

theorem measurable_reversedShiftedWalk (S : ℝ≥0) :
    Measurable (reversedShiftedWalk (dfix:=dfix) (R:=R) S) := by
  have hp : Measurable (fun q : ShiftedWalkSpace dfix R => continuousPath 0 q.1.2 S) :=
    (measurable_continuousPath 0 S).comp (measurable_snd.comp measurable_fst)
  have ht : Measurable (fun p : Lattice × Environment dfix => translate p.1 p.2) :=
    measurable_from_prod_countable_right measurable_translate
  exact ((measurable_reverse.comp (ht.comp (hp.prodMk (measurable_fst.comp measurable_fst)))).prodMk
    ((measurable_reversedWalk S).comp (measurable_snd.comp measurable_fst))).prodMk
    ((measurable_of_countable (fun p : CellShift R × Lattice => p.1+cellResidue R p.2)).comp
      (measurable_snd.prodMk hp))

/-- Exact finite-horizon reversal of the original annealed path together
with the independent uniform shift. -/
theorem lintegral_reversedShiftedWalk (S : ℝ≥0)
    (F : ShiftedWalkSpace dfix R → ℝ≥0∞) (hF : Measurable F)
    (hfinite : ∀ ω z θ, GoodGaps z.1 → ∀ N, (realizedJumpClock z.1).count S=N →
      F ((ω,completeWalk S (gapPrefix N z.1) (pathPrefix z.2 N)),θ)=F ((ω,z),θ)) :
    (∫⁻ q,F (reversedShiftedWalk S q) ∂shiftedAnnealedLaw dfix R)=
      ∫⁻ q,F q ∂shiftedAnnealedLaw dfix R := by
  have hm : Measurable (fun q : ShiftedWalkSpace dfix R => F (reversedShiftedWalk S q)) :=
    hF.comp (measurable_reversedShiftedWalk S)
  rw [shiftedAnnealedLaw,lintegral_prod _ hm.aemeasurable,lintegral_prod _ hF.aemeasurable]
  let G : Environment dfix × WalkSpace → ℝ≥0∞ := fun q => ∫⁻ θ,F (q,θ) ∂cellShiftLaw R
  have hG : Measurable G := hF.lintegral_prod_right'
  have h₁ (q : Environment dfix × WalkSpace) :
      (∫⁻ θ,F (reversedShiftedWalk S (q,θ)) ∂cellShiftLaw R)=
        G (reverse (translate (continuousPath 0 q.2 S) q.1),reversedWalk S q.2) := by
    let p := (reverse (translate (continuousPath 0 q.2 S) q.1),reversedWalk S q.2)
    exact (measurePreserving_cellShift_add R (cellResidue R (continuousPath 0 q.2 S))).lintegral_comp
      (hF.comp (measurable_const.prodMk measurable_id) : Measurable (fun θ => F (p,θ)))
  simp_rw [h₁]
  exact lintegral_reversedWalk S G hG fun ω z hg N hN =>
    lintegral_congr fun θ => hfinite ω z θ hg N hN

theorem ae_good_shiftedAnnealed :
    ∀ᵐ q : ShiftedWalkSpace dfix R ∂shiftedAnnealedLaw dfix R, GoodGaps q.1.2.1 :=
  (measurePreserving_fst (μ:=annealedLaw dfix 0) (ν:=cellShiftLaw R)).quasiMeasurePreserving.ae (ae_good_annealed dfix 0)

theorem measurable_shifted_stationaryOccupation (f : ShiftedEnvironment dfix R → ℝ)
    (hf : Measurable f) (t : ℝ≥0) :
    Measurable (fun q : ShiftedWalkSpace dfix R =>
      walkOccupation (fun x => f (shiftedTranslate x (q.1.1,q.2))) t q.1.2) := by
  let F (k : ℕ) (q : ShiftedWalkSpace dfix R) :=
    observedHolding t k q.1.2*f (shiftedEnvAtJump k q)
  have hF (k : ℕ) : Measurable (F k) :=
    (((measurable_history_holding t k).mono (walkHistoryFiltration.le t) le_rfl).comp
      (measurable_snd.comp measurable_fst)).mul (hf.comp (measurable_shiftedEnvAtJump k))
  have h := measurable_variable_sum F (fun q => (realizedJumpClock q.1.2.1).count t+1) hF
    ((((measurable_count t).comp measurable_fst).comp
      (measurable_snd.comp measurable_fst)).add_const 1)
  convert h using 1
  funext q
  exact walkOccupation_eq_sum_of_count_le _ t q.1.2 _ le_rfl

theorem measurable_shifted_rewardSum (r : ShiftedEnvironment dfix R → Choice → ℝ)
    (hr : ∀ c,Measurable (fun w => r w c)) (t : ℝ≥0) :
    Measurable (fun q : ShiftedWalkSpace dfix R =>
      walkRewardSum (fun x c => r (shiftedTranslate x (q.1.1,q.2)) c) t q.1.2) := by
  let F (k : ℕ) (q : ShiftedWalkSpace dfix R) := r (shiftedEnvAtJump k q) (q.1.2.2 k)
  have hm : Measurable (fun p : ShiftedEnvironment dfix R × Choice => r p.1 p.2) :=
    measurable_from_prod_countable_left hr
  have hF (k : ℕ) : Measurable (F k) :=
    hm.comp ((measurable_shiftedEnvAtJump k).prodMk
      ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  exact measurable_variable_sum F (fun q => (realizedJumpClock q.1.2.1).count t) hF
    (((measurable_count t).comp measurable_fst).comp (measurable_snd.comp measurable_fst))

/-- Stationary expectation of the actual shifted time integral. -/
theorem lintegral_shifted_stationaryOccupation (f : ShiftedEnvironment dfix R → ℝ)
    (hf : Measurable f) (hn : ∀ w,0≤f w) (t : ℝ≥0) :
    (∫⁻ q : ShiftedWalkSpace dfix R,ENNReal.ofReal
      (walkOccupation (fun x => f (shiftedTranslate x (q.1.1,q.2))) t q.1.2)
      ∂shiftedAnnealedLaw dfix R)=
      (t:ℝ≥0∞)*(∫⁻ w,ENNReal.ofReal (f w) ∂shiftedEnvironmentLaw R dfix) := by
  let F := ENNReal.ofReal ∘ f
  have hm : Measurable F := ENNReal.measurable_ofReal.comp hf
  have hM n : Measurable (fun q : ShiftedWalkSpace dfix R =>
      holdDuring 0 t n q.1.2.1*F (shiftedEnvAtJump n q)) :=
    (((measurable_holdDuring 0 t n).comp measurable_fst).comp
      (measurable_snd.comp measurable_fst)).mul (hm.comp (measurable_shiftedEnvAtJump n))
  calc
    _ = ∫⁻ q : ShiftedWalkSpace dfix R,∑' n,holdDuring 0 t n q.1.2.1*F (shiftedEnvAtJump n q)
          ∂shiftedAnnealedLaw dfix R := by
      apply lintegral_congr_ae
      filter_upwards [ae_good_shiftedAnnealed (dfix:=dfix) (R:=R)] with q hq
      have h := ofReal_walkOccupation_sub (fun x => f (shiftedTranslate x (q.1.1,q.2)))
        (fun x => hn _) (s:=0) (t:=t) bot_le q.1.2 hq
      rw [walkOccupation_zero,sub_zero] at h
      rw [h]
      exact tsum_congr fun n => mul_comm _ _
    _ = _ := by
      rw [lintegral_tsum (fun n => (hM n).aemeasurable)]
      simp_rw [lintegral_shifted_clock_mul_envAtJump _ _ (measurable_holdDuring 0 t _) F hm]
      rw [ENNReal.tsum_mul_right,← lintegral_tsum (fun n => (measurable_holdDuring 0 t n).aemeasurable)]
      have he : (∫⁻ g,∑' n,holdDuring 0 t n g ∂gapLaw)=(t:ℝ≥0∞) := by
        rw [lintegral_congr_ae (f:=fun g => ∑' n,holdDuring 0 t n g)
          (g:=fun _ => ENNReal.ofReal (t:ℝ)) (ae_goodGaps.mono fun g hg => by
            simpa only [sub_zero] using tsum_holdDuring g hg le_rfl t.coe_nonneg),
          lintegral_const,measure_univ,mul_one,ENNReal.ofReal_coe_nnreal]
      rw [he]
      rfl

/-- The shifted rate of a stationary marked reward. -/
noncomputable def shiftedRewardRate (r : ShiftedEnvironment dfix R → Choice → ℝ)
    (w : ShiftedEnvironment dfix R) : ℝ :=
  ∑ c : Choice,jumpRate w.1 0 c*r w c

omit [NeZero R] in
theorem measurable_shiftedRewardRate (r : ShiftedEnvironment dfix R → Choice → ℝ)
    (hr : ∀ c,Measurable (fun w => r w c)) : Measurable (shiftedRewardRate r) :=
  Finset.measurable_sum _ fun c _ => ((measurable_jumpRate 0 c).comp measurable_fst).mul (hr c)

omit [NeZero R] in
theorem shiftedRewardRate_translate (r : ShiftedEnvironment dfix R → Choice → ℝ)
    (w : ShiftedEnvironment dfix R) (x : Lattice) :
    rewardRate w.1 (fun z c => r (shiftedTranslate z w) c) x=
      shiftedRewardRate r (shiftedTranslate x w) := by
  simp only [rewardRate,shiftedRewardRate,shiftedTranslate,jumpRate_translate,add_zero]

theorem measurable_shifted_rewardRunningSquare (r : ShiftedEnvironment dfix R → Choice → ℝ)
    (hr : ∀ c,Measurable (fun w => r w c)) (S : ℝ≥0) :
    Measurable (fun q : ShiftedWalkSpace dfix R =>
      rewardRunningSquare q.1.1 (fun x c => r (shiftedTranslate x (q.1.1,q.2)) c) S q.1.2) := by
  simp_rw [rewardRunningSquare_eq_rat]
  apply Measurable.iSup
  intro a
  let t := min S (a:ℝ).toNNReal
  have h := (measurable_shifted_rewardSum r hr t).sub
    (measurable_shifted_stationaryOccupation (shiftedRewardRate r) (measurable_shiftedRewardRate r hr) t)
  refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ 2)
  convert h using 1
  funext q
  unfold compensatedReward
  congr 1
  congr 1
  funext x
  exact shiftedRewardRate_translate r (q.1.1,q.2) x

end OrientedLines
