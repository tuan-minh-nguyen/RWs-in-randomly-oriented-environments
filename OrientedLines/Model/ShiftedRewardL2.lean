module
public import OrientedLines.Model.ShiftedCurrentMaximum

/-! # Square-integrable marked rewards in the shifted model -/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete
variable {dfix R : ℕ} [NeZero R]

theorem cellShiftLaw_singleton_ne_zero (θ : CellShift R) :
    cellShiftLaw R {θ}≠0 := by
  rw [cellShiftLaw,Measure.smul_apply,Measure.count_singleton,smul_eq_mul,mul_one]
  simp

theorem memLp_shifted_section (f : ShiftedEnvironment dfix R → ℝ) (hf : Measurable f)
    (hI : MemLp f 2 (shiftedEnvironmentLaw R dfix)) (θ : CellShift R) :
    MemLp (fun ω => f (ω,θ)) 2 (environmentLaw dfix) := by
  have hm : Measurable (fun w : ShiftedEnvironment dfix R => ENNReal.ofReal ((f w)^2)) :=
    ENNReal.measurable_ofReal.comp (hf.pow_const 2)
  have hfin : (∫⁻ w,ENNReal.ofReal ((f w)^2) ∂shiftedEnvironmentLaw R dfix)≠⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable (hf.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)).2 hI.integrable_sq
  rw [shiftedEnvironmentLaw,lintegral_prod_symm _ hm.aemeasurable,lintegral_fintype] at hfin
  have hle : (∫⁻ ω,ENNReal.ofReal ((f (ω,θ))^2) ∂environmentLaw dfix)*cellShiftLaw R {θ}≤
      ∑ φ : CellShift R,(∫⁻ ω,ENNReal.ofReal ((f (ω,φ))^2) ∂environmentLaw dfix)*cellShiftLaw R {φ} :=
    Finset.single_le_sum (f:=fun φ : CellShift R => (∫⁻ ω,ENNReal.ofReal ((f (ω,φ))^2) ∂environmentLaw dfix)*cellShiftLaw R {φ}) (fun _ _ => bot_le) (Finset.mem_univ θ)
  have hfin' : (∫⁻ ω,ENNReal.ofReal ((f (ω,θ))^2) ∂environmentLaw dfix)≠⊤ := by
    intro h
    rw [h,ENNReal.top_mul (cellShiftLaw_singleton_ne_zero θ)] at hle
    exact hfin (top_le_iff.mp hle)
  have hm' : Measurable (fun ω => f (ω,θ)) := hf.comp (measurable_id.prodMk measurable_const)
  exact (memLp_two_iff_integrable_sq hm'.aestronglyMeasurable).2
    ((lintegral_ofReal_ne_top_iff_integrable (hm'.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)).1 hfin')

/-- Monotonicity in the observable, for the actual occupation integral. -/
theorem walkOccupation_mono_fun (f g : Lattice → ℝ) (h : ∀ x,f x≤g x)
    (t : ℝ≥0) (z : WalkSpace) : walkOccupation f t z≤walkOccupation g t z := by
  unfold walkOccupation
  exact intervalIntegral.integral_mono_on t.coe_nonneg
    ((realizedJumpClock z.1).intervalIntegrable_subordinate (fun n => f (walkState 0 z.2 n)) 0 t)
    ((realizedJumpClock z.1).intervalIntegrable_subordinate (fun n => g (walkState 0 z.2 n)) 0 t)
    (fun _ _ => h _)

theorem rewardRate_mono_fun (ω : Environment dfix) (r s : Lattice → Choice → ℝ)
    (h : ∀ x c,r x c≤s x c) (x : Lattice) : rewardRate ω r x≤rewardRate ω s x :=
  Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h x c) (jumpRate_nonneg _ _ _)

theorem walkRewardSum_mono_fun (r s : Lattice → Choice → ℝ) (h : ∀ x c,r x c≤s x c)
    (t : ℝ≥0) (z : WalkSpace) : walkRewardSum r t z≤walkRewardSum s t z :=
  Finset.sum_le_sum fun _ _ => h _ _

/-- An almost-sure quenched martingale and its squared-jump compensator
for every initial shift, using a finite integrable envelope only for
integrability (not for the final bound). -/
theorem ae_shiftedReward_martingales (r : ShiftedEnvironment dfix R → Choice → ℝ)
    (hr : ∀ c,Measurable (fun w => r w c))
    (hI : ∀ c,MemLp (fun w => r w c) 2 (shiftedEnvironmentLaw R dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ θ : CellShift R,
      let p : Lattice → Choice → ℝ := fun x c => r (shiftedTranslate x (ω,θ)) c
      Martingale (compensatedReward ω p) walkHistoryFiltration (quenchedLaw ω 0) ∧
      (∀ t,MemLp (compensatedReward ω p t) 2 (quenchedLaw ω 0)) ∧
      (∀ t,Integrable (walkOccupation (rewardRate ω (fun x c => (p x c)^2)) t) (quenchedLaw ω 0)) ∧
      Martingale (fun (t : ℝ≥0) (z : WalkSpace) => (compensatedReward ω p t z)^2-
        walkOccupation (rewardRate ω (fun x c => (p x c)^2)) t z)
        walkHistoryFiltration (quenchedLaw ω 0) := by
  let e : Environment dfix → Choice → ℝ := fun ω c => ∑ θ : CellShift R,|r (ω,θ) c|
  have he (ω : Environment dfix) (θ : CellShift R) (c : Choice) : |r (ω,θ) c|≤e ω c :=
    Finset.single_le_sum (fun φ _ => abs_nonneg (r (ω,φ) c)) (Finset.mem_univ θ)
  have hen (ω : Environment dfix) (c : Choice) : 0≤e ω c :=
    Finset.sum_nonneg fun φ _ => abs_nonneg _
  have hem (c : Choice) : Measurable (fun ω => e ω c) :=
    Finset.measurable_sum _ fun θ _ => ((hr c).comp (measurable_id.prodMk measurable_const)).abs
  have heI (c : Choice) : MemLp (fun ω => e ω c) 2 (environmentLaw dfix) :=
    memLp_finsetSum _ fun θ _ => (memLp_shifted_section _ (hr c) (hI c) θ).abs
  have hV := ae_memLp_rewardSum_occupation e hem heI
  have hH := ae_integrable_stationary_rate_of_integrable (fun ω c => (e ω c)^2)
    (fun _ _ => sq_nonneg _) (fun c => (hem c).pow_const 2) (fun c => (heI c).integrable_sq)
  filter_upwards [hV,hH] with ω hv hh
  intro θ
  dsimp only
  let p : Lattice → Choice → ℝ := fun x c => r (shiftedTranslate x (ω,θ)) c
  let q : Lattice → Choice → ℝ := fun x c => e (translate x ω) c
  have hdom (x : Lattice) (c : Choice) : |p x c|≤q x c := he _ _ _
  have hqn (x : Lattice) (c : Choice) : 0≤q x c := hen _ _
  have hpos (t : ℝ≥0) : Integrable (walkOccupation
      (rewardRate ω (fun x c => max (p x c) 0)) t) (quenchedLaw ω 0) := by
    apply ((hv t).2.integrable (by norm_num)).mono_nonneg
    · exact ((measurable_history_occupation _ t).mono (walkHistoryFiltration.le t) le_rfl).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by
        simpa only [walkOccupation_zero] using walkOccupation_mono _
          (rewardRate_nonneg ω _ (fun x c => le_max_right _ _)) (show (0:ℝ≥0)≤t from bot_le) z
    · exact Eventually.of_forall fun z => walkOccupation_mono_fun _ _
        (rewardRate_mono_fun ω _ _ (fun x c => max_le ((le_abs_self _).trans (hdom x c)) (hqn x c))) t z
  have hneg (t : ℝ≥0) : Integrable (walkOccupation
      (rewardRate ω (fun x c => max (-p x c) 0)) t) (quenchedLaw ω 0) := by
    apply ((hv t).2.integrable (by norm_num)).mono_nonneg
    · exact ((measurable_history_occupation _ t).mono (walkHistoryFiltration.le t) le_rfl).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by
        simpa only [walkOccupation_zero] using walkOccupation_mono _
          (rewardRate_nonneg ω _ (fun x c => le_max_right _ _)) (show (0:ℝ≥0)≤t from bot_le) z
    · exact Eventually.of_forall fun z => walkOccupation_mono_fun _ _
        (rewardRate_mono_fun ω _ _ (fun x c => max_le ((neg_le_abs _).trans (hdom x c)) (hqn x c))) t z
  have hm := martingale_compensatedReward ω p hpos hneg
  have hVar (t : ℝ≥0) : MemLp (rewardVariationBound ω p t) 2 (quenchedLaw ω 0) := by
    apply ((hv t).1.add (hv t).2).mono'
    · exact (((measurable_history_rewardSum _ t).mono (walkHistoryFiltration.le t) le_rfl).add
        ((measurable_history_occupation _ t).mono (walkHistoryFiltration.le t) le_rfl)).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (rewardVariationBound_nonneg ω p t z)]
        exact add_le_add (walkRewardSum_mono_fun _ _ hdom t z)
          (walkOccupation_mono_fun _ _ (rewardRate_mono_fun ω _ _ hdom) t z)
  have hpI (t : ℝ≥0) : MemLp (compensatedReward ω p t) 2 (quenchedLaw ω 0) := by
    apply (hVar t).mono' ((hm.stronglyAdapted t).mono (walkHistoryFiltration.le t)).aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      have h := abs_compensatedReward_sub_le ω p (show (0:ℝ≥0)≤t from bot_le) z
      simpa [Real.norm_eq_abs,compensatedReward,rewardVariationBound,walkRewardSum_zero,walkOccupation_zero] using h
  have hqI (t : ℝ≥0) : Integrable (walkOccupation (rewardRate ω (fun x c => (p x c)^2)) t)
      (quenchedLaw ω 0) := by
    apply (hh t).mono_nonneg
    · exact ((measurable_history_occupation _ t).mono (walkHistoryFiltration.le t) le_rfl).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by
        simpa only [walkOccupation_zero] using walkOccupation_mono _
          (rewardRate_nonneg ω _ (fun x c => sq_nonneg _)) (show (0:ℝ≥0)≤t from bot_le) z
    · exact Eventually.of_forall fun z => walkOccupation_mono_fun _ _
        (rewardRate_mono_fun ω _ _ (fun x c => by
          have h := mul_self_le_mul_self (abs_nonneg (p x c)) (hdom x c)
          simpa only [← sq,sq_abs] using h)) t z
  exact ⟨hm,hpI,hqI,martingale_compensatedReward_sq_sub_rate ω p hm hpI hVar hqI⟩

/-- Shifted continuous-time Doob estimate with the exact integrated
quadratic rate, independent of the shift period. -/
theorem lintegral_shifted_rewardRunningSquare_le (r : ShiftedEnvironment dfix R → Choice → ℝ)
    (hr : ∀ c,Measurable (fun w => r w c))
    (hI : ∀ c,MemLp (fun w => r w c) 2 (shiftedEnvironmentLaw R dfix)) (S : ℝ≥0) :
    (∫⁻ q : ShiftedWalkSpace dfix R,rewardRunningSquare q.1.1
      (fun x c => r (shiftedTranslate x (q.1.1,q.2)) c) S q.1.2 ∂shiftedAnnealedLaw dfix R)≤
      4*(S:ℝ≥0∞)*(∫⁻ w,ENNReal.ofReal (shiftedRewardRate (fun η c => (r η c)^2) w)
        ∂shiftedEnvironmentLaw R dfix) := by
  let f := shiftedRewardRate (fun η c => (r η c)^2)
  have hf : Measurable f := measurable_shiftedRewardRate _ (fun c => (hr c).pow_const 2)
  have hn (w : ShiftedEnvironment dfix R) : 0≤f w :=
    Finset.sum_nonneg fun c _ => mul_nonneg (jumpRate_nonneg _ _ _) (sq_nonneg _)
  rw [mul_assoc,← lintegral_shifted_stationaryOccupation f hf hn S,
    ← lintegral_const_mul' 4 _ (by norm_num)]
  let A : ShiftedWalkSpace dfix R → ℝ≥0∞ := fun q => rewardRunningSquare q.1.1
    (fun x c => r (shiftedTranslate x (q.1.1,q.2)) c) S q.1.2
  let B : ShiftedWalkSpace dfix R → ℝ≥0∞ := fun q => 4*ENNReal.ofReal
    (walkOccupation (fun x => f (shiftedTranslate x (q.1.1,q.2))) S q.1.2)
  have hA : Measurable A := measurable_shifted_rewardRunningSquare r hr S
  have hB : Measurable B := measurable_const.mul
    (ENNReal.measurable_ofReal.comp (measurable_shifted_stationaryOccupation f hf S))
  change (∫⁻ q,A q ∂shiftedAnnealedLaw dfix R)≤∫⁻ q,B q ∂shiftedAnnealedLaw dfix R
  rw [shiftedAnnealedLaw,lintegral_prod_symm _ hA.aemeasurable,lintegral_prod_symm _ hB.aemeasurable]
  apply lintegral_mono
  intro θ
  have hAθ : Measurable (fun q : Environment dfix × WalkSpace => A (q,θ)) :=
    hA.comp (measurable_id.prodMk measurable_const)
  have hBθ : Measurable (fun q : Environment dfix × WalkSpace => B (q,θ)) :=
    hB.comp (measurable_id.prodMk measurable_const)
  change (∫⁻ q,A (q,θ) ∂annealedLaw dfix 0)≤∫⁻ q,B (q,θ) ∂annealedLaw dfix 0
  rw [lintegral_annealedLaw 0 _ hAθ,lintegral_annealedLaw 0 _ hBθ]
  apply lintegral_mono_ae
  filter_upwards [ae_shiftedReward_martingales r hr hI] with ω hw
  obtain ⟨hM,hMI,hHI,hQ⟩ := hw θ
  let p : Lattice → Choice → ℝ := fun x c => r (shiftedTranslate x (ω,θ)) c
  have hmax := lintegral_rewardRunningSquare_le ω p S hM hMI
  rw [integral_compensatedReward_sq_eq ω p hQ hMI hHI S,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)] at hmax
  have hn' : 0 ≤ᵐ[quenchedLaw ω 0] walkOccupation
      (rewardRate ω (fun x c => (p x c)^2)) S :=
    Eventually.of_forall fun z => by
      change (0:ℝ)≤walkOccupation (rewardRate ω (fun x c => (p x c)^2)) S z
      simpa only [walkOccupation_zero] using walkOccupation_mono _
        (rewardRate_nonneg ω _ (fun x c => sq_nonneg _)) (show (0:ℝ≥0)≤S from bot_le) z
  rw [ofReal_integral_eq_lintegral_ofReal (hHI S) hn',
    show rewardRate ω (fun x c => (p x c)^2)=fun x => f (shiftedTranslate x (ω,θ)) from
      funext fun x => shiftedRewardRate_translate (fun η c => (r η c)^2) (ω,θ) x] at hmax
  change (∫⁻ z,rewardRunningSquare ω p S z ∂quenchedLaw ω 0)≤
    ∫⁻ z,4*ENNReal.ofReal (walkOccupation (fun x => f (shiftedTranslate x (ω,θ))) S z) ∂quenchedLaw ω 0
  rw [lintegral_const_mul' _ _ (by norm_num)]
  simpa only [ENNReal.ofReal_ofNat] using hmax

theorem memLp_shiftedCurrentReward (V : Axis → ShiftedEnvironment dfix R → ℝ)
    (hI : ∀ i,MemLp (V i) 2 (shiftedEnvironmentLaw R dfix)) (c : Choice) :
    MemLp (fun w => shiftedCurrentReward V w c) 2 (shiftedEnvironmentLaw R dfix) := by
  unfold shiftedCurrentReward currentReward
  split
  · simpa using hI c.1
  · exact ((hI c.1).comp_measurePreserving (measurePreserving_shiftedTranslate _)).neg

theorem lintegral_shiftedCurrentDensity (V : Axis → ShiftedEnvironment dfix R → ℝ)
    (hV : ∀ i,Measurable (V i)) :
    (∫⁻ w,ENNReal.ofReal (shiftedCurrentDensity V w) ∂shiftedEnvironmentLaw R dfix)=
      2*∑ i : Axis,∫⁻ w,ENNReal.ofReal ((V i w)^2) ∂shiftedEnvironmentLaw R dfix := by
  simp only [shiftedCurrentDensity,ENNReal.ofReal_sum_of_nonneg (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [lintegral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have ha : Measurable (fun w => ENNReal.ofReal ((V i w)^2)) :=
      ENNReal.measurable_ofReal.comp ((hV i).pow_const 2)
    have hb : Measurable (fun w => ENNReal.ofReal ((V i (shiftedTranslate (-unitVec i) w))^2)) :=
      ha.comp (measurePreserving_shiftedTranslate _).measurable
    rw [lintegral_add_left ha]
    have he := (measurePreserving_shiftedTranslate (R:=R) (dfix:=dfix) (-unitVec i)).lintegral_comp ha
    rw [he,two_mul]
  · exact fun i _ => (ENNReal.measurable_ofReal.comp ((hV i).pow_const 2)).add
      (ENNReal.measurable_ofReal.comp (((hV i).comp
        (measurePreserving_shiftedTranslate _).measurable).pow_const 2))

theorem lintegral_shifted_currentRunningSquare_le (V : Axis → ShiftedEnvironment dfix R → ℝ)
    (hV : ∀ i,Measurable (V i)) (hI : ∀ i,MemLp (V i) 2 (shiftedEnvironmentLaw R dfix))
    (S : ℝ≥0) :
    (∫⁻ q : ShiftedWalkSpace dfix R,rewardRunningSquare q.1.1
      (currentReward (fun i x => V i (shiftedTranslate x (q.1.1,q.2)))) S q.1.2 ∂shiftedAnnealedLaw dfix R)≤
      8*(S:ℝ≥0∞)*∑ i : Axis,∫⁻ w,ENNReal.ofReal ((V i w)^2) ∂shiftedEnvironmentLaw R dfix := by
  have h := lintegral_shifted_rewardRunningSquare_le (shiftedCurrentReward V)
    (measurable_shiftedCurrentReward V hV) (memLp_shiftedCurrentReward V hI) S
  simp_rw [shiftedCurrentReward_translate] at h
  refine h.trans ?_
  calc
    _ ≤ 4*(S:ℝ≥0∞)*(∫⁻ w,ENNReal.ofReal (shiftedCurrentDensity V w) ∂shiftedEnvironmentLaw R dfix) := by
      apply mul_le_mul_right
      exact lintegral_mono fun w => ENNReal.ofReal_le_ofReal (shiftedCurrentReward_rate_le V w)
    _ = _ := by rw [lintegral_shiftedCurrentDensity V hV]; ring

theorem measurePreserving_shiftedReverse :
    MeasurePreserving (shiftedReverse (dfix:=dfix) (R:=R))
      (shiftedEnvironmentLaw R dfix) (shiftedEnvironmentLaw R dfix) :=
  measurePreserving_reverse.prod (MeasurePreserving.id _)

/-- The current maximum estimate (curmax) with the independent shift. -/
theorem lintegral_shifted_currentDivergenceRunningSquare_le
    (V : Axis → ShiftedEnvironment dfix R → ℝ) (hV : ∀ i,Measurable (V i))
    (hI : ∀ i,MemLp (V i) 2 (shiftedEnvironmentLaw R dfix)) (S : ℝ≥0) :
    (∫⁻ q : ShiftedWalkSpace dfix R,occupationRunningSquare
      (fun z => shiftedCurrentDivergence V (shiftedTranslate z (q.1.1,q.2))) S q.1.2
      ∂shiftedAnnealedLaw dfix R)≤
      72*(S:ℝ≥0∞)*∑ i : Axis,∫⁻ w,ENNReal.ofReal ((V i w)^2) ∂shiftedEnvironmentLaw R dfix := by
  let W : Axis → ShiftedEnvironment dfix R → ℝ := fun i w => V i (shiftedReverse w)
  let A : ShiftedWalkSpace dfix R → ℝ≥0∞ := fun q => rewardRunningSquare q.1.1
    (currentReward (fun i x => V i (shiftedTranslate x (q.1.1,q.2)))) S q.1.2
  let B : ShiftedWalkSpace dfix R → ℝ≥0∞ := fun q => rewardRunningSquare q.1.1
    (currentReward (fun i x => W i (shiftedTranslate x (q.1.1,q.2)))) S q.1.2
  have hW i : Measurable (W i) := (hV i).comp measurable_shiftedReverse
  have hWI i : MemLp (W i) 2 (shiftedEnvironmentLaw R dfix) :=
    (hI i).comp_measurePreserving measurePreserving_shiftedReverse
  have hA : Measurable A := by
    have h := measurable_shifted_rewardRunningSquare (shiftedCurrentReward V)
      (measurable_shiftedCurrentReward V hV) S
    simpa only [shiftedCurrentReward_translate] using h
  have hB : Measurable B := by
    have h := measurable_shifted_rewardRunningSquare (shiftedCurrentReward W)
      (measurable_shiftedCurrentReward W hW) S
    simpa only [shiftedCurrentReward_translate] using h
  have hR := lintegral_reversedShiftedWalk S B hB (fun ω z θ hg N hN =>
    completeWalk_rewardRunningSquare S z hg N hN ω _)
  have ha := lintegral_shifted_currentRunningSquare_le V hV hI S
  have hb := lintegral_shifted_currentRunningSquare_le W hW hWI S
  change (∫⁻ q,B q ∂shiftedAnnealedLaw dfix R)≤_ at hb
  rw [← hR] at hb
  have hsq (i : Axis) : (∫⁻ w,ENNReal.ofReal ((W i w)^2) ∂shiftedEnvironmentLaw R dfix)=
      ∫⁻ w,ENNReal.ofReal ((V i w)^2) ∂shiftedEnvironmentLaw R dfix :=
    measurePreserving_shiftedReverse.lintegral_comp (ENNReal.measurable_ofReal.comp ((hV i).pow_const 2))
  simp_rw [hsq] at hb
  have hq : ∀ᵐ q : Environment dfix × WalkSpace ∂annealedLaw dfix 0,
      ∀ a : ℚ,∀ k,(realizedJumpClock q.2.1).jumpTime k≠(min S (a:ℝ).toNNReal:ℝ) :=
    ae_all_iff.2 fun a => ae_no_fixed_jump_annealed (min S (a:ℝ).toNNReal:ℝ)
  have hmp := (measurePreserving_fst (μ:=annealedLaw dfix 0) (ν:=cellShiftLaw R)).quasiMeasurePreserving
  have hp : ∀ᵐ q : ShiftedWalkSpace dfix R ∂shiftedAnnealedLaw dfix R,
      occupationRunningSquare (fun z => shiftedCurrentDivergence V (shiftedTranslate z (q.1.1,q.2)))
        S q.1.2≤3*A q+6*B (reversedShiftedWalk S q) := by
    filter_upwards [ae_good_shiftedAnnealed (dfix:=dfix) (R:=R),
      hmp.ae (ae_no_fixed_jump_annealed (dfix:=dfix) S),hmp.ae hq] with q hg hno hqt
    let w : ShiftedEnvironment dfix R := (q.1.1,q.2)
    let X := continuousPath 0 q.1.2 S
    let U : Axis → Lattice → ℝ := fun i z => V i (shiftedTranslate z w)
    let w' : ShiftedEnvironment dfix R := ((reversedShiftedWalk S q).1.1,(reversedShiftedWalk S q).2)
    have hw : w'=shiftedReverse (shiftedTranslate X w) := rfl
    have he (z : Lattice) : shiftedReverse (shiftedTranslate z w')=shiftedTranslate (z+X) w := by
      rw [hw,← shiftedReverse_translate,shiftedReverse_reverse,shiftedTranslate_comp]
    have he' : B (reversedShiftedWalk S q)=rewardRunningSquare (translate X (reverse q.1.1))
        (currentReward (fun i z => U i (z+X))) S (reversedWalk S q.1.2) := by
      dsimp [B]
      change rewardRunningSquare _ (currentReward (fun i z => W i (shiftedTranslate z w')))
        S _=_
      simp_rw [show ∀ i z,W i (shiftedTranslate z w')=U i (z+X) from fun i z => by
        dsimp [W,U]
        rw [he]]
      rfl
    rw [he']
    simp only [shiftedCurrentDivergence_translate,occupationRunningSquare,walkOccupation]
    simp_rw [intervalIntegral.integral_neg,neg_sq]
    exact occupationRunningSquare_current_le S q.1.1 q.1.2 hg hno hqt U
  calc
    _ ≤ ∫⁻ q,3*A q+6*B (reversedShiftedWalk S q) ∂shiftedAnnealedLaw dfix R := lintegral_mono_ae hp
    _ = 3*(∫⁻ q,A q ∂shiftedAnnealedLaw dfix R)+6*(∫⁻ q,B (reversedShiftedWalk S q) ∂shiftedAnnealedLaw dfix R) := by
      rw [lintegral_add_left (f:=fun q => (3:ℝ≥0∞)*A q) (measurable_const.mul hA),
        lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 3*(8*(S:ℝ≥0∞)*∑ i : Axis,∫⁻ w,ENNReal.ofReal ((V i w)^2) ∂shiftedEnvironmentLaw R dfix)+
        6*(8*(S:ℝ≥0∞)*∑ i : Axis,∫⁻ w,ENNReal.ofReal ((V i w)^2) ∂shiftedEnvironmentLaw R dfix) := by
      exact add_le_add (mul_le_mul_right ha _) (mul_le_mul_right hb _)
    _ = _ := by ring

end OrientedLines
