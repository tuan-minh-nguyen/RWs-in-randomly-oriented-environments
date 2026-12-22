module
public import OrientedLines.Model.MartingaleApproximation
public import OrientedLines.Model.MixedQuenchedLimit

/-! # Martingale approximation with arbitrary square-integrable correctors -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Finset WithLp Asymptotics
open scoped ENNReal NNReal Topology OrientedLines
namespace OrientedLines
open Discrete Analysis
variable {dfix R : ℕ} [NeZero R]

noncomputable def correctorNormalizedReward (u : Axis→ShiftedEnvironment dfix R→ℝ)
    (a T : ℝ) (w : ShiftedEnvironment dfix R) (c : Choice) (i : Axis) : ℝ :=
  shiftedProjectedCorrectedReward (Pi.single i 1) (u i) w c /
    (if i.val<dfix then a else Real.sqrt T)

noncomputable def correctorVectorJumpFourth (u : Axis→ShiftedEnvironment dfix R→ℝ)
    (a T : ℝ) (S : ℝ≥0) (q : ShiftedWalkSpace dfix R) : ℝ≥0∞ :=
  ∑' n,ENNReal.ofReal ((∑ i : Axis,(correctorNormalizedReward u a T (shiftedEnvAtJump n q) (q.1.2.2 n) i)^2)^2)*
    jumpDuring 0 S n q.1.2.1


theorem measurable_correctorNormalizedReward (u : Axis→ShiftedEnvironment dfix R→ℝ)
    (hu : ∀ i,Measurable (u i)) (a T : ℝ) (c : Choice) (i : Axis) :
    Measurable (fun w : ShiftedEnvironment dfix R=>correctorNormalizedReward u a T w c i) :=
  (measurable_shiftedProjectedCorrectedReward _ _ (hu i) c).div_const _

theorem measurable_correctorVectorJumpFourth
    (u : Axis→ShiftedEnvironment dfix R→ℝ)
    (hu : ∀ i,Measurable (u i)) (a T : ℝ) (S : ℝ≥0) :
    Measurable (correctorVectorJumpFourth (R:=R) u a T S) := by
  unfold correctorVectorJumpFourth
  apply Measurable.tsum
  intro n
  have hn (i : Axis) : Measurable (fun p : ShiftedEnvironment dfix R×Choice=>correctorNormalizedReward u a T p.1 p.2 i) :=
    measurable_from_prod_countable_left fun c=>measurable_correctorNormalizedReward u hu a T c i
  have hc : Measurable (fun q : ShiftedWalkSpace dfix R=>q.1.2.2 n) :=
    (measurable_pi_apply n).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hsum : Measurable (fun q : ShiftedWalkSpace dfix R=>∑ i : Axis,
      (correctorNormalizedReward u a T (shiftedEnvAtJump n q) (q.1.2.2 n) i)^2) :=
    Finset.measurable_sum _ fun i _=>((hn i).comp ((measurable_shiftedEnvAtJump n).prodMk hc)).pow_const 2
  exact (ENNReal.measurable_ofReal.comp (hsum.pow_const 2)).mul
    ((measurable_jumpDuring 0 S n).comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))

noncomputable def correctorMartingale (u : Axis→ShiftedEnvironment dfix R→ℝ)
    (a T : ℝ) (w : ShiftedEnvironment dfix R) (i : Axis) (t : ℝ≥0) (z : WalkSpace) : ℝ :=
  compensatedReward w.1 (fun x c=>correctorNormalizedReward u a T (shiftedTranslate x w) c i) t z

noncomputable def correctorCovariation (u : Axis→ShiftedEnvironment dfix R→ℝ)
    (a T : ℝ) (w : ShiftedEnvironment dfix R) (i j : Axis) (t : ℝ≥0) (z : WalkSpace) : ℝ :=
  walkOccupation (rewardRate w.1 (fun x c=>correctorNormalizedReward u a T (shiftedTranslate x w) c i*
    correctorNormalizedReward u a T (shiftedTranslate x w) c j)) t z

theorem memLp_correctorNormalizedReward (u : Axis→ShiftedEnvironment dfix R→ℝ)
    (a T : ℝ) (h : ∀ i,MemLp (u i) 2 (shiftedEnvironmentLaw R dfix))
    (i : Axis) (c : Choice) :
    MemLp (fun w : ShiftedEnvironment dfix R=>correctorNormalizedReward u a T w c i) 2 (shiftedEnvironmentLaw R dfix) :=
  by
    unfold correctorNormalizedReward
    simp_rw [div_eq_mul_inv]
    exact (memLp_shiftedProjectedCorrectedReward _ _ (h i) c).const_mul _ |> fun hp=> by
      simpa only [mul_comm] using hp

theorem ae_correctorMartingale_covariations (u : Axis→ShiftedEnvironment dfix R→ℝ)
    (hu : ∀ i,Measurable (u i)) (a T : ℝ)
    (h : ∀ i,MemLp (u i) 2 (shiftedEnvironmentLaw R dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ θ : CellShift R,
      (∀ i,Martingale (correctorMartingale u a T (ω,θ) i) walkHistoryFiltration (quenchedLaw ω 0) ∧
        (∀ t,MemLp (correctorMartingale u a T (ω,θ) i t) 2 (quenchedLaw ω 0)) ∧
        (∀ z,correctorMartingale u a T (ω,θ) i 0 z=0)) ∧
      (∀ i j,IsStronglyPredictable walkHistoryFiltration (correctorCovariation u a T (ω,θ) i j) ∧
        (∀ z,Continuous (fun t=>correctorCovariation u a T (ω,θ) i j t z)) ∧
        Martingale (fun t z=>correctorMartingale u a T (ω,θ) i t z*correctorMartingale u a T (ω,θ) j t z-
          correctorCovariation u a T (ω,θ) i j t z) walkHistoryFiltration (quenchedLaw ω 0)) := by
  let r (i : Axis) := fun (w : ShiftedEnvironment dfix R) c=>correctorNormalizedReward u a T w c i
  have hr (i : Axis) := fun c=>measurable_correctorNormalizedReward (R:=R) u hu a T c i
  have hI (i : Axis) := fun c=>memLp_correctorNormalizedReward u a T h i c
  have hM := ae_all_iff.2 (fun i=>ae_shiftedReward_martingales (r i) (hr i) (hI i))
  have hC := ae_all_iff.2 (fun i=>ae_all_iff.2 (fun j=>ae_shiftedReward_cross_martingale (r i) (r j) (hr i) (hr j) (hI i) (hI j)))
  filter_upwards [hM,hC] with ω hωM hωC
  intro θ
  constructor
  · intro i
    refine ⟨(hωM i θ).1,(hωM i θ).2.1,?_⟩
    intro z
    simp [correctorMartingale,compensatedReward,walkRewardSum_zero,walkOccupation_zero]
  · intro i j
    exact ⟨stronglyPredictable_rewardCross _ _ _,fun z=>continuous_walkOccupation _ z,hωC i j θ⟩

omit [NeZero R] in
noncomputable def smoothCorrectorMartingale (u : Axis→ShiftedEnvironment dfix R→ℝ)
    (a T : ℝ) (w : ShiftedEnvironment dfix R) (i : Axis) (t : ℝ≥0) (z : WalkSpace) : ℝ :=
  let r := fun x c=>correctorNormalizedReward u a T (shiftedTranslate x w) c i
  smoothRewardSum r t z-walkOccupation (rewardRate w.1 r) t z

omit [NeZero R] in
theorem continuous_smoothCorrectorMartingale (u : Axis→ShiftedEnvironment dfix R→ℝ)
    (a T : ℝ) (w : ShiftedEnvironment dfix R) (i : Axis) (z : WalkSpace) :
    Continuous (fun t=>smoothCorrectorMartingale u a T w i t z) :=
  (continuous_smoothRewardSum _ z).sub (continuous_walkOccupation _ z)

omit [NeZero R] in
theorem measurable_smoothCorrectorMartingale (u : Axis→ShiftedEnvironment dfix R→ℝ)
    (a T : ℝ) (w : ShiftedEnvironment dfix R) (i : Axis) (t : ℝ≥0) :
    Measurable (smoothCorrectorMartingale u a T w i t) :=
  (measurable_smoothRewardSum _ t).sub ((measurable_history_occupation _ t).mono (walkHistoryFiltration.le t) le_rfl)

omit [NeZero R] in
theorem correctorMartingale_smooth_error_four_le (u : Axis→ShiftedEnvironment dfix R→ℝ)
    (a T : ℝ) (S : ℝ≥0) (q : ShiftedWalkSpace dfix R) (hgood : GoodGaps q.1.2.1)
    (t : ℝ≥0) (ht : t≤S) :
    ENNReal.ofReal ((∑ i : Axis, (correctorMartingale u a T (q.1.1,q.2) i t q.1.2-
        smoothCorrectorMartingale u a T (q.1.1,q.2) i t q.1.2)^2)^2)≤
      correctorVectorJumpFourth u a T S q := by
  let c := realizedJumpClock q.1.2.1
  let N := c.count t
  have h (i : Axis) : correctorMartingale u a T (q.1.1,q.2) i t q.1.2-
      smoothCorrectorMartingale u a T (q.1.1,q.2) i t q.1.2 =
      if N=0 then 0 else (1-rewardRamp c (N-1) t)*correctorNormalizedReward u a T
        (shiftedEnvAtJump (N-1) q) (q.1.2.2 (N-1)) i := by
    unfold correctorMartingale smoothCorrectorMartingale compensatedReward
    rw [sub_sub_sub_cancel_right]
    exact smoothRewardSum_difference _ _ _
  simp_rw [h]
  by_cases hN : N=0
  · simp [hN]
  · simp only [hN,if_false]
    have hjump : jumpDuring 0 S (N-1) q.1.2.1=1 := by
      have hpos : 0<c.jumpTime (N-1) := c.first_pos.trans_le (c.strictMono.monotone (Nat.zero_le _))
      have hle : c.jumpTime (N-1)≤(S:ℝ) := (c.jumpTime_le_of_lt_count (show N-1<c.count t by omega)).trans (by exact_mod_cast ht)
      have he : c.jumpTime (N-1)=arrivalTime q.1.2.1 (N-1) := by
        dsimp [c]
        rw [realizedJumpClock_of_good _ hgood,goodJumpClock_jumpTime]
      simp [jumpDuring,Set.indicator,←he,hpos,hle]
    refine le_trans ?_ (ENNReal.le_tsum (f:=fun n=>ENNReal.ofReal ((∑ i : Axis,
      (correctorNormalizedReward u a T (shiftedEnvAtJump n q) (q.1.2.2 n) i)^2)^2)*
      jumpDuring 0 S n q.1.2.1) (N-1))
    rw [hjump,mul_one]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _=>sq_nonneg _) ?_ 2
    apply Finset.sum_le_sum
    intro i _
    rw [mul_pow]
    have hfactor : (1-rewardRamp c (N-1) t)^2≤1 := by
      have h₀ := rewardRamp_nonneg c (N-1) t
      have h₁ := rewardRamp_le_one c (N-1) t
      nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hfactor

omit [NeZero R] in
theorem correctorMartingale_jump_four_le (u : Axis→ShiftedEnvironment dfix R→ℝ)
    (a T : ℝ) (S : ℝ≥0) (q : ShiftedWalkSpace dfix R) (hgood : GoodGaps q.1.2.1)
    (t : ℝ≥0) (ht₀ : 0<t) (ht : t≤S) :
    ENNReal.ofReal ((∑ i : Axis,(correctorMartingale u a T (q.1.1,q.2) i t q.1.2-
      (fun v=>correctorMartingale u a T (q.1.1,q.2) i v q.1.2).leftLim t)^2)^2)≤
      correctorVectorJumpFourth u a T S q := by
  let c := realizedJumpClock q.1.2.1
  by_cases hj : ∃ n : ℕ,(t:ℝ)=c.jumpTime n
  · obtain ⟨n,hn⟩ := hj
    have hte : t=(c.jumpTime n).toNNReal := by apply NNReal.eq; rw [hn,Real.coe_toNNReal _ (by rw [←hn]; positivity)]
    have he (i : Axis) : correctorMartingale u a T (q.1.1,q.2) i t q.1.2-
        (fun v=>correctorMartingale u a T (q.1.1,q.2) i v q.1.2).leftLim t =
        correctorNormalizedReward u a T (shiftedEnvAtJump n q) (q.1.2.2 n) i := by
      rw [hte]
      exact compensatedReward_sub_leftLim_at_jump _ _ _ _
    simp_rw [he]
    have hjump : jumpDuring 0 S n q.1.2.1=1 := by
      have he' : c.jumpTime n=arrivalTime q.1.2.1 n := by
        dsimp [c];rw [realizedJumpClock_of_good _ hgood,goodJumpClock_jumpTime]
      rw [jumpDuring,←he',←hn]
      simp [Set.indicator,ht₀,ht]
    have h := ENNReal.le_tsum (f:=fun k=>ENNReal.ofReal ((∑ i : Axis,
      (correctorNormalizedReward u a T (shiftedEnvAtJump k q) (q.1.2.2 k) i)^2)^2)*
      jumpDuring 0 S k q.1.2.1) n
    rw [hjump,mul_one] at h
    exact h
  · have he (i : Axis) : correctorMartingale u a T (q.1.1,q.2) i t q.1.2-
        (fun v=>correctorMartingale u a T (q.1.1,q.2) i v q.1.2).leftLim t=0 := by
      have hc : ContinuousAt (fun v=>correctorMartingale u a T (q.1.1,q.2) i v q.1.2) t :=
        continuousAt_compensatedReward_of_not_jump _ _ _ t ht₀ (fun n hn=>hj ⟨n,hn⟩)
      rw [hc.continuousWithinAt.leftLim_eq,sub_self]
    simp [he]



omit [NeZero R] in
theorem correctorMartingale_eq (u : Axis→ShiftedEnvironment dfix R→ℝ)
    (a T : ℝ) (w : ShiftedEnvironment dfix R) (i : Axis) (t : ℝ≥0) (z : WalkSpace) :
    correctorMartingale u a T w i t z=
      ((continuousPath 0 z t i:ℝ)+u i (shiftedTranslate (continuousPath 0 z t) w)-u i w-
        walkOccupation (fun x=>(drift (shiftedTranslate x w).1 0 i:ℝ)+shiftedGenerator (u i) (shiftedTranslate x w)) t z)/
        (if i.val<dfix then a else Real.sqrt T) := by
  unfold correctorMartingale
  simp_rw [correctorNormalizedReward,div_eq_inv_mul,compensatedReward_const_mul,
    compensatedReward_shiftedProjectedCorrected]
  have hsum (f : Axis→ℝ) : (∑ j, (Pi.single i 1 : Axis→ℝ) j*f j)=f i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  simp only [projectedDisplacement,hsum]

omit [NeZero R] in
theorem correctorCovariation_finiteVariation (u : Axis→ShiftedEnvironment dfix R→ℝ)
    (a T : ℝ) (w : ShiftedEnvironment dfix R) (i j : Axis) (z : WalkSpace) :
    correctorCovariation u a T w i j 0 z=0 ∧
      ∃ f g : ℝ≥0→ℝ,Monotone f ∧ Monotone g ∧
        ∀ t,correctorCovariation u a T w i j t z=f t-g t := by
  let h := rewardRate w.1 (fun x c=>correctorNormalizedReward u a T (shiftedTranslate x w) c i*
    correctorNormalizedReward u a T (shiftedTranslate x w) c j)
  let f := fun x=>max (h x) 0
  let g := fun x=>max (-h x) 0
  refine ⟨walkOccupation_zero _ _,fun t=>walkOccupation f t z,fun t=>walkOccupation g t z,
    fun _ _ hst=>walkOccupation_mono f (fun _=>le_max_right _ _) hst z,
    fun _ _ hst=>walkOccupation_mono g (fun _=>le_max_right _ _) hst z,?_⟩
  intro t
  change walkOccupation h t z=_
  have he : h=fun x=>f x+(-1)*g x := by
    funext x
    dsimp [f,g]
    by_cases hx : 0≤h x
    · rw [max_eq_left hx,max_eq_right (by linarith)];ring
    · rw [max_eq_right (le_of_not_ge hx),max_eq_left (by linarith)];ring
  rw [he,walkOccupation_add_fun,walkOccupation_const_mul_fun]
  ring


/-- The annealed martingale isometry for a pair of arbitrary marked rewards,
with the actual predictable covariation. -/
theorem integral_shifted_compensatedReward_cross_eq
    (r s : ShiftedEnvironment dfix R→Choice→ℝ)
    (hr : ∀ c,Measurable (fun w=>r w c)) (hs : ∀ c,Measurable (fun w=>s w c))
    (hrI : ∀ c,MemLp (fun w=>r w c) 2 (shiftedEnvironmentLaw R dfix))
    (hsI : ∀ c,MemLp (fun w=>s w c) 2 (shiftedEnvironmentLaw R dfix)) (T : ℝ≥0) :
    let M (v : ShiftedEnvironment dfix R→Choice→ℝ) (q : ShiftedWalkSpace dfix R) :=
      compensatedReward q.1.1 (fun x c=>v (shiftedTranslate x (q.1.1,q.2)) c) T q.1.2
    let Q (q : ShiftedWalkSpace dfix R) := walkOccupation (rewardRate q.1.1 (fun x c=>
      r (shiftedTranslate x (q.1.1,q.2)) c*s (shiftedTranslate x (q.1.1,q.2)) c)) T q.1.2
    (∫ q,M r q*M s q ∂shiftedAnnealedLaw dfix R)=(∫ q,Q q ∂shiftedAnnealedLaw dfix R) := by
  dsimp only
  let μ := shiftedAnnealedLaw dfix R
  let ν := shiftedEnvironmentLaw R dfix
  let M (v : ShiftedEnvironment dfix R→Choice→ℝ) (q : ShiftedWalkSpace dfix R) :=
    compensatedReward q.1.1 (fun x c=>v (shiftedTranslate x (q.1.1,q.2)) c) T q.1.2
  let Q (v w : ShiftedEnvironment dfix R→Choice→ℝ) (q : ShiftedWalkSpace dfix R) :=
    walkOccupation (rewardRate q.1.1 (fun x c=>v (shiftedTranslate x (q.1.1,q.2)) c*
      w (shiftedTranslate x (q.1.1,q.2)) c)) T q.1.2
  have hQ (v w : ShiftedEnvironment dfix R→Choice→ℝ)
      (hv : ∀ c,Measurable (fun q=>v q c)) (hw : ∀ c,Measurable (fun q=>w q c))
      (hvI : ∀ c,MemLp (fun q=>v q c) 2 ν) (hwI : ∀ c,MemLp (fun q=>w q c) 2 ν) :
      Integrable (Q v w) μ ∧
        (∫ q,Q v w q ∂μ)=(T:ℝ)*∫ q,shiftedRewardRate (fun η c=>v η c*w η c) q ∂ν := by
    let f := shiftedRewardRate (fun η c=>v η c*w η c)
    have hf := measurable_shiftedRewardRate _ (fun c=>(hv c).mul (hw c))
    have hfI : Integrable f ν := by
      unfold f shiftedRewardRate
      apply integrable_finsetSum
      intro c hc
      apply ((hvI c).integrable_mul (hwI c)).mono
      · exact (((measurable_jumpRate 0 c).comp measurable_fst).mul ((hv c).mul (hw c))).aestronglyMeasurable
      · filter_upwards with q
        change |jumpRate q.1 0 c * (v q c*w q c)|≤|v q c*w q c|
        rw [abs_mul,abs_of_nonneg (jumpRate_nonneg _ _ _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (jumpRate_le_one _ _ _)
    have h := integral_shifted_stationaryOccupation f hf hfI T
    simp only [Q,show ∀ q : ShiftedWalkSpace dfix R, rewardRate q.1.1
      (fun x c=>v (shiftedTranslate x (q.1.1,q.2)) c*w (shiftedTranslate x (q.1.1,q.2)) c)=
      (fun x=>f (shiftedTranslate x (q.1.1,q.2))) from
      fun q=>funext fun x=>shiftedRewardRate_translate (fun η c=>v η c*w η c) (q.1.1,q.2) x]
    exact h
  have hdiag (v : ShiftedEnvironment dfix R→Choice→ℝ)
      (hv : ∀ c,Measurable (fun q=>v q c)) (hvI : ∀ c,MemLp (fun q=>v q c) 2 ν) :
      MemLp (M v) 2 μ ∧ (∫ q,M v q^2 ∂μ)=(∫ q,Q v v q ∂μ) := by
    obtain ⟨hm,he⟩ := integral_shifted_compensatedReward_sq_eq v hv hvI T
    refine ⟨hm,?_⟩
    exact he.trans (by simpa only [pow_two] using (hQ v v hv hv hvI hvI).2.symm)
  obtain ⟨hmr,hr'⟩ := hdiag r hr hrI
  obtain ⟨hms,hs'⟩ := hdiag s hs hsI
  let v := fun q c=>r q c-s q c
  obtain ⟨hmv,hv'⟩ := hdiag v (fun c=>(hr c).sub (hs c)) (fun c=>(hrI c).sub (hsI c))
  have hm (q : ShiftedWalkSpace dfix R) : M v q=M r q-M s q := by
    unfold M v
    rw [compensatedReward_sub]
    rfl
  have hq (q : ShiftedWalkSpace dfix R) : Q v v q=Q r r q+Q s s q-2*Q r s q := by
    simp only [Q,v,←pow_two]
    exact walkOccupation_rewardRate_polarization q.1.1 _ _ T q.1.2
  have hm' : (∫ q,M v q^2 ∂μ)=(∫ q,M r q^2 ∂μ)+(∫ q,M s q^2 ∂μ)-2*(∫ q,M r q*M s q ∂μ) := by
    simp_rw [hm,show ∀ a b : ℝ,(a-b)^2=a^2+b^2-2*(a*b) from fun a b=>by ring]
    rw [integral_sub (f:=fun q=>M r q^2+M s q^2) (g:=fun q=>2*(M r q*M s q))
      (hmr.integrable_sq.add hms.integrable_sq) ((hmr.integrable_mul hms).const_mul 2),
      integral_add (f:=fun q=>M r q^2) (g:=fun q=>M s q^2) hmr.integrable_sq hms.integrable_sq,integral_const_mul]
  have hq' : (∫ q,Q v v q ∂μ)=(∫ q,Q r r q ∂μ)+(∫ q,Q s s q ∂μ)-2*(∫ q,Q r s q ∂μ) := by
    simp_rw [hq]
    rw [integral_sub (f:=fun q=>Q r r q+Q s s q) (g:=fun q=>2*Q r s q)
      ((hQ r r hr hr hrI hrI).1.add (hQ s s hs hs hsI hsI).1)
      ((hQ r s hr hs hrI hsI).1.const_mul 2),integral_add (f:=Q r r) (g:=Q s s) (hQ r r hr hr hrI hrI).1 (hQ s s hs hs hsI hsI).1,
      integral_const_mul]
  change (∫ q,M r q*M s q ∂μ)=(∫ q,Q r s q ∂μ)
  linarith only [hr',hs',hv',hm',hq']

/-- The corrector at each dyadic time, and its independent initial shift. -/
structure DyadicCorrectorFamily (dfix : ℕ) where
  levels : ℕ→ℕ
  potential : (n : ℕ)→Axis→ShiftedEnvironment dfix (2^levels n)→ℝ

namespace DyadicCorrectorFamily
variable (D : DyadicCorrectorFamily dfix) (γ : ℝ)
local instance (k : ℕ) : NeZero (2^k) := ⟨by positivity⟩

noncomputable def a (n : ℕ) : ℝ := Real.sqrt ((2:ℝ)^n*(Real.log ((2:ℝ)^n))^γ)
noncomputable def time (n : ℕ) : ℝ≥0 := ((2:ℝ)^n).toNNReal

noncomputable def driftEvent (n : ℕ) (i : Axis) (m : ℝ≥0) (ε : ℝ) :
    Set (ShiftedWalkSpace dfix (2^D.levels n)) :=
  {q | ∃ t≤time n*m, ε*a γ n < |walkOccupation
    (fun x=>(drift (shiftedTranslate x (q.1.1,q.2)).1 0 i:ℝ)+
      shiftedGenerator (D.potential n i) (shiftedTranslate x (q.1.1,q.2))) t q.1.2|}

noncomputable def spatialEvent (n : ℕ) (i : Axis) (L ε : ℝ) :
    Set (ShiftedEnvironment dfix (2^D.levels n)) :=
  {w | ∃ x : Lattice,(∀ j : Axis, |(x j:ℝ)|≤L*a γ n+1) ∧
    ε*a γ n< |D.potential n i (shiftedTranslate x w)|}

noncomputable def M (n : ℕ) (ω : Environment dfix) (θ : DyadicShiftFamily) :=
  correctorMartingale (D.potential n) (a γ n) ((2:ℝ)^n) (ω,θ (D.levels n))

noncomputable def Q (n : ℕ) (ω : Environment dfix) (θ : DyadicShiftFamily) :=
  correctorCovariation (D.potential n) (a γ n) ((2:ℝ)^n) (ω,θ (D.levels n))

noncomputable def bracketEvent (σ : Axis→ℝ) (n : ℕ) (i j : Axis) (m : ℝ≥0) (ε : ℝ) :
    Set (ShiftedWalkSpace dfix (2^D.levels n)) :=
  {q | ∃ t≤time n*m,ε< |correctorCovariation (D.potential n) (a γ n) ((2:ℝ)^n)
    (q.1.1,q.2) i j t q.1.2-(t:ℝ)/(2:ℝ)^n*(if i=j then (σ i)^2 else 0)|}

noncomputable def jumps (n : ℕ) (m : ℝ≥0) :=
  correctorVectorJumpFourth (D.potential n) (a γ n) ((2:ℝ)^n) (time n*m)

noncomputable def J (n : ℕ) (m : ℝ≥0) (ω : Environment dfix) (θ : DyadicShiftFamily)
    (z : WalkSpace) : ℝ≥0∞ := D.jumps γ n m ((ω,z),θ (D.levels n))

noncomputable def Y (n : ℕ) (ω : Environment dfix) (θ : DyadicShiftFamily) (z : WalkSpace) :
    C(ℝ≥0,EuclideanSpace ℝ Axis) :=
  ⟨fun t=>toLp 2 (fun i=>smoothCorrectorMartingale (D.potential n) (a γ n) ((2:ℝ)^n)
    (ω,θ (D.levels n)) i (time n*t) z),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i=>
      (continuous_smoothCorrectorMartingale _ _ _ _ _ z).comp (continuous_const.mul continuous_id))⟩

theorem measurable_Y (n : ℕ) (ω : Environment dfix) (θ : DyadicShiftFamily) :
    Measurable (D.Y γ n ω θ) := by
  apply measurable_halfLine_of_eval
  intro t
  unfold Y
  dsimp only [ContinuousMap.coe_mk]
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ fun i=>measurable_smoothCorrectorMartingale _ _ _ _ _ _)

theorem measurableSet_driftEvent (hu : ∀ n i,Measurable (D.potential n i))
    (n : ℕ) (i : Axis) (m : ℝ≥0) (ε : ℝ) (he : 0≤ε) :
    MeasurableSet (D.driftEvent γ n i m ε) := by
  let f := fun w : ShiftedEnvironment dfix (2^D.levels n)=>(drift w.1 0 i:ℝ)+shiftedGenerator (D.potential n i) w
  exact measurableSet_shifted_occupation_tail f
    (((Int.cast_continuous.measurable.comp (measurable_drift 0 i)).comp measurable_fst).add
      (measurable_shiftedGenerator _ (hu n i))) _ (mul_nonneg he (Real.sqrt_nonneg _))

theorem measurableSet_spatialEvent (hu : ∀ n i,Measurable (D.potential n i))
    (n : ℕ) (i : Axis) (L ε : ℝ) : MeasurableSet (D.spatialEvent γ n i L ε) :=
  measurableSet_shifted_spatial_tail _ (hu n i) _ _

theorem measurableSet_bracketEvent (hu : ∀ n i,Measurable (D.potential n i))
    (σ : Axis→ℝ) (n : ℕ) (i j : Axis) (m : ℝ≥0) (ε : ℝ) (he : 0≤ε) :
    MeasurableSet (D.bracketEvent γ σ n i j m ε) := by
  let r := fun w c=>correctorNormalizedReward (D.potential n) (a γ n) ((2:ℝ)^n) w c i*
    correctorNormalizedReward (D.potential n) (a γ n) ((2:ℝ)^n) w c j
  let f := shiftedRewardRate r
  have hf : Measurable f := measurable_shiftedRewardRate _ (fun c=>
    (measurable_correctorNormalizedReward _ (hu n) _ _ c i).mul
      (measurable_correctorNormalizedReward _ (hu n) _ _ c j))
  have hh := measurableSet_shifted_normalizedOccupation_tail f hf (time n*m) 1
    ((if i=j then (σ i)^2 else 0)/(2:ℝ)^n) he
  convert hh using 1
  ext q
  have heq (t : ℝ≥0) : correctorCovariation (D.potential n) (a γ n) ((2:ℝ)^n)
      (q.1.1,q.2) i j t q.1.2 =
      walkOccupation (fun x=>f (shiftedTranslate x (q.1.1,q.2))) t q.1.2 := by
    unfold correctorCovariation
    congr 1
    funext x
    exact shiftedRewardRate_translate r (q.1.1,q.2) x
  simp only [bracketEvent,Set.mem_ofPred_eq,heq,div_one]
  simp_rw [show ∀ t : ℝ≥0,(t:ℝ)/(2:ℝ)^n*(if i=j then (σ i)^2 else 0)=
    (t:ℝ)*((if i=j then (σ i)^2 else 0)/(2:ℝ)^n) from fun t=>by ring]

theorem measurable_jumps (hu : ∀ n i,Measurable (D.potential n i)) (n : ℕ) (m : ℝ≥0) :
    Measurable (D.jumps γ n m) :=
  measurable_correctorVectorJumpFourth _ (hu n) _ _ _

theorem measurable_J (hu : ∀ n i,Measurable (D.potential n i)) (n : ℕ) (m : ℝ≥0)
    (ω : Environment dfix) (θ : DyadicShiftFamily) : Measurable (D.J γ n m ω θ) :=
  (D.measurable_jumps γ hu n m).comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)


theorem eventually_scale_bounds (hγ : 0≤γ) :
    ∀ᶠ n : ℕ in atTop,0<a γ n ∧ Real.sqrt ((2:ℝ)^n)≤a γ n := by
  have ht := (Real.tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))).eventually_ge_atTop 1
  filter_upwards [ht] with n hn
  have h : 1≤(Real.log ((2:ℝ)^n))^γ := Real.one_le_rpow hn hγ
  exact ⟨Real.sqrt_pos.2 (mul_pos (by positivity) (zero_lt_one.trans_le h)),
    Real.sqrt_le_sqrt (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h (show 0≤(2:ℝ)^n by positivity))⟩

theorem error_le (n : ℕ) (ω : Environment dfix) (θ : DyadicShiftFamily) (z : WalkSpace)
    (m : ℝ≥0) (L ε : ℝ) (hL : 0≤L) (he : 0≤ε)
    (ha : 0<a γ n) (has : Real.sqrt ((2:ℝ)^n)≤a γ n)
    (hfree : ∀ i : Axis,¬i.val<dfix→D.potential n i=0)
    (hsp : ∀ i,(ω,θ (D.levels n))∉D.spatialEvent γ n i L ε)
    (hdr : ∀ i,((ω,z),θ (D.levels n))∉D.driftEvent γ n i m ε)
    (hm : ∀ i t,t≤m→ |D.M γ n ω θ i (time n*t) z|≤L-3*ε)
    (hLe : 0≤L-3*ε) :
    ∀ i t,t≤m→ |dyadicScaledWalk dfix γ n z t i-D.M γ n ω θ i (time n*t) z|≤3*ε := by
  let T := (2:ℝ)^n
  let b := fun i : Axis=>if i.val<dfix then a γ n else Real.sqrt T
  have hb (i : Axis) : 0<b i := by unfold b; split_ifs; exact ha; positivity
  have hba (i : Axis) : b i≤a γ n := by unfold b; split_ifs; exact le_rfl; exact has
  let u := fun i x=>D.potential n i (shiftedTranslate x (ω,θ (D.levels n)))
  let F := fun i t=>walkOccupation (fun x=>(drift (shiftedTranslate x (ω,θ (D.levels n))).1 0 i:ℝ)+
    shiftedGenerator (D.potential n i) (shiftedTranslate x (ω,θ (D.levels n)))) t z
  let M' := fun i t=>b i*D.M γ n ω θ i t z
  have hM (i : Axis) (t : ℝ≥0) : M' i t=(continuousPath 0 z t i:ℝ)+u i (continuousPath 0 z t)-u i 0-F i t := by
    dsimp only [M',M]
    rw [correctorMartingale_eq]
    simp only [u,F,shiftedTranslate_zero]
    change b i*(_/b i)=_
    field_simp [(hb i).ne']
  have hu (i : Axis) (x : Lattice) (hx : ∀ j : Axis, |(x j:ℝ)|≤L*a γ n+1) : |u i x|≤ε*a γ n :=
    le_of_not_gt fun h=>hsp i ⟨x,hx,h⟩
  have hD (i : Axis) (t : ℝ≥0) (ht : t≤time n*m) : |F i t|≤ε*a γ n :=
    le_of_not_gt fun h=>hdr i ⟨t,ht,h⟩
  have hsmall (i : Axis) (t : ℝ≥0) (ht : t≤time n*m) : |M' i t|≤(L-3*ε)*a γ n := by
    have hT : 0<time n := Real.toNNReal_pos.2 (by positivity)
    have ht' : t/time n≤m := (div_le_iff₀ hT).2 (by simpa [mul_comm] using ht)
    have h := hm i (t/time n) ht'
    have heq : time n*(t/time n)=t := by field_simp
    rw [heq] at h
    dsimp only [M']
    rw [abs_mul,abs_of_pos (hb i)]
    exact (mul_le_mul_of_nonneg_left h (hb i).le).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hba i) hLe)
  have hstop := correctedPath_uniform_error_of_cube z _ (a γ n) ha L ε hL he M' u F hM hu hD hsmall
  intro i t ht
  let v := time n*t
  have hwalk : dyadicScaledWalk dfix γ n z t i=(continuousPath 0 z v i:ℝ)/b i := by
    rw [dyadicScaledWalk,scaledPath_apply]
    change (b i)⁻¹*(continuousPath 0 z ((time n:ℝ)*(t:ℝ)) i:ℝ)=_
    rw [show ((v:ℝ))=(time n:ℝ)*(t:ℝ) by rfl]
    ring
  rw [hwalk]
  by_cases hi : i.val<dfix
  · have hh := hstop i v (mul_le_mul_of_nonneg_left ht (by positivity))
    have hb' : b i=a γ n := if_pos hi
    change |(continuousPath 0 z v i:ℝ)/b i-D.M γ n ω θ i v z|≤_
    have heq : (continuousPath 0 z v i:ℝ)/b i-D.M γ n ω θ i v z =
        ((continuousPath 0 z v i:ℝ)-M' i v)/b i := by
      dsimp only [M'];field_simp [(hb i).ne']
    rw [heq,abs_div,abs_of_pos (hb i),div_le_iff₀ (hb i),hb']
    exact hh
  · have hz : (continuousPath 0 z v i:ℝ)=M' i v := by
      rw [hM]
      have hu0 (x : Lattice) : u i x=0 := by simp [u,hfree i hi]
      have hD0 : F i v=0 := by simp [F,hfree i hi,hi,drift,shiftedGenerator,walkOccupation]
      rw [hu0,hu0,hD0]
      ring
    change |(continuousPath 0 z v i:ℝ)/b i-D.M γ n ω θ i v z|≤_
    rw [hz]
    dsimp only [M']
    rw [mul_div_cancel_left₀ _ (hb i).ne',sub_self,abs_zero]
    positivity

theorem smooth_error_four_le (n : ℕ) (ω : Environment dfix) (θ : DyadicShiftFamily) (z : WalkSpace)
    (m : ℝ≥0) (hg : GoodGaps z.1) (t : ℝ≥0) (ht : t≤m) :
    ENNReal.ofReal ((∑ i : Axis,(D.M γ n ω θ i (time n*t) z-D.Y γ n ω θ z t i)^2)^2)≤
      D.J γ n m ω θ z :=
  correctorMartingale_smooth_error_four_le _ _ _ _ ((ω,z),_) hg _ (mul_le_mul_of_nonneg_left ht (by positivity))

theorem smooth_coordinate_error (n : ℕ) (ω : Environment dfix) (θ : DyadicShiftFamily)
    (m : ℝ≥0) (z : WalkSpace) (hg : GoodGaps z.1) {ε : ℝ} (he : 0<ε)
    (hj : D.J γ n m ω θ z<ENNReal.ofReal (ε^4)) (t : ℝ≥0) (ht : t≤m) (i : Axis) :
    |D.M γ n ω θ i (time n*t) z-D.Y γ n ω θ z t i|≤ε := by
  let f := fun i=>D.M γ n ω θ i (time n*t) z-D.Y γ n ω θ z t i
  have h := (D.smooth_error_four_le γ n ω θ z m hg t ht).trans_lt hj
  have h' : (∑ i : Axis,(f i)^2)^2<ε^4 :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 h
  have hs : f i^2≤∑ j : Axis,f j^2 := Finset.single_le_sum (fun _ _=>sq_nonneg _) (mem_univ i)
  have hs' := pow_le_pow_left₀ (sq_nonneg (f i)) hs 2
  change |f i|≤ε
  by_contra! hbad
  have hh := pow_lt_pow_left₀ hbad he.le (by decide : (4:ℕ)≠0)
  rw [←sq_abs (f i)] at hs'
  have heq : (|f i|^2)^2=|f i|^4 := by ring
  rw [heq] at hs'
  exact (not_lt_of_ge (hs'.trans h'.le)) hh

theorem tendsto_quenched_approximation (hγ : 0≤γ)
    (hu : ∀ n i,Measurable (D.potential n i))
    (hfree : ∀ n (i : Axis),¬i.val<dfix→D.potential n i=0)
    (ω : Environment dfix) (θ : DyadicShiftFamily)
    (hDr : ∀ (H : ℕ) (ε : ℚ), 0<ε → ∀ i,
      Tendsto (fun n=>(quenchedLaw ω 0) ({z | ((ω,z),θ (D.levels n))∈D.driftEvent γ n i (H+1:ℕ) ε})) atTop (𝓝 0))
    (hSp : ∀ (L : ℕ) (ε : ℚ), 0<ε → ∀ i,
      ∀ᶠ n in atTop,(ω,θ (D.levels n))∉D.spatialEvent γ n i (L+1:ℕ) ε)
    (hJ : ∀ H : ℕ,Tendsto (fun n=>∫⁻ z,D.J γ n (H+1:ℕ) ω θ z ∂quenchedLaw ω 0) atTop (𝓝 0))
    (hT : IsTightMeasureSet (Set.range fun n=>(quenchedLaw ω 0).map (D.Y γ n ω θ))) :
    ∀ H : ℕ,∀ δ>0,Tendsto (fun n=>(quenchedLaw ω 0)
      {z | ∃ t≤(H:ℝ≥0),δ<dist (dyadicScaledWalk dfix γ n z t) (D.Y γ n ω θ z t)}) atTop (𝓝 0) := by
  intro H δ hδ
  obtain ⟨ε,he₀,he₁⟩ := exists_rat_btwn (show (0:ℝ)<δ/12 by positivity)
  have he : 0<ε := by exact_mod_cast he₀
  let P := quenchedLaw ω 0
  let Y := fun n=>D.Y γ n ω θ
  let J := fun n=>D.J γ n (H+1:ℕ) ω θ
  let E n := ⋃ i : Axis,{z | ((ω,z),θ (D.levels n))∈D.driftEvent γ n i (H+1:ℕ) ε}
  let F n := {z | ENNReal.ofReal ((ε:ℝ)^4)≤J n z}
  have hE : Tendsto (fun n=>P (E n)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun i _=>hDr H ε he i
    simp only [Finset.sum_const_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _=>zero_le) (fun n=>measure_iUnion_fintype_le P _)
  have hF : Tendsto (fun n=>P (F n)) atTop (𝓝 0) := by
    have hp : ENNReal.ofReal ((ε:ℝ)^4)≠0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have h := ENNReal.Tendsto.div_const (hJ H) (Or.inr hp)
    simp only [ENNReal.zero_div] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _=>zero_le) (fun n=>meas_ge_le_lintegral_div
      (D.measurable_J γ hu n (H+1:ℕ) ω θ).aemeasurable hp ENNReal.ofReal_ne_top)
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun n=>hb.trans_le zero_le
  · intro b hb
    by_cases htop : b=∞
    · subst b
      exact Eventually.of_forall fun n=>measure_lt_top _ _
    let η := ENNReal.ofReal (b.toReal/4)
    have hbR := ENNReal.toReal_pos hb.ne' htop
    have hη : 0<η := ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨K,hK,hKprob⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hT η hη
    obtain ⟨B,hB⟩ := compact_halfLine_bound K hK (H+1)
    obtain ⟨L,hL⟩ := exists_nat_gt (max 0 B + 4*(ε:ℝ))
    have hL' : 0≤(L+1:ℕ) - 3*(ε:ℝ) := by
      push_cast
      linarith [le_max_left (0:ℝ) B]
    have hSp' : ∀ᶠ n in atTop,∀ i,(ω,θ (D.levels n))∉D.spatialEvent γ n i (L+1:ℕ) ε :=
      eventually_all.2 fun i=>hSp L ε he i
    filter_upwards [hE.eventually_lt_const hη,hF.eventually_lt_const hη,hSp',eventually_scale_bounds γ hγ] with n hnE hnF hnSp hnScale
    let G := (Y n) ⁻¹' Kᶜ
    have hG : P G≤η := by
      rw [←Measure.map_apply (D.measurable_Y γ n ω θ) hK.isClosed.measurableSet.compl]
      exact hKprob _ ⟨n,rfl⟩
    have hsub : P {z | ∃ t≤(H:ℝ≥0),δ<dist (dyadicScaledWalk dfix γ n z t) (Y n z t)}≤P ((E n∪F n)∪G) := by
      apply measure_mono_ae
      filter_upwards [ae_goodGaps_quenchedLaw ω 0] with z hg
      intro hz
      by_contra! hbad
      have hnotE : z∉E n := fun h=>hbad (Or.inl (Or.inl h))
      have hnotF : z∉F n := fun h=>hbad (Or.inl (Or.inr h))
      have hnotG : z∉G := fun h=>hbad (Or.inr h)
      have hk : Y n z∈K := by simpa [G] using hnotG
      have hj : J n z<ENNReal.ofReal ((ε:ℝ)^4) := lt_of_not_ge hnotF
      have hnear (i : Axis) (t : ℝ≥0) (ht : t≤(H+1:ℕ)) :=
        D.smooth_coordinate_error γ n ω θ _ z hg he₀ hj t ht i
      have hm (i : Axis) (t : ℝ≥0) (ht : t≤(H+1:ℕ)) : |D.M γ n ω θ i (time n*t) z|≤(L+1:ℕ)-3*(ε:ℝ) := by
        have hh := hnear i t ht
        have hy := hB (Y n z) hk t ht i
        have h := abs_add_le (D.M γ n ω θ i (time n*t) z-Y n z t i) (Y n z t i)
        rw [sub_add_cancel] at h
        push_cast
        linarith only [h,hh,hy,hL,le_max_right (0:ℝ) B]
      obtain ⟨t,ht,hdist⟩ := hz
      have ht' : t≤(H+1:ℕ) := ht.trans (by exact_mod_cast Nat.le_succ H)
      have herr := D.error_le γ n ω θ z (H+1:ℕ) (L+1:ℕ) ε
        (by positivity) he₀.le hnScale.1 hnScale.2 (hfree n) hnSp
        (fun i hi=>hnotE (mem_iUnion.2 ⟨i,hi⟩)) hm hL' 
      have hc (i : Axis) : |dyadicScaledWalk dfix γ n z t i-Y n z t i|≤4*(ε:ℝ) := by
        have h := abs_add_le (dyadicScaledWalk dfix γ n z t i-D.M γ n ω θ i (time n*t) z)
          (D.M γ n ω θ i (time n*t) z-Y n z t i)
        rw [sub_add_sub_cancel] at h
        linarith only [h,herr i t ht',hnear i t ht']
      have h := euclidean_dist_le_three (by positivity : 0≤4*(ε:ℝ)) hc
      linarith
    refine (hsub.trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))).trans_lt ?_
    have hsum : η+η+η<b := by
      dsimp [η]
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
      calc
        _ < ENNReal.ofReal b.toReal := (ENNReal.ofReal_lt_ofReal_iff hbR).2 (by linarith)
        _ = b := ENNReal.ofReal_toReal htop
    exact (add_le_add (add_le_add hnE.le hnF.le) hG).trans_lt hsum



/-- Disintegration of a summable sequence of events; finitely many initial
dyadic times are immaterial. -/
theorem ae_shiftFamily_quenchedEvent_zero_of_tail
    (l : ℕ→ℕ) (E : ∀ n,Set (ShiftedWalkSpace dfix (2^l n)))
    (hE : ∀ n,MeasurableSet (E n))
    (hS : ∃ N : ℕ,(∑' n,shiftedAnnealedLaw dfix (2^l (n+N)) (E (n+N)))<∞) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,
      Tendsto (fun n=>(quenchedLaw ω 0) {z | ((ω,z),θ (l n))∈E n}) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := hS
  have h := ae_shiftFamily_quenchedEvent_zero (fun n=>l (n+N)) (fun n=>E (n+N)) (fun n=>hE (n+N)) hN
  filter_upwards [h] with ω hω
  filter_upwards [hω] with θ hθ
  rw [←tendsto_add_atTop_iff_nat N]
  exact hθ

theorem ae_shiftFamily_quenchedExpectation_zero_of_tail
    (l : ℕ→ℕ) (F : ∀ n,ShiftedWalkSpace dfix (2^l n)→ℝ≥0∞)
    (hF : ∀ n,Measurable (F n))
    (hS : ∃ N : ℕ,(∑' n,∫⁻ q,F (n+N) q ∂shiftedAnnealedLaw dfix (2^l (n+N)))<∞) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,
      Tendsto (fun n=>∫⁻ z,F n ((ω,z),θ (l n)) ∂quenchedLaw ω 0) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := hS
  have h := ae_shiftFamily_quenchedExpectation_tsum_lt_top (fun n=>l (n+N)) (fun n=>F (n+N))
    (fun n=>hF (n+N)) hN
  filter_upwards [h] with ω hω
  filter_upwards [hω] with θ hθ
  rw [←tendsto_add_atTop_iff_nat N]
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hθ.ne

theorem ae_driftEvent_zero (hu : ∀ n i,Measurable (D.potential n i))
    (H : ℕ) (ε : ℚ) (he : 0<ε) (i : Axis)
    (hS : ∃ N : ℕ,(∑' n,shiftedAnnealedLaw dfix (2^D.levels (n+N))
      (D.driftEvent γ (n+N) i (H+1:ℕ) ε))<∞) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,
      Tendsto (fun n=>(quenchedLaw ω 0) {z | ((ω,z),θ (D.levels n))∈D.driftEvent γ n i (H+1:ℕ) ε})
        atTop (𝓝 0) :=
  ae_shiftFamily_quenchedEvent_zero_of_tail D.levels (fun n=>D.driftEvent γ n i (H+1:ℕ) ε)
    (fun n=>D.measurableSet_driftEvent γ hu n i _ _ (by exact_mod_cast he.le)) hS

theorem ae_spatialEvent_eventually_not (hu : ∀ n i,Measurable (D.potential n i))
    (L : ℕ) (ε : ℚ) (i : Axis)
    (hS : ∃ N : ℕ,(∑' n,shiftedEnvironmentLaw (2^D.levels (n+N)) dfix
      (D.spatialEvent γ (n+N) i (L+1:ℕ) ε))<∞) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,
      ∀ᶠ n in atTop,(ω,θ (D.levels n))∉D.spatialEvent γ n i (L+1:ℕ) ε := by
  let E (n : ℕ) : Set (ShiftedWalkSpace dfix (2^D.levels n)) :=
    {q | (q.1.1,q.2)∈D.spatialEvent γ n i (L+1:ℕ) ε}
  have hB n := D.measurableSet_spatialEvent γ hu n i (L+1:ℕ) ε
  have hE n : MeasurableSet (E n) := ((measurable_fst.comp measurable_fst).prodMk measurable_snd) (hB n)
  obtain ⟨N,hN⟩ := hS
  have hS' : ∃ N : ℕ,(∑' n,shiftedAnnealedLaw dfix (2^D.levels (n+N)) (E (n+N)))<∞ := by
    refine ⟨N,?_⟩
    simp_rw [show ∀ n, shiftedAnnealedLaw dfix (2^D.levels n) (E n)=
      shiftedEnvironmentLaw (2^D.levels n) dfix (D.spatialEvent γ n i (L+1:ℕ) ε) from
      fun n=>shiftedAnnealedLaw_initial_preimage _ (hB n)]
    exact hN
  filter_upwards [ae_shiftFamily_quenchedEvent_zero_of_tail D.levels E hE hS'] with ω hω
  filter_upwards [hω] with θ hθ
  filter_upwards [hθ.eventually (gt_mem_nhds (by norm_num : (0:ℝ≥0∞)<1))] with n hn
  intro h
  have huniv : {z : WalkSpace | ((ω,z),θ (D.levels n))∈E n}=Set.univ := by
    ext z
    change ((ω,θ (D.levels n))∈D.spatialEvent γ n i (L+1:ℕ) ε) ↔ True
    exact iff_true_intro h
  rw [huniv,measure_univ] at hn
  exact lt_irrefl _ hn

theorem ae_bracketEvent_zero (hu : ∀ n i,Measurable (D.potential n i))
    (σ : Axis→ℝ) (H : ℕ) (ε : ℚ) (he : 0<ε) (i j : Axis)
    (hS : ∃ N : ℕ,(∑' n,shiftedAnnealedLaw dfix (2^D.levels (n+N))
      (D.bracketEvent γ σ (n+N) i j (H+1:ℕ) ε))<∞) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,
      Tendsto (fun n=>(quenchedLaw ω 0) {z | ((ω,z),θ (D.levels n))∈D.bracketEvent γ σ n i j (H+1:ℕ) ε})
        atTop (𝓝 0) :=
  ae_shiftFamily_quenchedEvent_zero_of_tail D.levels (fun n=>D.bracketEvent γ σ n i j (H+1:ℕ) ε)
    (fun n=>D.measurableSet_bracketEvent γ hu σ n i j _ _ (by exact_mod_cast he.le)) hS

theorem ae_jumps_zero (hu : ∀ n i,Measurable (D.potential n i)) (H : ℕ)
    (hS : ∃ N : ℕ,(∑' n,∫⁻ q,D.jumps γ (n+N) (H+1:ℕ) q
      ∂shiftedAnnealedLaw dfix (2^D.levels (n+N)))<∞) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,
      Tendsto (fun n=>∫⁻ z,D.J γ n (H+1:ℕ) ω θ z ∂quenchedLaw ω 0) atTop (𝓝 0) :=
  ae_shiftFamily_quenchedExpectation_zero_of_tail D.levels (fun n=>D.jumps γ n (H+1:ℕ))
    (fun n=>D.measurable_jumps γ hu n _) hS


set_option maxHeartbeats 2500000 in
/-- Lemma 6.1, path convergence. The four hypotheses are the drift, spatial
corrector, bracket and fourth-power jump summability estimates. They are
written in scalar components (equivalently, in fixed finite dimension, using
the vector and operator norms). The correctors are arbitrary, vanish in the
free directions, and satisfy the square-integrability needed for (mart) and
(martbr). The only FCLT input is the cited continuous-time Whitt theorem. -/
theorem quenched_annealed_limit_of_summability (W : ContinuousTimeWhitt)
    (B : StandardBrownianModel) (σ : Axis→ℝ) (hγ : 0≤γ)
    (hu : ∀ n i,Measurable (D.potential n i))
    (hL2 : ∃ N : ℕ,∀ n≥N,∀ i,MemLp (D.potential n i) 2 (shiftedEnvironmentLaw (2^D.levels n) dfix))
    (hfree : ∀ n (i : Axis),¬i.val<dfix→D.potential n i=0)
    (hDr : ∀ (H : ℕ) (ε : ℚ),0<ε→∀ i,∃ N : ℕ,
      (∑' n,shiftedAnnealedLaw dfix (2^D.levels (n+N)) (D.driftEvent γ (n+N) i (H+1:ℕ) ε))<∞)
    (hSp : ∀ (L : ℕ) (ε : ℚ),0<ε→∀ i,∃ N : ℕ,
      (∑' n,shiftedEnvironmentLaw (2^D.levels (n+N)) dfix (D.spatialEvent γ (n+N) i (L+1:ℕ) ε))<∞)
    (hBr : ∀ (H : ℕ) (ε : ℚ),0<ε→∀ i j,∃ N : ℕ,
      (∑' n,shiftedAnnealedLaw dfix (2^D.levels (n+N)) (D.bracketEvent γ σ (n+N) i j (H+1:ℕ) ε))<∞)
    (hJump : ∀ H : ℕ,∃ N : ℕ,
      (∑' n,∫⁻ q,D.jumps γ (n+N) (H+1:ℕ) q ∂shiftedAnnealedLaw dfix (2^D.levels (n+N)))<∞) :
    (∀ᵐ ω ∂environmentLaw dfix,TendstoInDistribution
      (fun T : ℝ≥0=>scaledPath (spatialScale dfix γ T) T) atTop
      (B.scaledPath σ) (fun _=>quenchedLaw ω 0) B.P) ∧
    TendstoInDistribution
      (fun T : ℝ≥0=>fun p : Environment dfix×WalkSpace=>scaledPath (spatialScale dfix γ T) T p.2)
      atTop (B.scaledPath σ) (fun _=>annealedLaw dfix 0) B.P := by
  apply quenched_annealed_physical_of_dyadic B σ
  obtain ⟨N,hN⟩ := hL2
  have hM : ∀ᵐ ω ∂environmentLaw dfix,∀ n≥N,∀ θ : DyadicShiftFamily,
      (∀ i,Martingale (D.M γ n ω θ i) walkHistoryFiltration (quenchedLaw ω 0) ∧
        (∀ t,MemLp (D.M γ n ω θ i t) 2 (quenchedLaw ω 0)) ∧
        (∀ z,D.M γ n ω θ i 0 z=0)) ∧
      (∀ i j,IsStronglyPredictable walkHistoryFiltration (D.Q γ n ω θ i j) ∧
        (∀ z,Continuous (fun t=>D.Q γ n ω θ i j t z)) ∧
        Martingale (fun t z=>D.M γ n ω θ i t z*D.M γ n ω θ j t z-D.Q γ n ω θ i j t z)
          walkHistoryFiltration (quenchedLaw ω 0)) := by
    apply ae_all_iff.2
    intro n
    by_cases hn : N≤n
    · filter_upwards [ae_correctorMartingale_covariations (D.potential n) (hu n) (a γ n) ((2:ℝ)^n) (hN n hn)]
        with ω hω
      exact fun _ θ=>hω (θ (D.levels n))
    · filter_upwards with ω
      exact fun h=>False.elim (hn h)
  have hD : ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,∀ (H : ℕ) (ε : ℚ),0<ε→∀ i,
      Tendsto (fun n=>(quenchedLaw ω 0) {z | ((ω,z),θ (D.levels n))∈D.driftEvent γ n i (H+1:ℕ) ε})
        atTop (𝓝 0) := by
    have h (H : ℕ) (ε : ℚ) (i : Axis) : ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,0<ε→
        Tendsto (fun n=>(quenchedLaw ω 0) {z | ((ω,z),θ (D.levels n))∈D.driftEvent γ n i (H+1:ℕ) ε})
          atTop (𝓝 0) := by
      by_cases he : 0<ε
      · filter_upwards [D.ae_driftEvent_zero γ hu H ε he i (hDr H ε he i)] with ω hω
        filter_upwards [hω] with θ hθ; exact fun _=>hθ
      · filter_upwards with ω
        filter_upwards with θ
        exact fun h=>False.elim (he h)
    have hh := ae_all_iff.2 (fun H=>ae_all_iff.2 (fun ε=>ae_all_iff.2 (fun i=>h H ε i)))
    filter_upwards [hh] with ω hω
    have hθ := ae_all_iff.2 (fun H=>ae_all_iff.2 (fun ε=>ae_all_iff.2 (fun i=>hω H ε i)))
    filter_upwards [hθ] with θ hθ
    exact fun H ε he i=>hθ H ε i he
  have hS : ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,∀ (L : ℕ) (ε : ℚ),0<ε→∀ i,
      ∀ᶠ n in atTop,(ω,θ (D.levels n))∉D.spatialEvent γ n i (L+1:ℕ) ε := by
    have h (L : ℕ) (ε : ℚ) (i : Axis) : ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,0<ε→
        ∀ᶠ n in atTop,(ω,θ (D.levels n))∉D.spatialEvent γ n i (L+1:ℕ) ε := by
      by_cases he : 0<ε
      · filter_upwards [D.ae_spatialEvent_eventually_not γ hu L ε i (hSp L ε he i)] with ω hω
        filter_upwards [hω] with θ hθ; exact fun _=>hθ
      · filter_upwards with ω
        filter_upwards with θ
        exact fun h=>False.elim (he h)
    have hh := ae_all_iff.2 (fun L=>ae_all_iff.2 (fun ε=>ae_all_iff.2 (fun i=>h L ε i)))
    filter_upwards [hh] with ω hω
    have hθ := ae_all_iff.2 (fun L=>ae_all_iff.2 (fun ε=>ae_all_iff.2 (fun i=>hω L ε i)))
    filter_upwards [hθ] with θ hθ
    exact fun L ε he i=>hθ L ε i he
  have hJ : ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,∀ H : ℕ,
      Tendsto (fun n=>∫⁻ z,D.J γ n (H+1:ℕ) ω θ z ∂quenchedLaw ω 0) atTop (𝓝 0) := by
    have hh := ae_all_iff.2 (fun H : ℕ=>D.ae_jumps_zero γ hu H (hJump H))
    filter_upwards [hh] with ω hω
    exact ae_all_iff.2 hω
  have hC : ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,∀ (H : ℕ) (ε : ℚ),0<ε→∀ i j,
      Tendsto (fun n=>(quenchedLaw ω 0) {z | ((ω,z),θ (D.levels n))∈D.bracketEvent γ σ n i j (H+1:ℕ) ε})
        atTop (𝓝 0) := by
    have h (H : ℕ) (ε : ℚ) (i j : Axis) : ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,0<ε→
        Tendsto (fun n=>(quenchedLaw ω 0) {z | ((ω,z),θ (D.levels n))∈D.bracketEvent γ σ n i j (H+1:ℕ) ε})
          atTop (𝓝 0) := by
      by_cases he : 0<ε
      · filter_upwards [D.ae_bracketEvent_zero γ hu σ H ε he i j (hBr H ε he i j)] with ω hω
        filter_upwards [hω] with θ hθ; exact fun _=>hθ
      · filter_upwards with ω
        filter_upwards with θ
        exact fun h=>False.elim (he h)
    have hh := ae_all_iff.2 (fun H=>ae_all_iff.2 (fun ε=>ae_all_iff.2 (fun i=>ae_all_iff.2 (fun j=>h H ε i j))))
    filter_upwards [hh] with ω hω
    have hθ := ae_all_iff.2 (fun H=>ae_all_iff.2 (fun ε=>ae_all_iff.2 (fun i=>ae_all_iff.2 (fun j=>hω H ε i j))))
    filter_upwards [hθ] with θ hθ
    exact fun H ε he i j=>hθ H ε i j he
  filter_upwards [hM,hD,hS,hJ,hC] with ω hωM hωD hωS hωJ hωC
  have hθ : ∀ᵐ θ ∂dyadicShiftLaw,
      (∀ (H : ℕ) (ε : ℚ),0<ε→∀ i,Tendsto (fun n=>(quenchedLaw ω 0)
        {z | ((ω,z),θ (D.levels n))∈D.driftEvent γ n i (H+1:ℕ) ε}) atTop (𝓝 0)) ∧
      (∀ (L : ℕ) (ε : ℚ),0<ε→∀ i,∀ᶠ n in atTop,(ω,θ (D.levels n))∉D.spatialEvent γ n i (L+1:ℕ) ε) ∧
      (∀ H : ℕ,Tendsto (fun n=>∫⁻ z,D.J γ n (H+1:ℕ) ω θ z ∂quenchedLaw ω 0) atTop (𝓝 0)) ∧
      (∀ (H : ℕ) (ε : ℚ),0<ε→∀ i j,Tendsto (fun n=>(quenchedLaw ω 0)
        {z | ((ω,z),θ (D.levels n))∈D.bracketEvent γ σ n i j (H+1:ℕ) ε}) atTop (𝓝 0)) := by
    filter_upwards [hωD,hωS,hωJ,hωC] with θ hD hS hJ hC
    exact ⟨hD,hS,hJ,hC⟩
  obtain ⟨θ,hD,hS,hJ,hC⟩ := hθ.exists
  have hr (n : ℕ) : 0<time n := Real.toNNReal_pos.2 (by positivity)
  have hrc (n : ℕ) : (time n:ℝ)=(2:ℝ)^n := Real.coe_toNNReal _ (by positivity)
  obtain ⟨hY,hT⟩ := W WalkSpace (quenchedLaw ω 0) B σ walkHistoryFiltration time N
    (fun n=>D.M γ n ω θ) (fun n=>D.Q γ n ω θ)
    (fun n=>D.Y γ n ω θ) (fun n m=>D.J γ n m ω θ)
    hr (fun n hn=>(hωM n hn θ).1)
    (by
      intro n hn i j
      have h := (hωM n hn θ).2 i j
      exact ⟨h.1,fun z=>⟨h.2.1 z,correctorCovariation_finiteVariation _ _ _ _ _ _ z⟩,h.2.2⟩)
    (by
      intro n hn i z t
      exact ⟨rightContinuous_compensatedReward _ _ _ _,exists_leftLimit_compensatedReward _ _ _ _⟩)
    (by
      intro H ε he i j
      simpa only [bracketEvent,Set.mem_ofPred_eq,Q,hrc] using hC H ε he i j)
    (fun n m=>D.measurable_J γ hu n m ω θ) hJ
    (by
      intro n H
      filter_upwards [ae_goodGaps_quenchedLaw ω 0] with z hz
      intro t ht₀ ht
      exact correctorMartingale_jump_four_le _ _ _ _ ((ω,z),_) hz t ht₀ ht)
    (fun n=>D.measurable_Y γ n ω θ)
    (by
      intro n H
      filter_upwards [ae_goodGaps_quenchedLaw ω 0] with z hz
      intro t ht
      exact D.smooth_error_four_le γ n ω θ z _ hz t ht)
  exact ⟨fun n=>D.Y γ n ω θ,fun n=>D.measurable_Y γ n ω θ,hY,hT,
    D.tendsto_quenched_approximation γ hγ hu hfree ω θ hD hS hJ hT⟩


/-- The operator norm controls every entry in the standard orthonormal basis. -/
theorem abs_matrix_entry_le_opNorm (A : Matrix Axis Axis ℝ) (i j : Axis) :
    |A i j|≤‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  let v : EuclideanSpace ℝ Axis := PiLp.single 2 j 1
  have hv : ‖v‖=1 := by simp [v]
  have he : A.toEuclideanLin.toContinuousLinearMap v i=A i j := by
    change (Matrix.mulVec A (Pi.single j (1:ℝ) : Axis→ℝ)) i=A i j
    rw [Matrix.mulVec_single_one]
    rfl
  calc
    _ = ‖A.toEuclideanLin.toContinuousLinearMap v i‖ := by rw [he,Real.norm_eq_abs]
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap v‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖*‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [hv,mul_one]

noncomputable def vectorDriftEvent (n : ℕ) (m : ℝ≥0) (ε : ℝ) :
    Set (ShiftedWalkSpace dfix (2^D.levels n)) :=
  {q | ∃ t≤time n*m, ε*a γ n < ‖(toLp 2 (fun i : Axis=>walkOccupation
    (fun x=>(drift (shiftedTranslate x (q.1.1,q.2)).1 0 i:ℝ)+
      shiftedGenerator (D.potential n i) (shiftedTranslate x (q.1.1,q.2))) t q.1.2) : EuclideanSpace ℝ Axis)‖}

noncomputable def vectorSpatialEvent (n : ℕ) (L ε : ℝ) :
    Set (ShiftedEnvironment dfix (2^D.levels n)) :=
  {w | ∃ x : Lattice,
    ‖(toLp 2 (fun j : Axis=>(x j:ℝ)) : EuclideanSpace ℝ Axis)‖≤L*a γ n+1 ∧
    ε*a γ n< ‖(toLp 2 (fun i : Axis=>D.potential n i (shiftedTranslate x w)) : EuclideanSpace ℝ Axis)‖}

noncomputable def operatorBracketEvent (σ : Axis→ℝ) (n : ℕ) (m : ℝ≥0) (ε : ℝ) :
    Set (ShiftedWalkSpace dfix (2^D.levels n)) :=
  {q | ∃ t≤time n*m,ε< ‖(Matrix.toEuclideanLin (fun i j : Axis=>correctorCovariation (D.potential n) (a γ n) ((2:ℝ)^n)
    (q.1.1,q.2) i j t q.1.2-(t:ℝ)/(2:ℝ)^n*(if i=j then (σ i)^2 else 0) :
      Matrix Axis Axis ℝ)).toContinuousLinearMap‖}

set_option maxHeartbeats 1000000 in
/-- Lemma 6.1 with exactly the vector and operator-norm summability
hypotheses (errsum), (spmax), (brsum), and (jumps) of the manuscript. -/
theorem quenched_annealed_limit_of_vector_summability (W : ContinuousTimeWhitt)
    (B : StandardBrownianModel) (σ : Axis→ℝ) (hγ : 0≤γ)
    (hu : ∀ n i,Measurable (D.potential n i))
    (hL2 : ∃ N : ℕ,∀ n≥N,∀ i,MemLp (D.potential n i) 2 (shiftedEnvironmentLaw (2^D.levels n) dfix))
    (hfree : ∀ n (i : Axis),¬i.val<dfix→D.potential n i=0)
    (hDr : ∀ (H : ℕ) (ε : ℚ),0<ε→∃ N : ℕ,
      (∑' n,shiftedAnnealedLaw dfix (2^D.levels (n+N)) (D.vectorDriftEvent γ (n+N) (H+1:ℕ) ε))<∞)
    (hSp : ∀ (L : ℕ) (ε : ℚ),0<ε→∃ N : ℕ,
      (∑' n,shiftedEnvironmentLaw (2^D.levels (n+N)) dfix (D.vectorSpatialEvent γ (n+N) (L+1:ℕ) ε))<∞)
    (hBr : ∀ (H : ℕ) (ε : ℚ),0<ε→∃ N : ℕ,
      (∑' n,shiftedAnnealedLaw dfix (2^D.levels (n+N)) (D.operatorBracketEvent γ σ (n+N) (H+1:ℕ) ε))<∞)
    (hJump : ∀ H : ℕ,∃ N : ℕ,
      (∑' n,∫⁻ q,D.jumps γ (n+N) (H+1:ℕ) q ∂shiftedAnnealedLaw dfix (2^D.levels (n+N)))<∞) :
    (∀ᵐ ω ∂environmentLaw dfix,TendstoInDistribution
      (fun T : ℝ≥0=>scaledPath (spatialScale dfix γ T) T) atTop
      (B.scaledPath σ) (fun _=>quenchedLaw ω 0) B.P) ∧
    TendstoInDistribution
      (fun T : ℝ≥0=>fun p : Environment dfix×WalkSpace=>scaledPath (spatialScale dfix γ T) T p.2)
      atTop (B.scaledPath σ) (fun _=>annealedLaw dfix 0) B.P := by
  apply D.quenched_annealed_limit_of_summability γ W B σ hγ hu hL2 hfree _ _ _ hJump
  · intro H ε he i
    obtain ⟨N,hN⟩ := hDr H ε he
    refine ⟨N,lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) hN⟩
    intro n
    apply measure_mono
    intro q hq
    obtain ⟨t,ht,h⟩ := hq
    refine ⟨t,ht,h.trans_le ?_⟩
    let v : EuclideanSpace ℝ Axis := toLp 2 (fun i=>walkOccupation
      (fun x=>(drift (shiftedTranslate x (q.1.1,q.2)).1 0 i:ℝ)+
        shiftedGenerator (D.potential (n+N) i) (shiftedTranslate x (q.1.1,q.2))) t q.1.2)
    change |v i|≤‖v‖
    rw [←Real.norm_eq_abs]
    exact PiLp.norm_apply_le v i
  · intro L ε he i
    obtain ⟨N,hN⟩ := hSp (3*(L+1)+1) ε he
    have ha : ∀ᶠ n : ℕ in atTop,1≤a γ n := by
      filter_upwards [eventually_scale_bounds γ hγ] with n hn
      refine le_trans ?_ hn.2
      apply Real.le_sqrt_of_sq_le
      simpa only [one_pow] using (one_le_pow₀ (by norm_num : (1:ℝ)≤2) : 1≤(2:ℝ)^n)
    obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 ha
    refine ⟨N₀+N,?_⟩
    have hle (n : ℕ) : shiftedEnvironmentLaw (2^D.levels (n+(N₀+N))) dfix
        (D.spatialEvent γ (n+(N₀+N)) i (L+1:ℕ) ε)≤
        shiftedEnvironmentLaw (2^D.levels (n+(N₀+N))) dfix
          (D.vectorSpatialEvent γ (n+(N₀+N)) ((3*(L+1)+1)+1:ℕ) ε) := by
      apply measure_mono
      intro w hw
      obtain ⟨x,hx,hh⟩ := hw
      refine ⟨x,?_,hh.trans_le ?_⟩
      swap
      · let v : EuclideanSpace ℝ Axis := toLp 2 (fun i=>D.potential (n+(N₀+N)) i (shiftedTranslate x w))
        change |v i|≤‖v‖
        rw [←Real.norm_eq_abs]
        exact PiLp.norm_apply_le v i
      let b := (L+1:ℕ)*a γ (n+(N₀+N))+1
      have hb : 0≤b := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) zero_le_one
      have hy := euclidean_dist_le_three (x:=(toLp 2 (fun j : Axis=>(x j:ℝ)))) (y:=0) hb
        (fun j=>by simpa only [PiLp.zero_apply,sub_zero] using hx j)
      rw [dist_zero_right] at hy
      refine hy.trans ?_
      have ha' := hN₀ (n+(N₀+N)) (by omega)
      dsimp [b]
      push_cast
      nlinarith
    have hsum := ENNReal.tsum_le_tsum hle
    refine hsum.trans_lt ?_
    let f (n : ℕ) := shiftedEnvironmentLaw (2^D.levels n) dfix
      (D.vectorSpatialEvent γ n ((3*(L+1)+1)+1:ℕ) ε)
    change (∑' n,f (n+(N₀+N)))<∞
    have hh : (∑' n,f ((n+N₀)+N))≤∑' n,f (n+N) :=
      ENNReal.tsum_comp_le_tsum_of_injective (f:=fun n : ℕ=>n+N₀)
        (fun x y h=>by dsimp only at h; omega) (fun n=>f (n+N))
    simpa only [Nat.add_assoc] using hh.trans_lt hN
  · intro H ε he i j
    obtain ⟨N,hN⟩ := hBr H ε he
    refine ⟨N,lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) hN⟩
    intro n
    apply measure_mono
    intro q hq
    obtain ⟨t,ht,h⟩ := hq
    let A : Matrix Axis Axis ℝ := fun i j=>correctorCovariation (D.potential (n+N)) (a γ (n+N)) ((2:ℝ)^(n+N))
      (q.1.1,q.2) i j t q.1.2-(t:ℝ)/(2:ℝ)^(n+N)*(if i=j then (σ i)^2 else 0)
    exact ⟨t,ht,h.trans_le (abs_matrix_entry_le_opNorm A i j)⟩

end DyadicCorrectorFamily


local instance (k : ℕ) : NeZero (2^k) := ⟨by positivity⟩

/-- The mean square displacement implication of Lemma 6.1. Only the expected
diagonal brackets in the oriented directions are required. The error is
measured using the unscaled martingale and the common superdiffusive scale. -/
theorem annealed_meanSquare_of_corrector_approximation
    (dfix : ℕ) (hd : 0<dfix) (hd₃ : dfix≤3) (γ : ℝ) (hγ : 0<γ)
    (σ : ℝ) (hσ : 0<σ) (levels : ℝ≥0→ℕ)
    (u : (T : ℝ≥0)→Axis→ShiftedEnvironment dfix (2^levels T)→ℝ)
    (hu : ∀ T i,Measurable (u T i))
    (hL2 : ∀ T i,MemLp (u T i) 2 (shiftedEnvironmentLaw (2^levels T) dfix)) :
    let a := fun T : ℝ≥0=>Real.sqrt ((T:ℝ)*(Real.log T)^γ)
    let μ := fun T : ℝ≥0=>shiftedAnnealedLaw dfix (2^levels T)
    let X := fun (T : ℝ≥0) (i : Axis) (q : ShiftedWalkSpace dfix (2^levels T))=>
      (continuousPath 0 q.1.2 T i:ℝ)
    let M := fun (T : ℝ≥0) (i : Axis) (q : ShiftedWalkSpace dfix (2^levels T))=>
      correctorMartingale (u T) 1 1 (q.1.1,q.2) i T q.1.2
    let Q := fun (T : ℝ≥0) (i : Axis) (q : ShiftedWalkSpace dfix (2^levels T))=>
      correctorCovariation (u T) (a T) T (q.1.1,q.2) i i T q.1.2
    Tendsto (fun T=>(∫ q,∑ i : Axis,(X T i q-M T i q)^2 ∂μ T)/(a T)^2) atTop (𝓝 0) →
    (∀ i : Axis,i.val<dfix→Tendsto (fun T=>∫ q,Q T i q ∂μ T) atTop (𝓝 (σ^2))) →
    (fun T : ℝ≥0=>annealedMeanSquare dfix T) ~[atTop]
      (fun T : ℝ≥0=>(dfix:ℝ)*σ^2*T*(Real.log T)^γ) := by
  dsimp only
  intro hE hBr
  let a := fun T : ℝ≥0=>Real.sqrt ((T:ℝ)*(Real.log T)^γ)
  let μ := fun T : ℝ≥0=>shiftedAnnealedLaw dfix (2^levels T)
  let X := fun (T : ℝ≥0) (i : Axis) (q : ShiftedWalkSpace dfix (2^levels T))=>
    (continuousPath 0 q.1.2 T i:ℝ)
  let M := fun (T : ℝ≥0) (i : Axis) (q : ShiftedWalkSpace dfix (2^levels T))=>
    correctorMartingale (u T) 1 1 (q.1.1,q.2) i T q.1.2
  let Q := fun (T : ℝ≥0) (i : Axis) (q : ShiftedWalkSpace dfix (2^levels T))=>
    correctorCovariation (u T) (a T) T (q.1.1,q.2) i i T q.1.2
  let F := fun (i : Axis) (T : ℝ≥0)=>(∫ p : Environment dfix×WalkSpace,
    (continuousPath 0 p.2 T i:ℝ)^2 ∂annealedLaw dfix 0)/((T:ℝ)*(Real.log T)^γ)
  have hX (T : ℝ≥0) (i : Axis) : MemLp (X T i) 2 (μ T) :=
    (memLp_two_continuousPath (dfix:=dfix) 0 T.coe_nonneg i).comp_measurePreserving
      (measurePreserving_fst (μ:=annealedLaw dfix 0) (ν:=cellShiftLaw (2^levels T)))
  have hM (T : ℝ≥0) (i : Axis) : MemLp (M T i) 2 (μ T) :=
    (integral_shifted_compensatedReward_sq_eq
      (fun w c=>correctorNormalizedReward (u T) 1 1 w c i)
      (fun c=>measurable_correctorNormalizedReward _ (hu T) _ _ c i)
      (fun c=>memLp_correctorNormalizedReward _ _ _ (hL2 T) i c) T).1
  have hE' (i : Axis) : Tendsto (fun T=>(∫ q,(X T i q-M T i q)^2 ∂μ T)/(a T)^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE
      (fun T=>div_nonneg (integral_nonneg (fun _=>sq_nonneg _)) (sq_nonneg _)) (fun T=>?_ )
    have hI (j : Axis) := ((hX T j).sub (hM T j)).integrable_sq
    exact div_le_div_of_nonneg_right (integral_mono (hI i)
      (integrable_finsetSum _ (fun j _=>hI j))
      (fun q=>Finset.single_le_sum (fun j _=>sq_nonneg (X T j q-M T j q)) (Finset.mem_univ i))) (sq_nonneg _)
  have hF (i : Axis) : Tendsto (F i) atTop (𝓝 (if i.val<dfix then σ^2 else 0)) := by
    by_cases hi : i.val<dfix
    · rw [if_pos hi]
      let G := fun T : ℝ≥0=>∫ q,Q T i q ∂μ T
      have hnear : ∀ᶠ T : ℝ≥0 in atTop,
          |Real.sqrt (F i T)-Real.sqrt (G T)|≤
            Real.sqrt ((∫ q,(X T i q-M T i q)^2 ∂μ T)/(a T)^2) := by
        filter_upwards [eventually_gt_atTop (1:ℝ≥0)] with T hT
        let V := fun q=>X T i q / a T
        let N := fun q=>M T i q / a T
        have ht : (1:ℝ)<(T:ℝ) := by exact_mod_cast hT
        have ha2 : (a T)^2=(T:ℝ)*(Real.log T)^γ :=
          Real.sq_sqrt (mul_nonneg T.coe_nonneg (Real.rpow_nonneg (Real.log_pos ht).le _))
        have hV : MemLp V 2 (μ T) := by
          simpa only [V,div_eq_mul_inv,mul_comm] using (hX T i).const_mul (a T)⁻¹
        have hN : MemLp N 2 (μ T) := by
          simpa only [N,div_eq_mul_inv,mul_comm] using (hM T i).const_mul (a T)⁻¹
        have hVeq : (∫ q,V q^2 ∂μ T)=F i T := by
          simp_rw [V,div_pow,integral_div,ha2]
          dsimp only [F,X]
          congr 1
          have hmp := measurePreserving_fst (μ:=annealedLaw dfix 0) (ν:=cellShiftLaw (2^levels T))
          have hh : AEStronglyMeasurable (fun p : Environment dfix×WalkSpace=>(continuousPath 0 p.2 T i:ℝ)^2) ((μ T).map Prod.fst) := by
            rw [show (μ T).map Prod.fst=annealedLaw dfix 0 from hmp.map_eq]
            exact (memLp_two_continuousPath (dfix:=dfix) 0 T.coe_nonneg i).integrable_sq.aestronglyMeasurable
          exact (integral_map hmp.measurable.aemeasurable hh).symm.trans (by rw [show (μ T).map Prod.fst=annealedLaw dfix 0 from hmp.map_eq])
        have hNeq : (∫ q,N q^2 ∂μ T)=G T := by
          have h := integral_shifted_compensatedReward_cross_eq
            (fun w c=>correctorNormalizedReward (u T) (a T) T w c i)
            (fun w c=>correctorNormalizedReward (u T) (a T) T w c i)
            (fun c=>measurable_correctorNormalizedReward _ (hu T) _ _ c i)
            (fun c=>measurable_correctorNormalizedReward _ (hu T) _ _ c i)
            (fun c=>memLp_correctorNormalizedReward _ _ _ (hL2 T) i c)
            (fun c=>memLp_correctorNormalizedReward _ _ _ (hL2 T) i c) T
          have he (q : ShiftedWalkSpace dfix (2^levels T)) :
              N q=correctorMartingale (u T) (a T) T (q.1.1,q.2) i T q.1.2 := by
            simp only [N,M,correctorMartingale_eq,if_pos hi,div_one]
          simp_rw [he,pow_two]
          exact h
        have hErr : (∫ q,(V q-N q)^2 ∂μ T)=(∫ q,(X T i q-M T i q)^2 ∂μ T)/(a T)^2 := by
          simp_rw [V,N,←sub_div,div_pow,integral_div]
        simpa only [hVeq,hNeq,hErr] using abs_sqrt_integral_sq_sub_le hV hN
      have hsqrtE := Real.continuous_sqrt.continuousAt.tendsto.comp (hE' i)
      rw [Real.sqrt_zero] at hsqrtE
      have hsqrtG := Real.continuous_sqrt.continuousAt.tendsto.comp (hBr i hi)
      have hsub : Tendsto (fun T=>Real.sqrt (F i T)-Real.sqrt (G T)) atTop (𝓝 0) := by
        apply Metric.tendsto_nhds.2
        intro ε hε
        filter_upwards [hnear,(tendsto_order.1 hsqrtE).2 ε hε] with T hT hεT
        rw [Real.dist_eq,sub_zero]
        exact hT.trans_lt hεT
      have hsqrtF : Tendsto (fun T=>Real.sqrt (F i T)) atTop (𝓝 (Real.sqrt (σ^2))) := by
        have hh := hsub.add hsqrtG
        simp only [zero_add,Function.comp_apply] at hh
        exact hh.congr (fun T=>sub_add_cancel _ _)
      have hh := hsqrtF.pow 2
      rw [Real.sq_sqrt (sq_nonneg σ)] at hh
      refine hh.congr' ?_
      filter_upwards [eventually_gt_atTop (1:ℝ≥0)] with T hT
      have ht : (1:ℝ)<(T:ℝ) := by exact_mod_cast hT
      exact Real.sq_sqrt (div_nonneg (integral_nonneg fun _=>sq_nonneg _)
        (mul_nonneg T.coe_nonneg (Real.rpow_nonneg (Real.log_pos ht).le _)))
    · rw [if_neg hi]
      have h := (tendsto_rpow_neg_atTop hγ).comp (Real.tendsto_log_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id))
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (1:ℝ≥0)] with T hT
      have ht : (1:ℝ)<(T:ℝ) := by exact_mod_cast hT
      have hL : 0<(Real.log T)^γ := Real.rpow_pos_of_pos (Real.log_pos ht) _
      dsimp only [F,Function.comp_apply,id_eq]
      rw [integral_freeCoordinate_sq i (Nat.le_of_not_gt hi) T.coe_nonneg,Real.rpow_neg (Real.log_pos ht).le]
      field_simp
  have hsum : (∑ i : Axis,if i.val<dfix then σ^2 else 0)=(dfix:ℝ)*σ^2 := by
    have hd' : dfix=1∨dfix=2∨dfix=3 := by omega
    rcases hd' with rfl|rfl|rfl <;> norm_num [Fin.sum_univ_three,Axis]
    all_goals ring
  have hh := tendsto_finsetSum (s:=univ) fun i _=>hF i
  rw [hsum] at hh
  have hlim : Tendsto (fun T : ℝ≥0=>annealedMeanSquare dfix T/((T:ℝ)*(Real.log T)^γ)) atTop (𝓝 ((dfix:ℝ)*σ^2)) := by
    refine hh.congr (fun T=>?_)
    rw [annealedMeanSquare_eq_sum dfix T.coe_nonneg,Finset.sum_div]
  have hc : 0<(dfix:ℝ)*σ^2 := by positivity
  apply isEquivalent_of_tendsto_one
  have h := hlim.div_const ((dfix:ℝ)*σ^2)
  rw [div_self hc.ne'] at h
  refine h.congr fun T=>?_
  dsimp only [Pi.div_apply]
  rw [div_div]
  congr 1
  ring

/-- Lemma 6.1 in the current manuscript. The four summability estimates
give the quenched and annealed path limits. The two additional annealed
limits give the mean square displacement asymptotic. The only cited probabilistic input
is the continuous-time martingale FCLT of Whitt. -/
theorem martingale_approximation_of_summability (W : ContinuousTimeWhitt)
    (dfix : ℕ) (hd : 0<dfix) (hd₃ : dfix≤3) (γ : ℝ) (hγ : 0<γ)
    (B : StandardBrownianModel) (σ : ℝ) (hσ : 0<σ)
    (levels : ℝ≥0→ℕ)
    (u : (T : ℝ≥0)→Axis→ShiftedEnvironment dfix (2^levels T)→ℝ)
    (hu : ∀ T i,Measurable (u T i))
    (hL2 : ∀ T i,MemLp (u T i) 2 (shiftedEnvironmentLaw (2^levels T) dfix))
    (hfree : ∀ T (i : Axis),¬i.val<dfix→u T i=0) :
    let D : DyadicCorrectorFamily dfix :=
      ⟨fun n=>levels (DyadicCorrectorFamily.time n),fun n=>u (DyadicCorrectorFamily.time n)⟩
    let s := fun i : Axis=>if i.val<dfix then σ else 1
    let a := fun T : ℝ≥0=>Real.sqrt ((T:ℝ)*(Real.log T)^γ)
    let μ := fun T : ℝ≥0=>shiftedAnnealedLaw dfix (2^levels T)
    let X := fun (T : ℝ≥0) (i : Axis) (q : ShiftedWalkSpace dfix (2^levels T))=>
      (continuousPath 0 q.1.2 T i:ℝ)
    let M := fun (T : ℝ≥0) (i : Axis) (q : ShiftedWalkSpace dfix (2^levels T))=>
      correctorMartingale (u T) 1 1 (q.1.1,q.2) i T q.1.2
    let Q := fun (T : ℝ≥0) (i : Axis) (q : ShiftedWalkSpace dfix (2^levels T))=>
      correctorCovariation (u T) (a T) T (q.1.1,q.2) i i T q.1.2
    (∀ (H : ℕ) (ε : ℚ),0<ε→∃ N : ℕ,
      (∑' n,shiftedAnnealedLaw dfix (2^D.levels (n+N)) (D.vectorDriftEvent γ (n+N) (H+1:ℕ) ε))<∞) →
    (∀ (L : ℕ) (ε : ℚ),0<ε→∃ N : ℕ,
      (∑' n,shiftedEnvironmentLaw (2^D.levels (n+N)) dfix (D.vectorSpatialEvent γ (n+N) (L+1:ℕ) ε))<∞) →
    (∀ (H : ℕ) (ε : ℚ),0<ε→∃ N : ℕ,
      (∑' n,shiftedAnnealedLaw dfix (2^D.levels (n+N)) (D.operatorBracketEvent γ s (n+N) (H+1:ℕ) ε))<∞) →
    (∀ H : ℕ,∃ N : ℕ,
      (∑' n,∫⁻ q,D.jumps γ (n+N) (H+1:ℕ) q ∂shiftedAnnealedLaw dfix (2^D.levels (n+N)))<∞) →
    ((∀ᵐ ω ∂environmentLaw dfix,TendstoInDistribution
        (fun T : ℝ≥0=>scaledPath (spatialScale dfix γ T) T) atTop
        (B.scaledPath s) (fun _=>quenchedLaw ω 0) B.P) ∧
      TendstoInDistribution
        (fun T : ℝ≥0=>fun p : Environment dfix×WalkSpace=>scaledPath (spatialScale dfix γ T) T p.2)
        atTop (B.scaledPath s) (fun _=>annealedLaw dfix 0) B.P) ∧
    (Tendsto (fun T=>(∫ q,∑ i : Axis,(X T i q-M T i q)^2 ∂μ T)/(a T)^2) atTop (𝓝 0) →
      (∀ i : Axis,i.val<dfix→Tendsto (fun T=>∫ q,Q T i q ∂μ T) atTop (𝓝 (σ^2))) →
      (fun T : ℝ≥0=>annealedMeanSquare dfix T) ~[atTop]
        (fun T : ℝ≥0=>(dfix:ℝ)*σ^2*T*(Real.log T)^γ)) := by
  dsimp only
  intro hDr hSp hBr hJump
  let D : DyadicCorrectorFamily dfix :=
    ⟨fun n=>levels (DyadicCorrectorFamily.time n),fun n=>u (DyadicCorrectorFamily.time n)⟩
  refine ⟨D.quenched_annealed_limit_of_vector_summability γ W B (fun i=>if i.val<dfix then σ else 1) hγ.le
    (fun n i=>hu (DyadicCorrectorFamily.time n) i)
    ⟨0,fun n _ i=>hL2 (DyadicCorrectorFamily.time n) i⟩
    (fun n i hi=>hfree (DyadicCorrectorFamily.time n) i hi)
    hDr hSp hBr hJump,?_⟩
  exact annealed_meanSquare_of_corrector_approximation dfix hd hd₃ γ hγ σ hσ levels u hu hL2

end OrientedLines
