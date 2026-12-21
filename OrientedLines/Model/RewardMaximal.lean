module

public import OrientedLines.Model.StationaryRewardBracket
public import OrientedLines.Whitt.Scalar.Maximal

/-! # Maximal estimates for the compensated stationary rewards -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped ENNReal NNReal Topology

namespace OrientedLines

variable {dfix : ℕ}

/-- The squared running supremum on the entire time interval. -/
noncomputable def rewardRunningSquare (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (T : ℝ≥0) (z : WalkSpace) : ℝ≥0∞ :=
  ⨆ t : Set.Iic T, ENNReal.ofReal ((compensatedReward ω r t.1 z)^2)

private theorem compensatedReward_right_local (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (t : ℝ≥0) (z : WalkSpace) (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ u : ℝ≥0,t≤u → (u:ℝ)<(t:ℝ)+δ →
      |compensatedReward ω r u z-compensatedReward ω r t z|<ε := by
  let c := realizedJumpClock z.1
  let H := fun u : ℝ≥0 => walkOccupation (rewardRate ω r) u z
  obtain ⟨δ,hδ,hδ'⟩ := (Metric.continuousAt_iff.1
    (continuous_walkOccupation (rewardRate ω r) z).continuousAt) ε hε
  refine ⟨min δ (c.jumpTime (c.count t)-t),lt_min hδ (sub_pos.mpr (c.lt_jumpTime_count t)),?_⟩
  intro u htu hu
  have hcount : c.count u=c.count t := by
    apply le_antisymm
    · apply c.count_le_of_lt
      have h := min_le_right δ (c.jumpTime (c.count t)-t)
      linarith
    · exact c.monotone_count htu
  have hdist : dist u t<δ := by
    rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (t:ℝ)≤u from htu))]
    have h := min_le_left δ (c.jumpTime (c.count t)-t)
    linarith
  have h := hδ' hdist
  rw [Real.dist_eq] at h
  unfold compensatedReward
  have hJ : walkRewardSum r u z=walkRewardSum r t z := by
    unfold walkRewardSum
    change (∑ k ∈ range (c.count u), r (walkState 0 z.2 k) (z.2 k)) =
      ∑ k ∈ range (c.count t), r (walkState 0 z.2 k) (z.2 k)
    rw [hcount]
  rw [hJ,show walkRewardSum r t z-walkOccupation (rewardRate ω r) u z-
    (walkRewardSum r t z-walkOccupation (rewardRate ω r) t z)=
      walkOccupation (rewardRate ω r) t z-walkOccupation (rewardRate ω r) u z by ring,abs_sub_comm]
  exact h

/-- The running supremum is determined by a countable family of rational
times and the terminal time. -/
theorem rewardRunningSquare_eq_rat (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (T : ℝ≥0) (z : WalkSpace) :
    rewardRunningSquare ω r T z =
      ⨆ q : ℚ, ENNReal.ofReal ((compensatedReward ω r (min T (q:ℝ).toNNReal) z)^2) := by
  let M := fun t => compensatedReward ω r t z
  let U := ⨆ q : ℚ, ENNReal.ofReal ((M (min T (q:ℝ).toNNReal))^2)
  have hle : U≤rewardRunningSquare ω r T z := by
    apply iSup_le
    intro q
    exact le_iSup (fun t : Set.Iic T => ENNReal.ofReal ((M t.1)^2))
      ⟨min T (q:ℝ).toNNReal,show min T (q:ℝ).toNNReal ≤ T from min_le_left _ _⟩
  refine le_antisymm ?_ hle
  apply iSup_le
  intro t
  by_contra! h
  have hfin : U≠⊤ := (h.trans ENNReal.ofReal_lt_top).ne
  let L := U.toReal
  have hh : L < (M t.1)^2 := by
    have h' := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 h
    simpa only [L,ENNReal.toReal_ofReal (sq_nonneg _)] using h'
  have hT : t.1<T := by
    by_contra! ht
    have ht' : t.1=T := le_antisymm t.2 ht
    obtain ⟨q,hq,_⟩ := exists_rat_btwn (show (T:ℝ)<(T:ℝ)+1 by linarith)
    have hq0 : 0≤(q:ℝ) := T.coe_nonneg.trans hq.le
    have hqT : T≤(q:ℝ).toNNReal := by
      exact_mod_cast (show (T:ℝ)≤((q:ℝ).toNNReal:ℝ) by rw [Real.coe_toNNReal _ hq0]; exact hq.le)
    have hu := le_iSup (fun q : ℚ => ENNReal.ofReal ((M (min T (q:ℝ).toNNReal))^2)) q
    rw [min_eq_left hqT] at hu
    exact (not_le_of_gt h) (by simpa only [ht'] using hu)
  have hcont : Continuous (fun x : ℝ => x^2) := continuous_id.pow 2
  obtain ⟨ε,hε,hε'⟩ := (Metric.continuousAt_iff.1 (hcont.continuousAt (x:=M t.1))) _ (sub_pos.mpr hh)
  obtain ⟨δ,hδ,hδ'⟩ := compensatedReward_right_local ω r t.1 z ε hε
  have hb : (t.1:ℝ)<min (T:ℝ) ((t.1:ℝ)+δ) :=
    lt_min (by exact_mod_cast hT) (lt_add_of_pos_right _ hδ)
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hb
  have hq0 : 0≤(q:ℝ) := t.1.coe_nonneg.trans hq₁.le
  let a := (q:ℝ).toNNReal
  have ha : (a:ℝ)=(q:ℝ) := Real.coe_toNNReal _ hq0
  have hat : t.1≤a := by exact_mod_cast (show (t.1:ℝ)≤a by rw [ha]; exact hq₁.le)
  have haT : a≤T := by exact_mod_cast (show (a:ℝ)≤T by rw [ha]; exact hq₂.le.trans (min_le_left _ _))
  have hsmall : (a:ℝ)<(t.1:ℝ)+δ := by rw [ha]; exact hq₂.trans_le (min_le_right _ _)
  have hdiff : dist (M a) (M t.1)<ε := by
    rw [Real.dist_eq]
    exact hδ' a hat hsmall
  have hpow := hε' hdiff
  rw [Real.dist_eq] at hpow
  have hh' : L < (M a)^2 := by
    change |(M a)^2-(M t.1)^2|<(M t.1)^2-L at hpow
    linarith [neg_abs_le ((M a)^2-(M t.1)^2)]
  have hu : ENNReal.ofReal ((M a)^2)≤U := by
    have h' := le_iSup (fun q : ℚ => ENNReal.ofReal ((M (min T (q:ℝ).toNNReal))^2)) q
    change ENNReal.ofReal ((M (min T a))^2)≤U at h'
    rwa [min_eq_right haT] at h'
  exact (not_le_of_gt hh') ((ENNReal.ofReal_le_iff_le_toReal hfin).1 hu)

/-- The continuous-time Doob L² bound for the compensated reward. -/
theorem lintegral_rewardRunningSquare_le (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (T : ℝ≥0) (hM : Martingale (compensatedReward ω r) walkHistoryFiltration (quenchedLaw ω 0))
    (hI : ∀ t,MemLp (compensatedReward ω r t) 2 (quenchedLaw ω 0)) :
    (∫⁻ z,rewardRunningSquare ω r T z ∂quenchedLaw ω 0) ≤
      ENNReal.ofReal (4 * ∫ z,(compensatedReward ω r T z)^2 ∂quenchedLaw ω 0) := by
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  let t (k _i : ℕ) := min T ((q k:ℚ):ℝ).toNNReal
  obtain ⟨S,hS,hSi,hSbound⟩ := Whitt.Scalar.exists_integrable_grid_bound_le
    hM hI t (fun k _ _ _ => le_rfl) (fun k => min_le_left _ _)
  have hnon : 0≤ᵐ[quenchedLaw ω 0] S :=
    hSbound.mono fun z hz => (sq_nonneg _).trans (hz 0 0 le_rfl)
  have hb : ∀ᵐ z ∂quenchedLaw ω 0, rewardRunningSquare ω r T z≤ENNReal.ofReal (S z) := by
    filter_upwards [hSbound] with z hz
    rw [rewardRunningSquare_eq_rat]
    apply iSup_le
    intro a
    obtain ⟨k,rfl⟩ := hq a
    exact ENNReal.ofReal_le_ofReal (hz k k le_rfl)
  exact (lintegral_mono_ae hb).trans (by
    rw [← ofReal_integral_eq_lintegral_ofReal hS hnon]
    exact ENNReal.ofReal_le_ofReal hSi)


/-- Joint measurability of marked sums in the environment and walk variables. -/
theorem measurable_annealed_rewardSum (r : Environment dfix → Choice → ℝ)
    (hm : ∀ c,Measurable (fun ω => r ω c)) (t : ℝ≥0) :
    Measurable (fun q : Environment dfix × WalkSpace =>
      walkRewardSum (fun x c => r (translate x q.1) c) t q.2) := by
  let F (k : ℕ) (q : Environment dfix × WalkSpace) :=
    r (annealedEnvAtJump k q) (q.2.2 k)
  have hr : Measurable (fun p : Environment dfix × Choice => r p.1 p.2) :=
    measurable_from_prod_countable_left hm
  have hF (k : ℕ) : Measurable (F k) :=
    hr.comp ((measurable_annealedEnvAtJump k).prodMk
      ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))
  exact measurable_variable_sum F (fun q => (realizedJumpClock q.2.1).count t) hF
    (((measurable_count t).comp measurable_fst).comp measurable_snd)

/-- Joint measurability of the time integrals of stationary observables. -/
theorem measurable_annealed_stationaryOccupation (f : Environment dfix → ℝ)
    (hf : Measurable f) (t : ℝ≥0) :
    Measurable (fun q : Environment dfix × WalkSpace =>
      walkOccupation (fun x => f (translate x q.1)) t q.2) := by
  let F (k : ℕ) (q : Environment dfix × WalkSpace) :=
    observedHolding t k q.2 * f (annealedEnvAtJump k q)
  have hF (k : ℕ) : Measurable (F k) :=
    (((measurable_history_holding t k).mono (walkHistoryFiltration.le t) le_rfl).comp measurable_snd).mul
      (hf.comp (measurable_annealedEnvAtJump k))
  have h := measurable_variable_sum F (fun q => (realizedJumpClock q.2.1).count t+1) hF
    ((((measurable_count t).comp measurable_fst).comp measurable_snd).add_const 1)
  convert h using 1
  funext q
  exact walkOccupation_eq_sum_of_count_le _ t q.2 _ le_rfl

theorem measurable_annealed_rewardRunningSquare (r : Environment dfix → Choice → ℝ)
    (hm : ∀ c,Measurable (fun ω => r ω c)) (t : ℝ≥0) :
    Measurable (fun q : Environment dfix × WalkSpace =>
      rewardRunningSquare q.1 (fun x c => r (translate x q.1) c) t q.2) := by
  simp_rw [rewardRunningSquare_eq_rat]
  apply Measurable.iSup
  intro a
  let u := min t (a:ℝ).toNNReal
  have h : Measurable (fun q : Environment dfix × WalkSpace =>
      compensatedReward q.1 (fun x c => r (translate x q.1) c) u q.2) := by
    have h' := (measurable_annealed_rewardSum r hm u).sub
      (measurable_annealed_stationaryOccupation (stationaryRewardRate r)
        (measurable_stationaryRewardRate r hm) u)
    convert h' using 1
    funext q
    unfold compensatedReward
    congr 1
    congr 1
    funext x
    exact rewardRate_translate r q.1 x
  exact ENNReal.measurable_ofReal.comp (h.pow_const 2)

/-- Annealed mean of the actual time integral of a nonnegative stationary
observable. -/
theorem lintegral_annealed_stationaryOccupation (f : Environment dfix → ℝ)
    (hf : Measurable f) (hn : ∀ ω,0≤f ω) (t : ℝ≥0) :
    (∫⁻ q : Environment dfix × WalkSpace,
      ENNReal.ofReal (walkOccupation (fun x => f (translate x q.1)) t q.2) ∂annealedLaw dfix 0) =
      (t:ℝ≥0∞) * ∫⁻ ω,ENNReal.ofReal (f ω) ∂environmentLaw dfix := by
  let F := ENNReal.ofReal ∘ f
  have hm : Measurable F := ENNReal.measurable_ofReal.comp hf
  let H : Environment dfix × WalkSpace → ℝ≥0∞ := fun q => ∑' k,
    holdDuring 0 t k q.2.1 * F (annealedEnvAtJump k q)
  have hH : Measurable H := Measurable.tsum fun k =>
    (((measurable_holdDuring 0 t k).comp measurable_fst).comp measurable_snd).mul
      (hm.comp (measurable_annealedEnvAtJump k))
  have h := lintegral_stationary_holds F hm (s:=0) (t:=(t:ℝ)) (by simp) t.coe_nonneg
  rw [sub_zero,ENNReal.ofReal_coe_nnreal] at h
  change (∫⁻ q,H q ∂annealedLaw dfix 0) = _ at h
  change _ = (t:ℝ≥0∞) * ∫⁻ ω,F ω ∂environmentLaw dfix
  rw [← h,lintegral_annealedLaw 0 H hH,lintegral_annealedLaw 0
    (fun q : Environment dfix × WalkSpace => ENNReal.ofReal (walkOccupation (fun x => f (translate x q.1)) t q.2))
    (ENNReal.measurable_ofReal.comp (measurable_annealed_stationaryOccupation f hf t))]
  apply lintegral_congr
  intro ω
  apply lintegral_congr_ae
  filter_upwards [ae_goodGaps_quenchedLaw ω 0] with z hz
  have he := ofReal_walkOccupation_sub (fun x => f (translate x ω))
    (fun x => hn _) (s:=0) (t:=t) bot_le z hz
  rw [walkOccupation_zero,sub_zero] at he
  rw [he]
  exact tsum_congr fun k => mul_comm _ _

/-- Quenched martingale isometry for a square-integrable reward, using its
predictable quadratic variation. -/
theorem integral_compensatedReward_sq_eq (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (hM : Martingale (fun (t : ℝ≥0) (z : WalkSpace) => (compensatedReward ω r t z)^2 -
      walkOccupation (rewardRate ω (fun x c => (r x c)^2)) t z)
      walkHistoryFiltration (quenchedLaw ω 0))
    (hI : ∀ t,MemLp (compensatedReward ω r t) 2 (quenchedLaw ω 0))
    (hH : ∀ t,Integrable (walkOccupation (rewardRate ω (fun x c => (r x c)^2)) t) (quenchedLaw ω 0))
    (t : ℝ≥0) :
    (∫ z,(compensatedReward ω r t z)^2 ∂quenchedLaw ω 0) =
      ∫ z,walkOccupation (rewardRate ω (fun x c => (r x c)^2)) t z ∂quenchedLaw ω 0 := by
  have h := hM.setIntegral_eq (show (0:ℝ≥0)≤t from bot_le) (s:=univ) MeasurableSet.univ
  simp only [compensatedReward,walkRewardSum_zero,walkOccupation_zero,sub_zero,zero_pow (by decide : (2:ℕ)≠0),
    Measure.restrict_univ,integral_zero] at h
  have h' := integral_sub (hI t).integrable_sq (hH t)
  change 0 = ∫ z,(compensatedReward ω r t z)^2 -
      walkOccupation (rewardRate ω (fun x c => (r x c)^2)) t z ∂quenchedLaw ω 0 at h
  rw [h'] at h
  linarith

/-- The actual annealed forward martingale maximal inequality with the exact
stationary quadratic rate. -/
theorem lintegral_annealed_rewardRunningSquare_le (r : Environment dfix → Choice → ℝ)
    (hm : ∀ c,Measurable (fun ω => r ω c))
    (hI : ∀ c,MemLp (fun ω => r ω c) 2 (environmentLaw dfix)) (T : ℝ≥0) :
    (∫⁻ q : Environment dfix × WalkSpace,
      rewardRunningSquare q.1 (fun x c => r (translate x q.1) c) T q.2 ∂annealedLaw dfix 0) ≤
      4*(T:ℝ≥0∞)*(∫⁻ ω,ENNReal.ofReal
        (stationaryRewardRate (fun η c => (r η c)^2) ω) ∂environmentLaw dfix) := by
  let f := stationaryRewardRate (fun η c => (r η c)^2)
  have hf : Measurable f := measurable_stationaryRewardRate _ (fun c => (hm c).pow_const 2)
  have hn (ω : Environment dfix) : 0≤f ω := rewardRate_nonneg ω _ (fun _ _ => sq_nonneg _) 0
  have he := lintegral_annealed_stationaryOccupation f hf hn T
  rw [mul_assoc,← he,← lintegral_const_mul' 4 _ (by norm_num)]
  rw [lintegral_annealedLaw 0 _ (measurable_annealed_rewardRunningSquare r hm T),
    lintegral_annealedLaw 0 (fun q : Environment dfix × WalkSpace =>
      4 * ENNReal.ofReal (walkOccupation (fun x => f (translate x q.1)) T q.2))
      (measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_annealed_stationaryOccupation f hf T)))]
  apply lintegral_mono_ae
  have hM := ae_martingale_stationaryReward_square r hm hI
  have hQ := ae_martingale_stationaryReward_sq_sub_rate r hm hI
  have hH := ae_integrable_stationary_rate_of_integrable (fun ω c => (r ω c)^2)
    (fun _ _ => sq_nonneg _) (fun c => (hm c).pow_const 2) (fun c => (hI c).integrable_sq)
  filter_upwards [hM,hQ,hH] with ω hM' hQ' hH'
  let R := fun x c => r (translate x ω) c
  have hmax := lintegral_rewardRunningSquare_le ω R T hM'.1 hM'.2.1
  have hiso := integral_compensatedReward_sq_eq ω R hQ' hM'.2.1 hH' T
  rw [hiso,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)] at hmax
  have hn' : 0 ≤ᵐ[quenchedLaw ω 0] walkOccupation (rewardRate ω (fun x c => (R x c)^2)) T :=
    Eventually.of_forall fun z => by
      change (0:ℝ) ≤ walkOccupation (rewardRate ω (fun x c => (R x c)^2)) T z
      have h := walkOccupation_mono (rewardRate ω (fun x c => (R x c)^2))
        (rewardRate_nonneg ω (fun x c => (R x c)^2) (fun _ _ => sq_nonneg _))
        (show (0:ℝ≥0)≤T from bot_le) z
      simpa only [walkOccupation_zero] using h
  rw [ofReal_integral_eq_lintegral_ofReal (hH' T) hn'] at hmax
  change _ ≤ ∫⁻ z,4 * ENNReal.ofReal (walkOccupation (fun x => f (translate x ω)) T z) ∂quenchedLaw ω 0
  rw [lintegral_const_mul' 4 _ (by norm_num)]
  have hR : rewardRate ω (fun x c => (R x c)^2) = fun x => f (translate x ω) :=
    funext fun x => rewardRate_translate (fun η c => (r η c)^2) ω x
  rw [hR] at hmax
  simpa only [ENNReal.ofReal_ofNat] using hmax


/-- The forward current martingale maximal estimate, with constant eight.
The reversed current needs the separate reversal of the actual clock. -/
theorem lintegral_annealed_currentRunningSquare_le (V : Axis → Environment dfix → ℝ)
    (hV : ∀ i,Measurable (V i)) (hI : ∀ i,MemLp (V i) 2 (environmentLaw dfix)) (T : ℝ≥0) :
    (∫⁻ q : Environment dfix × WalkSpace,
      rewardRunningSquare q.1 (currentReward (fun i x => V i (translate x q.1))) T q.2
        ∂annealedLaw dfix 0) ≤
      8*(T:ℝ≥0∞)*∑ i : Axis,∫⁻ ω,ENNReal.ofReal ((V i ω)^2) ∂environmentLaw dfix := by
  let r := stationaryCurrentReward V
  have h := lintegral_annealed_rewardRunningSquare_le r
    (measurable_stationaryCurrentReward V hV) (memLp_stationaryCurrentReward V hI) T
  have hR (ω : Environment dfix) :
      (fun x c => r (translate x ω) c) = currentReward (fun i x => V i (translate x ω)) :=
    funext fun x => funext fun c => stationaryCurrentReward_translate V ω x c
  simp_rw [hR] at h
  refine h.trans ?_
  let f := ENNReal.ofReal ∘ stationaryRewardRate (fun η c => (r η c)^2)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (measurable_stationaryRewardRate _ (fun c => (measurable_stationaryCurrentReward V hV c).pow_const 2))
  have hB : (∫⁻ ω,f ω ∂environmentLaw dfix) ≤
      2*∑ i : Axis,∫⁻ ω,ENNReal.ofReal ((V i ω)^2) ∂environmentLaw dfix := by
    have h₁ := lintegral_stationary_holds f hf (s:=0) (t:=1) (by norm_num) (by norm_num)
    rw [sub_zero,ENNReal.ofReal_one,one_mul] at h₁
    rw [← h₁]
    have he (q : Environment dfix × WalkSpace) (n : ℕ) :
        f (annealedEnvAtJump n q) = ENNReal.ofReal
          (∑ c : Choice,jumpRate q.1 (walkState 0 q.2.2 n) c *
            (currentReward (fun i x => V i (translate x q.1)) (walkState 0 q.2.2 n) c)^2) := by
      simp only [f,Function.comp_apply,stationaryRewardRate,rewardRate,r,annealedEnvAtJump,
        stationaryCurrentReward_translate,jumpRate_translate,add_zero]
    simp_rw [he]
    simpa only [sub_zero,ENNReal.ofReal_one,one_mul] using
      lintegral_currentQuadraticRate_le V hV (s:=0) (t:=1) (by norm_num) (by norm_num)
  calc
    _ ≤ 4*(T:ℝ≥0∞)*(2*∑ i : Axis,∫⁻ ω,ENNReal.ofReal ((V i ω)^2) ∂environmentLaw dfix) :=
      mul_le_mul' le_rfl hB
    _ = _ := by ring

end OrientedLines
