module
public import OrientedLines.Model.RewardEighthMoment
public import OrientedLines.Model.ClockPowerMoments
public import Mathlib.Algebra.Order.Chebyshev

/-! # Polynomial bounds on stationary marked rewards -/
@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped ENNReal NNReal
namespace OrientedLines
variable {dfix : ℕ}

private noncomputable def countPowerWeight (T : ℝ) (p n : ℕ) (g : ClockSpace) : ℝ≥0∞ :=
  if n<(realizedJumpClock g).count T+1 then (((realizedJumpClock g).count T+1:ℕ):ℝ≥0∞)^p else 0

private theorem measurable_countPowerWeight (T : ℝ) (p n : ℕ) : Measurable (countPowerWeight T p n) :=
  (measurable_of_countable (fun N : ℕ=>if n<N+1 then (((N+1:ℕ):ℝ≥0∞)^p) else 0)).comp (measurable_count T)

private theorem tsum_countPowerWeight (T : ℝ) (p : ℕ) (g : ClockSpace) :
    (∑' n,countPowerWeight T p n g)=(((realizedJumpClock g).count T+1:ℕ):ℝ≥0∞)^(p+1) := by
  let N := (realizedJumpClock g).count T+1
  have hz (n : ℕ) (hn : n∉range N) : countPowerWeight T p n g=0 := by
    exact if_neg (fun h=>hn (Finset.mem_range.mpr h))
  rw [(hasSum_sum_of_ne_finset_zero hz).tsum_eq]
  have he (n : ℕ) (hn : n∈range N) : countPowerWeight T p n g=(N:ℝ≥0∞)^p := by
    unfold countPowerWeight
    rw [if_pos (Finset.mem_range.mp hn)]
  rw [Finset.sum_congr rfl he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_succ,mul_comm]

/-- The stationary path envelope has the expected polynomial moment
bound because the clock and the environment at a fixed jump are independent. -/
theorem lintegral_stationaryPathEnvelope_pow_le (f : Environment dfix→ℝ)
    (hf : ∀ ω,0≤f ω) (hm : Measurable f) {T : ℝ} (hT : 1≤T) (p : ℕ) :
    (∫⁻ q,ENNReal.ofReal ((stationaryPathEnvelope f T q)^(p+1)) ∂annealedLaw dfix 0)≤
      ENNReal.ofReal ((((2*(p+1)).factorial:ℕ):ℝ)*Real.exp 7*T^(2*(p+1)))*
        ∫⁻ ω,ENNReal.ofReal ((f ω)^(p+1)) ∂environmentLaw dfix := by
  let F := fun ω=>ENNReal.ofReal ((f ω)^(p+1))
  let P := 2*p+1
  have hF : Measurable F := (hm.pow_const _).ennreal_ofReal
  have hW (n : ℕ) : Measurable (fun q : Environment dfix×WalkSpace=>
      countPowerWeight T P n q.2.1*F (annealedEnvAtJump n q)) :=
    (((measurable_countPowerWeight T P n).comp measurable_fst).comp measurable_snd).mul
      (hF.comp (measurable_annealedEnvAtJump n))
  have hpoint (q : Environment dfix×WalkSpace) :
      ENNReal.ofReal ((stationaryPathEnvelope f T q)^(p+1))≤
        ∑' n,countPowerWeight T P n q.2.1*F (annealedEnvAtJump n q) := by
    let N := (realizedJumpClock q.2.1).count T+1
    let a (n : ℕ) := f (annealedEnvAtJump n q)
    have hz (n : ℕ) (hn : n∉range N) : countPowerWeight T P n q.2.1*F (annealedEnvAtJump n q)=0 := by
      rw [countPowerWeight,if_neg (fun h=>hn (Finset.mem_range.mpr h)),zero_mul]
    rw [(hasSum_sum_of_ne_finset_zero hz).tsum_eq]
    have he (n : ℕ) (hn : n∈range N) : countPowerWeight T P n q.2.1*F (annealedEnvAtJump n q)=
        (N:ℝ≥0∞)^P*ENNReal.ofReal (a n^(p+1)) := by
      unfold countPowerWeight F
      rw [if_pos (Finset.mem_range.mp hn)]
    rw [Finset.sum_congr rfl he,←Finset.mul_sum,←ENNReal.ofReal_sum_of_nonneg (fun n _=>pow_nonneg (hf _) _),
      ←ENNReal.ofReal_natCast,←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change (((N:ℝ)*∑ n∈range N,a n)^(p+1))≤(N:ℝ)^P*∑ n∈range N,a n^(p+1)
    rw [mul_pow]
    have hJ := pow_sum_le_card_mul_sum_pow (s:=range N) (f:=a) (fun n _=>hf (annealedEnvAtJump n q)) p
    rw [Finset.card_range] at hJ
    calc
      _ ≤ (N:ℝ)^(p+1)*((N:ℝ)^p*∑ n∈range N,a n^(p+1)) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = _ := by rw [←mul_assoc,←pow_add,show p+1+p=P by dsimp [P]; omega]
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_tsum fun n=>(hW n).aemeasurable]
  simp_rw [lintegral_clock_mul_envAtJump _ _ (measurable_countPowerWeight T P _) F hF]
  rw [ENNReal.tsum_mul_right,←lintegral_tsum (fun n=>(measurable_countPowerWeight T P n).aemeasurable)]
  simp_rw [tsum_countPowerWeight,show P+1=2*(p+1) by dsimp [P]; omega]
  exact mul_le_mul_of_nonneg_right (lintegral_count_succ_pow_le hT _) (by positivity)

private theorem measurable_stationaryPathEnvelope (f : Environment dfix→ℝ)
    (hm : Measurable f) (T : ℝ) : Measurable (stationaryPathEnvelope f T) := by
  let N (q : Environment dfix×WalkSpace) := (realizedJumpClock q.2.1).count T+1
  have hN : Measurable N := (((measurable_count T).comp measurable_fst).comp measurable_snd).add_const 1
  have h := measurable_variable_sum (fun n q=>f (annealedEnvAtJump n q)) N
    (fun n=>hm.comp (measurable_annealedEnvAtJump n)) hN
  exact ((measurable_of_countable (fun n : ℕ=>(n:ℝ))).comp hN).mul h

theorem ae_integrable_stationaryPathEnvelope_pow (f : Environment dfix→ℝ)
    (hf : ∀ ω,0≤f ω) (hm : Measurable f) {T : ℝ} (hT : 1≤T) (p : ℕ)
    (hI : Integrable (fun ω=>f ω^(p+1)) (environmentLaw dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix, Integrable (fun z=>stationaryPathEnvelope f T (ω,z)^(p+1)) (quenchedLaw ω 0) := by
  let F (q : Environment dfix×WalkSpace) := ENNReal.ofReal ((stationaryPathEnvelope f T q)^(p+1))
  have hF : Measurable F := ((measurable_stationaryPathEnvelope f hm T).pow_const _).ennreal_ofReal
  have hfin : (∫⁻ q,F q ∂annealedLaw dfix 0)<⊤ :=
    (lintegral_stationaryPathEnvelope_pow_le f hf hm hT p).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((lintegral_ofReal_ne_top_iff_integrable hI.aestronglyMeasurable
          (Eventually.of_forall fun ω=>pow_nonneg (hf ω) _)).2 hI).lt_top)
  rw [lintegral_annealedLaw 0 F hF] at hfin
  have hmeas : Measurable (fun ω=>∫⁻ z,F (ω,z) ∂quenchedLaw ω 0) := by
    simp_rw [←quenchedKernel_apply]
    exact hF.lintegral_kernel_prod_right
  filter_upwards [ae_lt_top hmeas hfin.ne] with ω hω
  apply (lintegral_ofReal_ne_top_iff_integrable _ (Eventually.of_forall
    fun z=>pow_nonneg (stationaryPathEnvelope_nonneg f hf T (ω,z)) _)).1 hω.ne
  exact (((measurable_stationaryPathEnvelope f hm T).comp
    ((measurable_const (a:=ω)).prodMk measurable_id)).pow_const _).aestronglyMeasurable


private theorem integrable_reward_sq_sum_pow_four (r : Environment dfix→Choice→ℝ)
    (hm : ∀ c,Measurable (fun ω=>r ω c)) (hI : ∀ c,MemLp (fun ω=>r ω c) 8 (environmentLaw dfix)) :
    Integrable (fun ω=>(∑ c : Choice,(r ω c)^2)^4) (environmentLaw dfix) := by
  have h8 (c : Choice) : Integrable (fun ω=>(r ω c)^8) (environmentLaw dfix) := by
    convert (hI c).integrable_norm_pow (by decide : (8:ℕ)≠0) using 1
    funext ω
    rw [Real.norm_eq_abs]
    calc
      _ = (|r ω c|^2)^4 := by rw [sq_abs]; ring
      _ = _ := by ring
  apply ((integrable_finsetSum Finset.univ fun c _=>h8 c).const_mul ((Fintype.card Choice:ℝ)^3)).mono_nonneg
  · exact ((Finset.measurable_sum _ fun c _=>(hm c).pow_const 2).pow_const 4).aestronglyMeasurable
  · exact Eventually.of_forall fun _=>by positivity
  · apply Eventually.of_forall
    intro ω
    have h := pow_sum_le_card_mul_sum_pow (s:=Finset.univ) (f:=fun c : Choice=>(r ω c)^2) (fun _ _=>sq_nonneg _) 3
    simpa only [Finset.card_univ,←pow_mul,show (2*(3+1):ℕ)=8 by decide] using h

private theorem integrable_reward_fourth_sum_sq (r : Environment dfix→Choice→ℝ)
    (hm : ∀ c,Measurable (fun ω=>r ω c)) (hI : ∀ c,MemLp (fun ω=>r ω c) 8 (environmentLaw dfix)) :
    Integrable (fun ω=>(∑ c : Choice,(r ω c)^4)^2) (environmentLaw dfix) := by
  have h8 (c : Choice) : Integrable (fun ω=>(r ω c)^8) (environmentLaw dfix) := by
    convert (hI c).integrable_norm_pow (by decide : (8:ℕ)≠0) using 1
    funext ω
    rw [Real.norm_eq_abs]
    calc
      _ = (|r ω c|^2)^4 := by rw [sq_abs]; ring
      _ = _ := by ring
  apply ((integrable_finsetSum Finset.univ fun c _=>h8 c).const_mul (Fintype.card Choice:ℝ)).mono_nonneg
  · exact ((Finset.measurable_sum _ fun c _=>(hm c).pow_const 4).pow_const 2).aestronglyMeasurable
  · exact Eventually.of_forall fun _=>by positivity
  · apply Eventually.of_forall
    intro ω
    have h := pow_sum_le_card_mul_sum_pow (s:=Finset.univ) (f:=fun c : Choice=>(r ω c)^4) (fun _ _=>by positivity) 1
    simpa only [Finset.card_univ,pow_one,←pow_mul,show (4*(1+1):ℕ)=8 by decide] using h

theorem ae_memLp_rewardVariationBound_eight (r : Environment dfix→Choice→ℝ)
    (hm : ∀ c,Measurable (fun ω=>r ω c)) (hI : ∀ c,MemLp (fun ω=>r ω c) 8 (environmentLaw dfix))
    (T : ℝ≥0) (hT : 1≤(T:ℝ)) :
    ∀ᵐ ω ∂environmentLaw dfix,
      MemLp (rewardVariationBound ω (fun x c=>r (translate x ω) c) T) 8 (quenchedLaw ω 0) := by
  let f (ω : Environment dfix) := ∑ c : Choice,(r ω c)^2
  have hfn (ω) : 0≤f ω := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hfm : Measurable f := Finset.measurable_sum _ fun c _=>(hm c).pow_const 2
  have hfI : Integrable (fun ω=>f ω^(3+1)) (environmentLaw dfix) := integrable_reward_sq_sum_pow_four r hm hI
  filter_upwards [ae_integrable_stationaryPathEnvelope_pow f hfn hfm hT 3 hfI] with ω hω
  let R : Lattice→Choice→ℝ := fun x c=>r (translate x ω) c
  let V := rewardVariationBound ω R T
  let J := walkRewardSum (fun x c=>|R x c|) T
  let H := walkOccupation (rewardRate ω (fun x c=>|R x c|)) T
  let E := fun z=>stationaryPathEnvelope f T (ω,z)
  have hV : Measurable V :=
    ((measurable_history_rewardSum _ T).mono (walkHistoryFiltration.le T) le_rfl).add
    ((measurable_history_occupation _ T).mono (walkHistoryFiltration.le T) le_rfl)
  apply (integrable_norm_rpow_iff hV.aestronglyMeasurable (by norm_num : (8:ℝ≥0∞)≠0)
    (by norm_num : (8:ℝ≥0∞)≠⊤)).1
  simp only [ENNReal.toReal_ofNat,show (8:ℝ)=((8:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hJ (z) : J z^2≤E z := by
    simpa only [sq_abs] using walkRewardSum_sq_le_envelope (fun ω c=>|r ω c|) ω T z
  have hH (z) (hg : GoodGaps z.1) : H z^2≤3*(T:ℝ)^2*E z := by
    simpa only [sq_abs] using walkOccupation_rewardRate_sq_le_envelope (fun ω c=>|r ω c|) ω T z hg
  apply (hω.const_mul ((2*(1+3*(T:ℝ)^2))^4)).mono_nonneg (hV.norm.pow_const 8).aestronglyMeasurable
  · exact Eventually.of_forall fun _=>by positivity
  · filter_upwards [ae_goodGaps_quenchedLaw ω 0] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (rewardVariationBound_nonneg ω R T z)]
    change V z^8≤(2*(1+3*(T:ℝ)^2))^4*(E z)^4
    rw [show V z^8=(V z^2)^4 by ring]
    rw [←mul_pow]
    apply pow_le_pow_left₀ (sq_nonneg _) _ 4
    change (J z+H z)^2≤2*(1+3*(T:ℝ)^2)*E z
    nlinarith only [hJ z,hH z hz,sq_nonneg (J z-H z)]

private theorem ae_integrable_squaredJumpSum_pow_four (r : Environment dfix→Choice→ℝ)
    (hm : ∀ c,Measurable (fun ω=>r ω c)) (hI : ∀ c,MemLp (fun ω=>r ω c) 8 (environmentLaw dfix))
    (T : ℝ≥0) (hT : 1≤(T:ℝ)) :
    ∀ᵐ ω ∂environmentLaw dfix,
      Integrable (fun z=>(walkRewardSum (fun x c=>(r (translate x ω) c)^2) T z)^4) (quenchedLaw ω 0) := by
  let f (ω : Environment dfix) := ∑ c : Choice,(r ω c)^4
  have hfn (ω) : 0≤f ω := Finset.sum_nonneg fun _ _=>by positivity
  have hfm : Measurable f := Finset.measurable_sum _ fun c _=>(hm c).pow_const 4
  have hfI : Integrable (fun ω=>f ω^(1+1)) (environmentLaw dfix) := integrable_reward_fourth_sum_sq r hm hI
  filter_upwards [ae_integrable_stationaryPathEnvelope_pow f hfn hfm hT 1 hfI] with ω hω
  let J := walkRewardSum (fun x c=>(r (translate x ω) c)^2) T
  have hJ : Measurable J := (measurable_history_rewardSum _ T).mono (walkHistoryFiltration.le T) le_rfl
  apply hω.mono_nonneg (hJ.pow_const 4).aestronglyMeasurable
  · exact Eventually.of_forall fun _=>by positivity
  · apply Eventually.of_forall
    intro z
    rw [show J z^4=(J z^2)^2 by ring]
    apply pow_le_pow_left₀ (sq_nonneg _) _ 2
    have hh := walkRewardSum_sq_le_envelope (fun ω c=>(r ω c)^2) ω T z
    have he : (fun η=>∑ c : Choice,((r η c)^2)^2)=f := by
      funext η; unfold f; apply Finset.sum_congr rfl; intro c _; ring
    rw [he] at hh
    exact hh

theorem lintegral_annealed_squaredJumpSum_pow_four_le (r : Environment dfix→Choice→ℝ)
    (hm : ∀ c,Measurable (fun ω=>r ω c)) (T : ℝ≥0) (hT : 1≤(T:ℝ)) :
    (∫⁻ q : Environment dfix×WalkSpace,ENNReal.ofReal
        ((walkRewardSum (fun x c=>(r (translate x q.1) c)^2) T q.2)^4) ∂annealedLaw dfix 0)≤
      ENNReal.ofReal (24*Real.exp 7*(T:ℝ)^4)*
        ∫⁻ ω,ENNReal.ofReal ((∑ c : Choice,(r ω c)^4)^2) ∂environmentLaw dfix := by
  refine (lintegral_mono (g:=fun q=>ENNReal.ofReal ((stationaryPathEnvelope (fun ω=>∑ c : Choice,(r ω c)^4) T q)^2))
    fun q=>ENNReal.ofReal_le_ofReal ?_).trans ?_
  · rw [show (walkRewardSum (fun x c=>(r (translate x q.1) c)^2) T q.2)^4=
      ((walkRewardSum (fun x c=>(r (translate x q.1) c)^2) T q.2)^2)^2 by ring]
    apply pow_le_pow_left₀ (sq_nonneg _) _ 2
    have hh := walkRewardSum_sq_le_envelope (fun ω c=>(r ω c)^2) q.1 T q.2
    have he : (fun η=>∑ c : Choice,((r η c)^2)^2)=fun η=>∑ c : Choice,(r η c)^4 := by
      funext η; apply Finset.sum_congr rfl; intro c _; ring
    rw [he] at hh
    exact hh
  · simpa only [show (2*(1+1):ℕ)=4 by decide,show ((4:ℕ).factorial:ℝ)=24 by norm_num] using
      lintegral_stationaryPathEnvelope_pow_le (fun ω=>∑ c : Choice,(r ω c)^4)
        (fun ω=>Finset.sum_nonneg fun _ _=>by positivity) (Finset.measurable_sum _ fun c _=>(hm c).pow_const 4) hT 1


/-- The annealed maximal eighth moment of the actual compensated reward,
with no boundedness condition on the observable. -/
theorem lintegral_annealed_rewardRunningSquare_pow_four_le (r : Environment dfix→Choice→ℝ)
    (hm : ∀ c,Measurable (fun ω=>r ω c)) (hI : ∀ c,MemLp (fun ω=>r ω c) 8 (environmentLaw dfix))
    (T : ℝ≥0) (hT : 1≤(T:ℝ)) :
    (∫⁻ q : Environment dfix×WalkSpace,
        (rewardRunningSquare q.1 (fun x c=>r (translate x q.1) c) T q.2)^4 ∂annealedLaw dfix 0)≤
      ENNReal.ofReal (8*(168:ℝ)^4*Real.exp 7*(T:ℝ)^4)*
        ∫⁻ ω,ENNReal.ofReal ((∑ c : Choice,(r ω c)^4)^2) ∂environmentLaw dfix := by
  let A (q : Environment dfix×WalkSpace) := (rewardRunningSquare q.1 (fun x c=>r (translate x q.1) c) T q.2)^4
  let J (q : Environment dfix×WalkSpace) := ENNReal.ofReal
    ((walkRewardSum (fun x c=>(r (translate x q.1) c)^2) T q.2)^4)
  let C : ℝ := 8*((168:ℝ)^4/24)
  have hA : Measurable A := (measurable_annealed_rewardRunningSquare r hm T).pow_const 4
  have hJ : Measurable J := ((measurable_annealed_rewardSum (fun ω c=>(r ω c)^2) (fun c=>(hm c).pow_const 2) T).pow_const 4).ennreal_ofReal
  have hM := ae_martingale_stationaryReward_square r hm (fun c=>(hI c).mono_exponent (by norm_num))
  have hV := ae_memLp_rewardVariationBound_eight r hm hI T hT
  have hJint := ae_integrable_squaredJumpSum_pow_four r hm hI T hT
  have hmain : (∫⁻ q,A q ∂annealedLaw dfix 0)≤ENNReal.ofReal C*∫⁻ q,J q ∂annealedLaw dfix 0 := by
    rw [←lintegral_const_mul _ hJ,lintegral_annealedLaw 0 A hA,
      lintegral_annealedLaw 0 (fun q=>ENNReal.ofReal C*J q) (measurable_const.mul hJ)]
    apply lintegral_mono_ae
    filter_upwards [hM,hV,hJint] with ω hMω hVω hJω
    rw [lintegral_const_mul' (ENNReal.ofReal C) (fun z=>J (ω,z)) ENNReal.ofReal_ne_top]
    have h := lintegral_rewardRunningSquare_pow_four_le ω (fun x c=>r (translate x ω) c) T hMω.1 hVω
    rw [ENNReal.ofReal_mul (show 0≤C by positivity),
      ofReal_integral_eq_lintegral_ofReal hJω (Eventually.of_forall fun z=>by positivity)] at h
    exact h
  have hcount := lintegral_annealed_squaredJumpSum_pow_four_le r hm T hT
  change (∫⁻ q,A q ∂annealedLaw dfix 0)≤_
  refine hmain.trans ?_
  calc
    _ ≤ ENNReal.ofReal C*(ENNReal.ofReal (24*Real.exp 7*(T:ℝ)^4)*
      ∫⁻ ω,ENNReal.ofReal ((∑ c : Choice,(r ω c)^4)^2) ∂environmentLaw dfix) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by
      rw [←mul_assoc,←ENNReal.ofReal_mul (show 0≤C by positivity),show C*(24*Real.exp 7*(T:ℝ)^4)=8*(168:ℝ)^4*Real.exp 7*(T:ℝ)^4 by unfold C; ring]

end OrientedLines
