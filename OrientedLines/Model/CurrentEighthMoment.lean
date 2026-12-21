module
public import OrientedLines.Model.StationaryRewardPower
public import OrientedLines.Model.CurrentForwardBackward

/-! # Eighth moments for stationary currents -/
@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped ENNReal NNReal
namespace OrientedLines
variable {dfix : ℕ}

theorem ennreal_add_pow_four_le (a b : ℝ≥0∞) : (a+b)^4≤16*(a^4+b^4) := by
  rcases le_total a b with h|h
  · calc
      _ ≤ (b+b)^4 := by gcongr
      _ =16*b^4 := by ring
      _ ≤ _ := by gcongr; exact le_add_left le_rfl
  · calc
      _ ≤ (a+a)^4 := by gcongr
      _ =16*a^4 := by ring
      _ ≤ _ := by gcongr; exact le_add_right le_rfl

private theorem memLp_stationaryCurrentReward_eight (V : Axis→Environment dfix→ℝ)
    (hI : ∀ i,MemLp (V i) 8 (environmentLaw dfix)) (c : Choice) :
    MemLp (fun ω=>stationaryCurrentReward V ω c) 8 (environmentLaw dfix) := by
  unfold stationaryCurrentReward currentReward
  by_cases h : c.2
  · simpa only [h,if_true,translate_zero] using hI c.1
  · simp only [h,zero_sub]
    exact ((hI c.1).comp_measurePreserving (measurePreserving_translate (-unitVec c.1))).neg

private theorem lintegral_stationaryCurrentReward_pow_eight (V : Axis→Environment dfix→ℝ)
    (hV : ∀ i,Measurable (V i)) (c : Choice) :
    (∫⁻ ω,ENNReal.ofReal ((stationaryCurrentReward V ω c)^8) ∂environmentLaw dfix)=
      ∫⁻ ω,ENNReal.ofReal ((V c.1 ω)^8) ∂environmentLaw dfix := by
  unfold stationaryCurrentReward currentReward
  by_cases h : c.2
  · simp [h,translate_zero]
  · simp only [h,Bool.false_eq_true,if_false,zero_sub,show ∀ x : ℝ,(-x)^8=x^8 by intro x; ring]
    exact (measurePreserving_translate (-unitVec c.1)).lintegral_comp ((hV c.1).pow_const 8).ennreal_ofReal

private theorem lintegral_annealed_currentRunningSquare_pow_four_le
    (V : Axis→Environment dfix→ℝ) (hV : ∀ i,Measurable (V i))
    (hI : ∀ i,MemLp (V i) 8 (environmentLaw dfix)) (K : ℝ≥0∞)
    (hK : ∀ i,(∫⁻ ω,ENNReal.ofReal ((V i ω)^8) ∂environmentLaw dfix)≤K)
    (S : ℝ≥0) (hS : 1≤(S:ℝ)) :
    (∫⁻ q : Environment dfix×WalkSpace,
      (rewardRunningSquare q.1 (currentReward (fun i x=>V i (translate x q.1))) S q.2)^4 ∂annealedLaw dfix 0)≤
      ENNReal.ofReal (8*(168:ℝ)^4*Real.exp 7*(S:ℝ)^4)*36*K := by
  let r := stationaryCurrentReward V
  have h := lintegral_annealed_rewardRunningSquare_pow_four_le r
    (measurable_stationaryCurrentReward V hV) (memLp_stationaryCurrentReward_eight V hI) S hS
  simp_rw [show ∀ η x c,r (translate x η) c=currentReward (fun i y=>V i (translate y η)) x c from
    fun η x c=>stationaryCurrentReward_translate V η x c] at h
  refine h.trans ?_
  rw [show ENNReal.ofReal (8*(168:ℝ)^4*Real.exp 7*(S:ℝ)^4)*36*K=
      ENNReal.ofReal (8*(168:ℝ)^4*Real.exp 7*(S:ℝ)^4)*(36*K) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpoint (ω : Environment dfix) :
      (∑ c : Choice,(r ω c)^4)^2≤6*∑ c : Choice,(r ω c)^8 := by
    have hh := pow_sum_le_card_mul_sum_pow (s:=Finset.univ)
      (f:=fun c : Choice=>(r ω c)^4) (fun _ _=>by positivity) 1
    simpa only [Finset.card_univ,show Fintype.card Choice=6 by decide,Nat.cast_ofNat,pow_one,
      show ∀ x : ℝ,(x^4)^2=x^8 by intro x; ring] using hh
  calc
    _ ≤ ∫⁻ ω,ENNReal.ofReal (6*∑ c : Choice,(r ω c)^8) ∂environmentLaw dfix :=
      lintegral_mono fun ω=>ENNReal.ofReal_le_ofReal (hpoint ω)
    _ = 6*∑ c : Choice,∫⁻ ω,ENNReal.ofReal ((r ω c)^8) ∂environmentLaw dfix := by
      have he (ω : Environment dfix) : ENNReal.ofReal (6*∑ c : Choice,(r ω c)^8)=
          6*∑ c : Choice,ENNReal.ofReal ((r ω c)^8) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤6),ENNReal.ofReal_ofNat,ENNReal.ofReal_sum_of_nonneg (fun c _=>by positivity)]
      simp_rw [he]
      rw [lintegral_const_mul' _ _ (by norm_num),lintegral_finsetSum]
      exact fun c _=>((measurable_stationaryCurrentReward V hV c).pow_const 8).ennreal_ofReal
    _ ≤ 6*(∑ _c : Choice,K) := by
      gcongr with c hc
      exact (lintegral_stationaryCurrentReward_pow_eight V hV c).trans_le (hK c.1)
    _ = _ := by simp [show Fintype.card Choice=6 by decide,nsmul_eq_mul]; ring

theorem lintegral_currentDivergenceRunningSquare_pow_four_le
    (V : Axis→Environment dfix→ℝ) (hV : ∀ i,Measurable (V i))
    (hI : ∀ i,MemLp (V i) 8 (environmentLaw dfix)) (K : ℝ≥0∞)
    (hK : ∀ i,(∫⁻ ω,ENNReal.ofReal ((V i ω)^8) ∂environmentLaw dfix)≤K)
    (S : ℝ≥0) (hS : 1≤(S:ℝ)) :
    (∫⁻ q : Environment dfix×WalkSpace,
      (occupationRunningSquare (fun x=>∑ i : Axis,adjGradient i (V i) (translate x q.1)) S q.2)^4
        ∂annealedLaw dfix 0)≤
      16*(3^4+6^4)*ENNReal.ofReal (8*(168:ℝ)^4*Real.exp 7*(S:ℝ)^4)*36*K := by
  let A := fun q : Environment dfix×WalkSpace=>
    rewardRunningSquare q.1 (currentReward (fun i x=>V i (translate x q.1))) S q.2
  let B := fun q : Environment dfix×WalkSpace=>
    rewardRunningSquare (translate (continuousPath 0 q.2 S) (reverse q.1))
      (currentReward (fun i x=>V i (translate (x+continuousPath 0 q.2 S) q.1))) S (reversedWalk S q.2)
  let W := fun i (ω : Environment dfix)=>V i (reverse ω)
  have hW i : Measurable (W i) := (hV i).comp measurable_reverse
  have hWI i : MemLp (W i) 8 (environmentLaw dfix) := (hI i).comp_measurePreserving measurePreserving_reverse
  have hWK i : (∫⁻ ω,ENNReal.ofReal ((W i ω)^8) ∂environmentLaw dfix)≤K :=
    (measurePreserving_reverse.lintegral_comp ((hV i).pow_const 8).ennreal_ofReal).trans_le (hK i)
  have hA : Measurable A := by
    have h := measurable_annealed_rewardRunningSquare (stationaryCurrentReward V)
      (measurable_stationaryCurrentReward V hV) S
    convert h using 1
    funext q
    simp_rw [stationaryCurrentReward_translate]
    rfl
  have hB : (∫⁻ q,(B q)^4 ∂annealedLaw dfix 0)=
      ∫⁻ q : Environment dfix×WalkSpace,
        (rewardRunningSquare q.1 (currentReward (fun i x=>W i (translate x q.1))) S q.2)^4
        ∂annealedLaw dfix 0 := by
    let r := stationaryCurrentReward W
    let F : Environment dfix×WalkSpace→ℝ≥0∞ := fun q=> (rewardRunningSquare q.1
      (fun x c=>r (translate x q.1) c) S q.2)^4
    have hm := (measurable_annealed_rewardRunningSquare r (measurable_stationaryCurrentReward W hW) S).pow_const 4
    have hfinite (ω : Environment dfix) (z : WalkSpace) (hg : GoodGaps z.1)
        (N : ℕ) (hN : (realizedJumpClock z.1).count S=N) : F (ω,completeWalk S (gapPrefix N z.1) (pathPrefix z.2 N))=F (ω,z) := by
      unfold F
      rw [completeWalk_rewardRunningSquare S z hg N hN ω _]
    have h := lintegral_reversedWalk S F hm hfinite
    unfold F r at h
    simp_rw [stationaryCurrentReward_translate] at h
    rw [←h]
    apply lintegral_congr
    intro q
    unfold B
    have hr : reverse (translate (continuousPath 0 q.2 S) q.1)=
        translate (continuousPath 0 q.2 S) (reverse q.1) := rfl
    rw [hr]
    congr 3
    funext i x
    change V i _=V i (reverse (translate x (reverse (translate (continuousPath 0 q.2 S) q.1))))
    congr 1
    have he : reverse (translate x (reverse (translate (continuousPath 0 q.2 S) q.1)))=
        translate x (reverse (reverse (translate (continuousPath 0 q.2 S) q.1))) := rfl
    rw [he,reverse_reverse,translate_translate]
  have ha := lintegral_annealed_currentRunningSquare_pow_four_le V hV hI K hK S hS
  have hb := lintegral_annealed_currentRunningSquare_pow_four_le W hW hWI K hWK S hS
  rw [←hB] at hb
  have hq : ∀ᵐ q : Environment dfix×WalkSpace ∂annealedLaw dfix 0,
      ∀ a : ℚ,∀ k,(realizedJumpClock q.2.1).jumpTime k≠(min S (a:ℝ).toNNReal:ℝ) :=
    ae_all_iff.2 fun a=>ae_no_fixed_jump_annealed (min S (a:ℝ).toNNReal:ℝ)
  have hpoint : ∀ᵐ q : Environment dfix×WalkSpace ∂annealedLaw dfix 0,
      (occupationRunningSquare (fun x=>∑ i : Axis,adjGradient i (V i) (translate x q.1)) S q.2)^4≤
        16*(3^4*(A q)^4+6^4*(B q)^4) := by
    filter_upwards [ae_good_annealed dfix 0,ae_no_fixed_jump_annealed (dfix:=dfix) S,hq] with q hg hno hqt
    let U := fun i x=>V i (translate x q.1)
    have he (x : Lattice) : (∑ i : Axis,adjGradient i (V i) (translate x q.1))=
        -(∑ i : Axis,(U i x-U i (x-unitVec i))) := by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp [adjGradient,U,translate_translate,show -unitVec i+x=x-unitVec i by abel]
    simp only [he,occupationRunningSquare,walkOccupation]
    simp_rw [intervalIntegral.integral_neg,neg_sq]
    have h := occupationRunningSquare_current_le S q.1 q.2 hg hno hqt U
    have h' : (occupationRunningSquare (fun x=>∑ i : Axis,(U i x-U i (x-unitVec i))) S q.2)^4≤
        (3*A q+6*B q)^4 := by exact pow_le_pow_left' h 4
    exact h'.trans (by simpa only [mul_pow] using ennreal_add_pow_four_le (3*A q) (6*B q))
  let C := ENNReal.ofReal (8*(168:ℝ)^4*Real.exp 7*(S:ℝ)^4)*36*K
  calc
    _ ≤ ∫⁻ q,16*(3^4*(A q)^4+6^4*(B q)^4) ∂annealedLaw dfix 0 := lintegral_mono_ae hpoint
    _ = 16*(3^4*(∫⁻ q,(A q)^4 ∂annealedLaw dfix 0)+6^4*∫⁻ q,(B q)^4 ∂annealedLaw dfix 0) := by
      rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left (f:=fun q=>(3:ℝ≥0∞)^4*(A q)^4)
        (measurable_const.mul (hA.pow_const 4)),lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 16*(3^4*C+6^4*C) := by gcongr
    _ = _ := by unfold C; ring

end OrientedLines
