module
public import OrientedLines.Model.CompletedPathProcess
public import OrientedLines.Model.DiscreteGradient

/-! # Forward and backward compensated currents -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal
namespace OrientedLines

variable {dfix : ℕ}

theorem currentPathSum_translate (V : Axis → Lattice → ℝ) (y x : Lattice)
    (cs : List Choice) :
    currentPathSum (fun i z => V i (z+y)) x cs=currentPathSum V (x+y) cs := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    simp only [currentPathSum,ih]
    rw [show x+spatialJump c+y=x+y+spatialJump c by abel]
    congr 1
    unfold currentReward
    split <;> congr 2
    abel_nf

theorem currentPathSum_prefix (V : Axis → Lattice → ℝ) (C : ℕ → Choice) (n : ℕ) :
    currentPathSum V 0 (pathPrefix C n) =
      ∑ k ∈ range n,currentReward V (walkState 0 C k) (C k) := by
  induction n with
  | zero => simp [currentPathSum,pathPrefix]
  | succ n ih =>
    rw [pathPrefix_succ,currentPathSum_append,ih,pathEnd_prefix,Finset.sum_range_succ]
    simp [currentPathSum]

theorem walkRewardSum_current (V : Axis → Lattice → ℝ) (t : ℝ≥0) (z : WalkSpace) :
    walkRewardSum (currentReward V) t z =
      currentPathSum V 0 (pathPrefix z.2 ((realizedJumpClock z.1).count t)) :=
  (currentPathSum_prefix _ _ _).symm

theorem backward_current_sum (S : ℝ≥0) (z : WalkSpace) (hg : GoodGaps z.1)
    (hno : ∀ k,(realizedJumpClock z.1).jumpTime k≠S)
    (V : Axis → Lattice → ℝ) (t : ℝ≥0) (ht : t≤S)
    (hnt : ∀ k,(realizedJumpClock z.1).jumpTime k≠t) :
    let y := continuousPath 0 z S
    let w := reversedWalk S z
    let V' := fun i x => V i (x+y)
    walkRewardSum (currentReward V') S w-walkRewardSum (currentReward V') (S-t) w =
      -walkRewardSum (currentReward V) t z := by
  dsimp only
  let y := continuousPath 0 z S
  let w := reversedWalk S z
  let c := realizedJumpClock z.1
  let cs := pathPrefix z.2 (c.count S)
  let m := c.count t
  have hm : m≤c.count S := c.monotone_count ht
  have h0 : ∀ k, c.jumpTime k≠0 := fun k => (c.first_pos.trans_le
    (c.strictMono.monotone (Nat.zero_le k))).ne'
  have hfull := reversedWalk_prefix_of_no_jump S z hg hno (t:=0) le_rfl S.coe_nonneg h0
  have hzero : c.count 0=0 := (c.count_eq_zero_iff _).2 c.first_pos
  have hfull' : pathPrefix w.2 ((realizedJumpClock w.1).count S)=cs.reverse.map flipChoice := by
    change pathPrefix w.2 ((realizedJumpClock w.1).count (S-0))=(cs.drop (c.count 0)).reverse.map flipChoice at hfull
    simpa only [sub_zero,hzero,List.drop_zero] using hfull
  have hpart := reversedWalk_prefix_of_no_jump S z hg hno t.coe_nonneg ht hnt
  have hpart' : pathPrefix w.2 ((realizedJumpClock w.1).count (S-t:ℝ≥0)) =
      (cs.drop m).reverse.map flipChoice := by
    rw [NNReal.coe_sub ht]
    exact hpart
  simp only [walkRewardSum_current,currentPathSum_translate,zero_add]
  change currentPathSum V y (pathPrefix w.2 ((realizedJumpClock w.1).count S)) -
      currentPathSum V y (pathPrefix w.2 ((realizedJumpClock w.1).count (S-t:ℝ≥0))) =
      -currentPathSum V 0 (pathPrefix z.2 m)
  rw [hfull',hpart']
  have hy : y=pathEnd 0 cs := by
    change walkState 0 z.2 (c.count S)=pathEnd 0 (pathPrefix z.2 (c.count S))
    rw [pathEnd_prefix]
  have hy' : y=pathEnd (pathEnd 0 (cs.take m)) (cs.drop m) := by
    rw [← pathEnd_append,List.take_append_drop,hy]
  have h1 := currentPathSum_reversed V 0 cs
  have h2 := currentPathSum_reversed V (pathEnd 0 (cs.take m)) (cs.drop m)
  rw [← hy] at h1
  rw [← hy'] at h2
  have h3 := currentPathSum_append V 0 (cs.take m) (cs.drop m)
  rw [List.take_append_drop,pathPrefix_take z.2 hm] at h3
  rw [h1,h2]
  rw [show cs.take m=pathPrefix z.2 m from pathPrefix_take z.2 hm]
  linarith

theorem rewardRate_current_translate (ω : Environment dfix) (V : Axis → Lattice → ℝ)
    (y x : Lattice) :
    rewardRate (translate y ω) (currentReward (fun i z => V i (z+y))) x =
      rewardRate ω (currentReward V) (x+y) := by
  unfold rewardRate
  apply Finset.sum_congr rfl
  intro c hc
  rw [jumpRate_translate,add_comm y x]
  congr 1
  unfold currentReward
  split <;> congr 2
  abel_nf

/-- Forward-backward decomposition at every time with no jump, for the
original continuous-time walk and the path obtained by its exact reversal. -/
theorem current_forward_backward (S : ℝ≥0) (ω : Environment dfix) (z : WalkSpace)
    (hg : GoodGaps z.1) (hno : ∀ k,(realizedJumpClock z.1).jumpTime k≠S)
    (V : Axis → Lattice → ℝ) (t : ℝ≥0) (ht : t≤S)
    (hnt : ∀ k,(realizedJumpClock z.1).jumpTime k≠t) :
    let y := continuousPath 0 z S
    let w := reversedWalk S z
    let V' := fun i x => V i (x+y)
    let M := compensatedReward ω (currentReward V)
    let M' := compensatedReward (translate y (reverse ω)) (currentReward V')
    (-walkOccupation (fun x => ∑ i : Axis,(V i x-V i (x-unitVec i))) t z) =
      M t z + M' S w - M' (S-t) w := by
  dsimp only
  let y := continuousPath 0 z S
  let w := reversedWalk S z
  let V' := fun i x => V i (x+y)
  let f := rewardRate ω (currentReward V)
  let g := rewardRate (reverse ω) (currentReward V)
  let g' := rewardRate (translate y (reverse ω)) (currentReward V')
  have hi := integral_reversedWalk S z hg hno g t ht
  have hg' (x : Lattice) : g' x=g (x+y) := rewardRate_current_translate _ _ _ _
  have hsum : walkOccupation g' S w-walkOccupation g' (S-t) w =
      walkOccupation g t z := by
    unfold walkOccupation
    have h := intervalIntegral.integral_add_adjacent_intervals
      ((realizedJumpClock w.1).intervalIntegrable_subordinate
        (fun n => g' (walkState 0 w.2 n)) 0 ((S-t:ℝ≥0):ℝ))
      ((realizedJumpClock w.1).intervalIntegrable_subordinate
        (fun n => g' (walkState 0 w.2 n)) ((S-t:ℝ≥0):ℝ) S)
    change (∫ s in (0:ℝ)..((S-t:ℝ≥0):ℝ),g' (continuousPath 0 w s))+
      (∫ s in ((S-t:ℝ≥0):ℝ)..(S:ℝ),g' (continuousPath 0 w s)) =
      ∫ s in (0:ℝ)..(S:ℝ),g' (continuousPath 0 w s) at h
    have he : (∫ s in ((S-t:ℝ≥0):ℝ)..(S:ℝ),g' (continuousPath 0 w s)) =
        walkOccupation g t z := by
      rw [NNReal.coe_sub ht]
      simpa only [hg'] using hi
    rw [he] at h
    change _ = ∫ s in (0:ℝ)..(t:ℝ),g (continuousPath 0 z s)
    unfold walkOccupation at h
    linarith
  have hD : walkOccupation f t z+walkOccupation g t z =
      walkOccupation (fun x => ∑ i : Axis,(V i x-V i (x-unitVec i))) t z := by
    unfold walkOccupation
    simp only [continuousPath]
    rw [← intervalIntegral.integral_add
      ((realizedJumpClock z.1).intervalIntegrable_subordinate (fun n => f (walkState 0 z.2 n)) 0 t)
      ((realizedJumpClock z.1).intervalIntegrable_subordinate (fun n => g (walkState 0 z.2 n)) 0 t)]
    apply intervalIntegral.integral_congr
    intro s hs
    exact currentDrift_add_reverse ω V _
  have hJ := backward_current_sum S z hg hno V t ht hnt
  change walkRewardSum (currentReward V') S w-walkRewardSum (currentReward V') (S-t) w =
    -walkRewardSum (currentReward V) t z at hJ
  unfold compensatedReward
  change -walkOccupation _ t z =
    walkRewardSum (currentReward V) t z-walkOccupation f t z+
      (walkRewardSum (currentReward V') S w-walkOccupation g' S w)-
      (walkRewardSum (currentReward V') (S-t) w-walkOccupation g' (S-t) w)
  linarith

/-- The squared running maximum of the occupation integral. -/
noncomputable def occupationRunningSquare (f : Lattice → ℝ) (S : ℝ≥0) (z : WalkSpace) : ℝ≥0∞ :=
  ⨆ t : Set.Iic S,ENNReal.ofReal ((walkOccupation f t.val z)^2)

theorem occupationRunningSquare_eq_rat (f : Lattice → ℝ) (S : ℝ≥0) (z : WalkSpace) :
    occupationRunningSquare f S z =
      ⨆ q : ℚ, ENNReal.ofReal ((walkOccupation f (min S (q:ℝ).toNNReal) z)^2) := by
  let A := fun u : ℝ≥0 => ENNReal.ofReal ((walkOccupation f u z)^2)
  let B := ⨆ q : ℚ,A (min S (q:ℝ).toNNReal)
  apply le_antisymm
  · apply iSup_le
    intro t
    have hA : Continuous A := ENNReal.continuous_ofReal.comp ((continuous_walkOccupation f z).pow 2)
    have hclosed : IsClosed {x : ℝ | A (min S x.toNNReal)≤B} :=
      isClosed_le (hA.comp (continuous_const.min continuous_real_toNNReal)) continuous_const
    have ht : A (min S (t.val:ℝ).toNNReal)≤B :=
      (Rat.denseRange_cast (𝕜:=ℝ)).induction_on (t.val:ℝ) hclosed
      (fun q => le_iSup (fun q : ℚ => A (min S (q:ℝ).toNNReal)) q)
    change A (min S (t.val:ℝ).toNNReal)≤B at ht
    have hts : t.val≤S := t.property
    simpa [min_eq_right hts,A,B] using ht
  · apply iSup_le
    intro q
    exact le_iSup (fun t : Set.Iic S => A t.val)
      ⟨min S (q:ℝ).toNNReal,Set.mem_Iic.mpr (min_le_left _ _)⟩

theorem ae_no_fixed_jump_annealed (S : ℝ) :
    ∀ᵐ q : Environment dfix × WalkSpace ∂annealedLaw dfix 0,
      ∀ k, (realizedJumpClock q.2.1).jumpTime k≠S := by
  unfold annealedLaw
  rw [Measure.ae_compProd_iff]
  · filter_upwards with ω
    rw [quenchedKernel_apply]
    exact (MeasurePreserving.quasiMeasurePreserving
      (show MeasurePreserving Prod.fst (quenchedLaw ω 0) gapLaw from
        ⟨measurable_fst,map_fst_quenchedLaw ω 0⟩)).ae (ae_no_fixed_jump S)
  · have hset : {q : Environment dfix × WalkSpace | ∀ k,
        (realizedJumpClock q.2.1).jumpTime k≠S} =
        ⋂ k : ℕ,{q | (realizedJumpClock q.2.1).jumpTime k≠S} := by
      ext q; simp
    rw [hset]
    exact MeasurableSet.iInter fun k =>
      (measurableSet_eq_fun ((measurable_jumpTime k).comp
        (measurable_fst.comp measurable_snd)) measurable_const).compl

/-- Pathwise squared maximum bound from the two compensated currents.
The occupation integral is continuous, so it suffices to use the
forward-backward identity at rational times that are not jump times. -/
theorem occupationRunningSquare_current_le (S : ℝ≥0) (ω : Environment dfix) (z : WalkSpace)
    (hg : GoodGaps z.1) (hno : ∀ k,(realizedJumpClock z.1).jumpTime k≠S)
    (hqt : ∀ q : ℚ,∀ k,(realizedJumpClock z.1).jumpTime k≠(min S (q:ℝ).toNNReal:ℝ))
    (V : Axis → Lattice → ℝ) :
    let y := continuousPath 0 z S
    let w := reversedWalk S z
    let V' := fun i x => V i (x+y)
    occupationRunningSquare (fun x => ∑ i : Axis,(V i x-V i (x-unitVec i))) S z ≤
      3*rewardRunningSquare ω (currentReward V) S z+
      6*rewardRunningSquare (translate y (reverse ω)) (currentReward V') S w := by
  dsimp only
  let y := continuousPath 0 z S
  let w := reversedWalk S z
  let V' := fun i x => V i (x+y)
  let A := rewardRunningSquare ω (currentReward V) S z
  let B := rewardRunningSquare (translate y (reverse ω)) (currentReward V') S w
  rw [occupationRunningSquare_eq_rat]
  apply iSup_le
  intro q
  let t := min S (q:ℝ).toNNReal
  have ht : t≤S := min_le_left _ _
  let a := compensatedReward ω (currentReward V) t z
  let b := compensatedReward (translate y (reverse ω)) (currentReward V') S w
  let c := compensatedReward (translate y (reverse ω)) (currentReward V') (S-t) w
  have h := current_forward_backward S ω z hg hno V t ht (hqt q)
  change -walkOccupation _ t z = a+b-c at h
  have hs : (walkOccupation (fun x => ∑ i : Axis,(V i x-V i (x-unitVec i))) t z)^2 ≤
      3*a^2+3*b^2+3*c^2 := by
    rw [← neg_sq (walkOccupation _ t z),h]
    nlinarith [sq_nonneg (a-b),sq_nonneg (a+c),sq_nonneg (b+c)]
  have ha : ENNReal.ofReal (a^2)≤A :=
    le_iSup (fun u : Set.Iic S => ENNReal.ofReal ((compensatedReward ω (currentReward V) u.val z)^2)) ⟨t,Set.mem_Iic.mpr ht⟩
  have hb : ENNReal.ofReal (b^2)≤B :=
    le_iSup (fun u : Set.Iic S => ENNReal.ofReal ((compensatedReward (translate y (reverse ω)) (currentReward V') u.val w)^2)) ⟨S,Set.mem_Iic.mpr le_rfl⟩
  have hc : ENNReal.ofReal (c^2)≤B :=
    le_iSup (fun u : Set.Iic S => ENNReal.ofReal ((compensatedReward (translate y (reverse ω)) (currentReward V') u.val w)^2)) ⟨S-t,Set.mem_Iic.mpr tsub_le_self⟩
  refine (ENNReal.ofReal_le_ofReal hs).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by norm_num)]
  simp only [ENNReal.ofReal_ofNat]
  change _≤3*A+6*B
  calc
    _≤3*A+3*B+3*B := by gcongr
    _=3*A+6*B := by ring

/-- The manuscript's (curmax), with an explicit universal constant,
for every square-integrable stationary current in the original model. -/
theorem lintegral_currentDivergenceRunningSquare_le (V : Axis → Environment dfix → ℝ)
    (hV : ∀ i,Measurable (V i)) (hI : ∀ i,MemLp (V i) 2 (environmentLaw dfix))
    (S : ℝ≥0) :
    (∫⁻ q : Environment dfix × WalkSpace,
      occupationRunningSquare (fun x => ∑ i : Axis, adjGradient i (V i) (translate x q.1))
        S q.2 ∂annealedLaw dfix 0) ≤
      72*(S:ℝ≥0∞)*∑ i : Axis,∫⁻ ω,ENNReal.ofReal ((V i ω)^2) ∂environmentLaw dfix := by
  let A := fun q : Environment dfix × WalkSpace =>
    rewardRunningSquare q.1 (currentReward (fun i x => V i (translate x q.1))) S q.2
  let B := fun q : Environment dfix × WalkSpace =>
    rewardRunningSquare (translate (continuousPath 0 q.2 S) (reverse q.1))
      (currentReward (fun i x => V i (translate (x+continuousPath 0 q.2 S) q.1)))
      S (reversedWalk S q.2)
  let W := fun i (ω : Environment dfix) => V i (reverse ω)
  have hW i : Measurable (W i) := (hV i).comp measurable_reverse
  have hWI i : MemLp (W i) 2 (environmentLaw dfix) :=
    (hI i).comp_measurePreserving measurePreserving_reverse
  have hA : Measurable A := by
    have h := measurable_annealed_rewardRunningSquare (stationaryCurrentReward V)
      (measurable_stationaryCurrentReward V hV) S
    convert h using 1
    funext q
    simp_rw [stationaryCurrentReward_translate]
    rfl
  have hB : (∫⁻ q,B q ∂annealedLaw dfix 0) =
      ∫⁻ q : Environment dfix × WalkSpace,
        rewardRunningSquare q.1 (currentReward (fun i x => W i (translate x q.1))) S q.2
        ∂annealedLaw dfix 0 := by
    have h := lintegral_reversed_rewardRunningSquare (stationaryCurrentReward W)
      (measurable_stationaryCurrentReward W hW) S
    simp_rw [stationaryCurrentReward_translate] at h
    rw [← h]
    apply lintegral_congr
    intro q
    unfold B
    have hr : reverse (translate (continuousPath 0 q.2 S) q.1) =
        translate (continuousPath 0 q.2 S) (reverse q.1) := rfl
    rw [hr]
    congr 2
    funext i x
    change V i _ = V i (reverse (translate x (reverse (translate (continuousPath 0 q.2 S) q.1))))
    congr 1
    have he : reverse (translate x (reverse (translate (continuousPath 0 q.2 S) q.1))) =
        translate x (reverse (reverse (translate (continuousPath 0 q.2 S) q.1))) := rfl
    rw [he,reverse_reverse,translate_translate]
  have ha := lintegral_annealed_currentRunningSquare_le V hV hI S
  have hb := lintegral_annealed_currentRunningSquare_le W hW hWI S
  rw [← hB] at hb
  have hsq (i : Axis) : (∫⁻ ω,ENNReal.ofReal ((W i ω)^2) ∂environmentLaw dfix) =
      ∫⁻ ω,ENNReal.ofReal ((V i ω)^2) ∂environmentLaw dfix :=
    measurePreserving_reverse.lintegral_comp (ENNReal.measurable_ofReal.comp ((hV i).pow_const 2))
  simp_rw [hsq] at hb
  have hq : ∀ᵐ q : Environment dfix × WalkSpace ∂annealedLaw dfix 0,
      ∀ a : ℚ,∀ k,(realizedJumpClock q.2.1).jumpTime k≠(min S (a:ℝ).toNNReal:ℝ) :=
    ae_all_iff.2 fun a => ae_no_fixed_jump_annealed (min S (a:ℝ).toNNReal:ℝ)
  have hpoint : ∀ᵐ q : Environment dfix × WalkSpace ∂annealedLaw dfix 0,
      occupationRunningSquare (fun x => ∑ i : Axis,adjGradient i (V i) (translate x q.1)) S q.2 ≤
        3*A q+6*B q := by
    filter_upwards [ae_good_annealed dfix 0,ae_no_fixed_jump_annealed (dfix:=dfix) S,hq] with q hg hno hqt
    let U := fun i x => V i (translate x q.1)
    have he (x : Lattice) : (∑ i : Axis,adjGradient i (V i) (translate x q.1)) =
        -(∑ i : Axis,(U i x-U i (x-unitVec i))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp [adjGradient,U,translate_translate,show -unitVec i+x=x-unitVec i by abel]
    simp only [he,occupationRunningSquare,walkOccupation]
    simp_rw [intervalIntegral.integral_neg,neg_sq]
    exact occupationRunningSquare_current_le S q.1 q.2 hg hno hqt U
  calc
    _ ≤ ∫⁻ q,3*A q+6*B q ∂annealedLaw dfix 0 := lintegral_mono_ae hpoint
    _ = 3*(∫⁻ q,A q ∂annealedLaw dfix 0)+6*(∫⁻ q,B q ∂annealedLaw dfix 0) := by
      rw [lintegral_add_left (f:=fun q => (3:ℝ≥0∞)*A q) (measurable_const.mul hA),
        lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 3*(8*(S:ℝ≥0∞)*∑ i : Axis,∫⁻ ω,ENNReal.ofReal ((V i ω)^2) ∂environmentLaw dfix)+
        6*(8*(S:ℝ≥0∞)*∑ i : Axis,∫⁻ ω,ENNReal.ofReal ((V i ω)^2) ∂environmentLaw dfix) := by
      gcongr
    _ = _ := by ring

end OrientedLines
