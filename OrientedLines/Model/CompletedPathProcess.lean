module
public import OrientedLines.Model.CompletedPathLaw
public import OrientedLines.Model.RewardMaximal

/-! # Recovering an observed trajectory from the completed path -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped NNReal ENNReal

namespace OrientedLines
variable {dfix : ℕ}

/-- Complete the finite list of choices and holding times by arbitrary
choices and by holding times longer than the observation horizon.
Only the completed path before the horizon will be used. -/
def completeWalk (S : ℝ≥0) {N : ℕ} (x : Fin N → ℝ) (cs : List Choice) : WalkSpace :=
  (fun k => if hk : k<N then x ⟨k,hk⟩ else (S:ℝ)+2,
   fun k => cs[k]?.getD (0,false))

theorem measurable_completeWalk (S : ℝ≥0) (N : ℕ) (cs : List Choice) :
    Measurable (fun x : Fin N → ℝ => completeWalk S x cs) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro k
    by_cases hk : k<N
    · simpa only [completeWalk,dif_pos hk] using
        (measurable_pi_apply (⟨k,hk⟩ : Fin N))
    · simp only [dif_neg hk]
      exact measurable_const
  · exact measurable_const

theorem goodGaps_completeWalk (S : ℝ≥0) {N : ℕ} (x : Fin N → ℝ) (cs : List Choice)
    (hx : ∀ i,0<x i) : GoodGaps (completeWalk S x cs).1 := by
  apply goodGaps_of_pos_of_frequently
  · intro k
    by_cases h : k<N
    · simpa only [completeWalk,dif_pos h] using hx ⟨k,h⟩
    · simp only [completeWalk,dif_neg h]
      linarith [S.coe_nonneg]
  · rw [frequently_atTop]
    intro k
    refine ⟨max k N,le_max_left _ _,?_⟩
    simp only [completeWalk,dif_neg (not_lt_of_ge (le_max_right _ _))]
    linarith [S.coe_nonneg]

theorem arrivalTime_completeWalk (S : ℝ≥0) {N : ℕ} (x : Fin N → ℝ)
    (cs : List Choice) (i : Fin N) :
    arrivalTime (completeWalk S x cs).1 i.val = finiteArrival x i := by
  rw [← finiteArrival_gapPrefix N]
  congr 1
  funext j
  simp [gapPrefix,completeWalk,j.isLt]

theorem walkState_congr_prefix (C D : ℕ → Choice) (N : ℕ)
    (h : ∀ k<N,C k=D k) (m : ℕ) (hm : m≤N) :
    walkState 0 C m=walkState 0 D m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [walkState_succ,walkState_succ,ih (by omega),h m (by omega)]

theorem completeWalk_prefix (S : ℝ≥0) {N : ℕ} (x : Fin N → ℝ)
    (C : ℕ → Choice) (k : ℕ) (hk : k<N) :
    (completeWalk S x (pathPrefix C N)).2 k=C k := by
  unfold completeWalk pathPrefix
  simp [hk]

/-- The canonical extension of the completed path has the same jump
counts, holding times and choices up to the horizon as the actual path. -/
theorem completeWalk_observation (S : ℝ≥0) (z : WalkSpace) (hg : GoodGaps z.1)
    (N : ℕ) (hN : (realizedJumpClock z.1).count S=N) :
    let w := completeWalk S (gapPrefix N z.1) (pathPrefix z.2 N)
    ∀ t : ℝ≥0, t≤S → walkObservation t w=walkObservation t z := by
  dsimp only
  let w := completeWalk S (gapPrefix N z.1) (pathPrefix z.2 N)
  have hw : GoodGaps w.1 := goodGaps_completeWalk S _ _ (fun i => hg.positive i.val)
  let c := realizedJumpClock z.1
  let d := realizedJumpClock w.1
  have hclock (k : ℕ) (hk : k<N) : d.jumpTime k=c.jumpTime k := by
    dsimp only [c,d]
    rw [realizedJumpClock_of_good _ hw,realizedJumpClock_of_good _ hg,
      goodJumpClock_jumpTime,goodJumpClock_jumpTime]
    change arrivalTime (completeWalk S (gapPrefix N z.1) (pathPrefix z.2 N)).1 k=arrivalTime z.1 k
    rw [arrivalTime_completeWalk S _ _ ⟨k,hk⟩,finiteArrival_gapPrefix]
  have hnext : (S:ℝ)<d.jumpTime N := by
    dsimp only [d]
    rw [realizedJumpClock_of_good _ hw,goodJumpClock_jumpTime,arrivalTime,Finset.sum_range_succ]
    have hpos : 0≤∑ i ∈ range N,w.1 i := Finset.sum_nonneg fun i _ => (hw.positive i).le
    have hlast : w.1 N=(S:ℝ)+2 := by simp [w,completeWalk]
    rw [hlast]
    linarith
  intro u ht
  have hu : (u:ℝ)≤S := ht
  have hc : c.count u≤N := hN ▸ c.monotone_count hu
  have hd : d.count u≤N := d.count_le_of_lt (hu.trans_lt hnext)
  have he : c.count u=d.count u := by
    by_contra! hh
    rcases lt_or_gt_of_ne hh with h|h
    · have hlt := d.jumpTime_le_of_lt_count h
      have hgt := c.lt_jumpTime_count u
      rw [hclock _ (h.trans_le hd)] at hlt
      linarith
    · have hlt := c.jumpTime_le_of_lt_count h
      have hgt := d.lt_jumpTime_count u
      rw [hclock _ (h.trans_le hc)] at hgt
      linarith
  change (d.count u,walkState 0 w.2 (d.count u))=(c.count u,walkState 0 z.2 (c.count u))
  rw [← he]
  congr 1
  exact walkState_congr_prefix w.2 z.2 N (fun k hk => completeWalk_prefix S _ _ k hk) _ hc

/-- On the observation interval, extending the completed path does not
change the compensated reward at any time. -/
theorem completeWalk_compensatedReward (S : ℝ≥0) (z : WalkSpace) (hg : GoodGaps z.1)
    (N : ℕ) (hN : (realizedJumpClock z.1).count S=N)
    (ω : Environment dfix) (r : Lattice → Choice → ℝ) :
    let w := completeWalk S (gapPrefix N z.1) (pathPrefix z.2 N)
    ∀ t : ℝ≥0,t≤S → compensatedReward ω r t w=compensatedReward ω r t z := by
  dsimp only
  let w := completeWalk S (gapPrefix N z.1) (pathPrefix z.2 N)
  have ho := completeWalk_observation S z hg N hN
  intro t ht
  have hc : (realizedJumpClock w.1).count t=(realizedJumpClock z.1).count t :=
    congrArg Prod.fst (ho t ht)
  have hcount : (realizedJumpClock z.1).count t≤N :=
    hN ▸ (realizedJumpClock z.1).monotone_count (show (t:ℝ)≤S from ht)
  have hchoices (k : ℕ) (hk : k<N) : w.2 k=z.2 k :=
    completeWalk_prefix S _ _ k hk
  unfold compensatedReward
  congr 1
  · unfold walkRewardSum
    rw [hc]
    apply Finset.sum_congr rfl
    intro k hk
    have h : k<N := (Finset.mem_range.mp hk).trans_le hcount
    rw [hchoices k h,walkState_congr_prefix w.2 z.2 N hchoices k h.le]
  · unfold walkOccupation
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.coe_nonneg] at hs
    have hst : s.toNNReal≤S := by
      exact_mod_cast (show (s.toNNReal:ℝ)≤(S:ℝ) by
        rw [Real.coe_toNNReal _ hs.1]
        exact hs.2.trans ht)
    have h := congrArg Prod.snd (ho s.toNNReal hst)
    change continuousPath 0 w (s.toNNReal:ℝ)=continuousPath 0 z (s.toNNReal:ℝ) at h
    rw [Real.coe_toNNReal _ hs.1] at h
    change rewardRate ω r (continuousPath 0 w s) = rewardRate ω r (continuousPath 0 z s)
    rw [h]

theorem completeWalk_rewardRunningSquare (S : ℝ≥0) (z : WalkSpace) (hg : GoodGaps z.1)
    (N : ℕ) (hN : (realizedJumpClock z.1).count S=N)
    (ω : Environment dfix) (r : Lattice → Choice → ℝ) :
    rewardRunningSquare ω r S (completeWalk S (gapPrefix N z.1) (pathPrefix z.2 N)) =
      rewardRunningSquare ω r S z := by
  unfold rewardRunningSquare
  congr 1
  funext t
  rw [completeWalk_compensatedReward S z hg N hN ω r t.1 t.2]

/-- The completed trajectory read in the opposite direction, with an
irrelevant extension after S. -/
noncomputable def reversedWalk (S : ℝ≥0) (z : WalkSpace) : WalkSpace :=
  match (realizedJumpClock z.1).count S with
  | 0 => completeWalk S (fun i : Fin 0 => i.elim0) []
  | n+1 => completeWalk S (reverseCompletedGaps n S (gapPrefix (n+1) z.1))
      ((pathPrefix z.2 (n+1)).reverse.map flipChoice)

/-- The reversed holding times are strictly positive when the observation
horizon is not a jump time. -/
theorem positive_reverseCompletedGaps (S : ℝ≥0) (z : WalkSpace) (hg : GoodGaps z.1)
    (n : ℕ) (hn : (realizedJumpClock z.1).count S=n+1)
    (hno : ∀ k, (realizedJumpClock z.1).jumpTime k≠S) :
    ∀ i,0<reverseCompletedGaps n S (gapPrefix (n+1) z.1) i := by
  have hlast : arrivalTime z.1 n<(S:ℝ) := by
    have hle := (realizedJumpClock z.1).jumpTime_le_of_lt_count (show
      n<(realizedJumpClock z.1).count S by omega)
    have hne := hno n
    rw [realizedJumpClock_of_good _ hg,goodJumpClock_jumpTime] at hle hne
    exact lt_of_le_of_ne hle hne
  have hsum : (∑ i : Fin (n+1),gapPrefix (n+1) z.1 i)=arrivalTime z.1 n := by
    change (∑ i : Fin (n+1),gapPrefix (n+1) z.1 i)=arrivalTime z.1 (Fin.last n).val
    rw [← finiteArrival_gapPrefix (n+1) z.1 (Fin.last n)]
    simp [finiteArrival,Fin.le_last]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [reverseCompletedGaps,Fin.cons_zero,hsum]
    linarith
  · exact hg.positive _

/-- The reconstructed reversed clock has exactly the original number of
jumps up to S, and its successive jumps occur at the reflected times. -/
theorem reversedWalk_jumpTimes (S : ℝ≥0) (z : WalkSpace) (hg : GoodGaps z.1)
    (n : ℕ) (hn : (realizedJumpClock z.1).count S=n+1)
    (hno : ∀ k, (realizedJumpClock z.1).jumpTime k≠S) :
    (realizedJumpClock (reversedWalk S z).1).count S=n+1 ∧
    ∀ i : Fin (n+1), (realizedJumpClock (reversedWalk S z).1).jumpTime i.val =
      (S:ℝ)-(realizedJumpClock z.1).jumpTime (Fin.rev i).val := by
  let x := reverseCompletedGaps n S (gapPrefix (n+1) z.1)
  let cs := (pathPrefix z.2 (n+1)).reverse.map flipChoice
  let w := completeWalk S x cs
  have hw : reversedWalk S z=w := by simp [reversedWalk,hn,w,x,cs]
  have hgood : GoodGaps w.1 := goodGaps_completeWalk S x cs
    (positive_reverseCompletedGaps S z hg n hn hno)
  have htime (i : Fin (n+1)) : (realizedJumpClock w.1).jumpTime i.val =
      (S:ℝ)-(realizedJumpClock z.1).jumpTime (Fin.rev i).val := by
    rw [realizedJumpClock_of_good _ hgood,realizedJumpClock_of_good _ hg,
      goodJumpClock_jumpTime,goodJumpClock_jumpTime]
    change arrivalTime (completeWalk S x cs).1 i.val = _
    rw [arrivalTime_completeWalk,show x=reverseCompletedGaps n S (gapPrefix (n+1) z.1) from rfl,
      finiteArrival_reverseCompletedGaps,finiteArrival_gapPrefix]
  rw [hw]
  refine ⟨?_,htime⟩
  apply le_antisymm
  · apply JumpClock.count_le_of_lt
    rw [realizedJumpClock_of_good _ hgood,goodJumpClock_jumpTime,arrivalTime,Finset.sum_range_succ]
    have hpos : 0≤∑ i ∈ range (n+1),w.1 i := Finset.sum_nonneg fun i _ => (hgood.positive i).le
    have hlast : w.1 (n+1)=(S:ℝ)+2 := by simp [w,completeWalk]
    rw [hlast]
    linarith
  · have h := htime (Fin.last n)
    have hp : 0<(realizedJumpClock z.1).jumpTime (Fin.rev (Fin.last n)).val :=
      (realizedJumpClock z.1).first_pos.trans_le
        ((realizedJumpClock z.1).strictMono.monotone (Nat.zero_le _))
    have hle : (realizedJumpClock w.1).jumpTime n≤S := by
      change (realizedJumpClock w.1).jumpTime (Fin.last n).val≤(S:ℝ)
      rw [h]
      linarith
    exact (realizedJumpClock w.1).lt_count_of_jumpTime_le hle

/-- At a time that is not a jump time, the number of reflected jumps is
the complement of the forward count. -/
theorem reversedWalk_count_complement (S : ℝ≥0) (z : WalkSpace) (hg : GoodGaps z.1)
    (n : ℕ) (hn : (realizedJumpClock z.1).count S=n+1)
    (hno : ∀ k, (realizedJumpClock z.1).jumpTime k≠S)
    {t : ℝ} (ht0 : 0≤t) (ht : t≤S)
    (hnt : ∀ k, (realizedJumpClock z.1).jumpTime k≠t) :
    (realizedJumpClock (reversedWalk S z).1).count ((S:ℝ)-t) =
      n+1-(realizedJumpClock z.1).count t := by
  let c := realizedJumpClock z.1
  let d := realizedJumpClock (reversedWalk S z).1
  let m := c.count t
  let l := d.count ((S:ℝ)-t)
  obtain ⟨hd,hr⟩ := reversedWalk_jumpTimes S z hg n hn hno
  have hm : m≤n+1 := (c.monotone_count ht).trans_eq hn
  have hl : l≤n+1 := (d.monotone_count (by linarith)).trans_eq hd
  change l=n+1-m
  apply le_antisymm
  · by_contra! h
    let j : Fin (n+1) := ⟨n+1-m,by omega⟩
    have hj : j.val<l := h
    have hrev : (Fin.rev j).val<m := by
      simp only [Fin.val_rev,j]
      omega
    have hle := c.jumpTime_le_of_lt_count hrev
    have hne := hnt (Fin.rev j).val
    have hlt := d.jumpTime_le_of_lt_count hj
    have he := hr j
    change d.jumpTime j.val=(S:ℝ)-c.jumpTime (Fin.rev j).val at he
    linarith [lt_of_le_of_ne hle hne]
  · by_contra! h
    let j : Fin (n+1) := ⟨l,by omega⟩
    have hrev : m≤(Fin.rev j).val := by
      simp only [Fin.val_rev,j]
      omega
    have hgt : t<c.jumpTime (Fin.rev j).val :=
      (c.lt_jumpTime_count t).trans_le (c.strictMono.monotone hrev)
    have hlt := d.lt_jumpTime_count ((S:ℝ)-t)
    have he := hr j
    change d.jumpTime l=(S:ℝ)-c.jumpTime (Fin.rev j).val at he
    linarith

theorem completeWalk_pathPrefix_take (S : ℝ≥0) {N : ℕ} (x : Fin N → ℝ)
    (cs : List Choice) (m : ℕ) (hm : m≤cs.length) :
    pathPrefix (completeWalk S x cs).2 m = cs.take m := by
  apply List.ext_getElem?
  intro i
  simp only [pathPrefix,List.getElem?_ofFn,List.getElem?_take]
  by_cases hi : i<m
  · have hj : i<cs.length := hi.trans_le hm
    simp [hi,completeWalk,List.getElem?_eq_getElem hj]
  · simp [hi]

theorem pathPrefix_take (C : ℕ → Choice) {m N : ℕ} (hm : m≤N) :
    (pathPrefix C N).take m=pathPrefix C m := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i<m
  · simp [pathPrefix,hi,hi.trans_le hm]
  · simp [pathPrefix,hi]

/-- At matching non-jump times, the reversed walk visits the original
position relative to the original terminal position. -/
theorem reversedWalk_position (S : ℝ≥0) (z : WalkSpace) (hg : GoodGaps z.1)
    (n : ℕ) (hn : (realizedJumpClock z.1).count S=n+1)
    (hno : ∀ k, (realizedJumpClock z.1).jumpTime k≠S)
    {t : ℝ} (ht0 : 0≤t) (ht : t≤S)
    (hnt : ∀ k, (realizedJumpClock z.1).jumpTime k≠t) :
    continuousPath 0 (reversedWalk S z) ((S:ℝ)-t) =
      continuousPath 0 z t-continuousPath 0 z S := by
  let c := realizedJumpClock z.1
  let m := c.count t
  let cs := pathPrefix z.2 (n+1)
  have hm : m≤n+1 := (c.monotone_count ht).trans_eq hn
  have hlen : cs.length=n+1 := List.length_ofFn
  have hrev := reversedWalk_count_complement S z hg n hn hno ht0 ht hnt
  have he : (pathPrefix (reversedWalk S z).2 (n+1-m)) =
      (cs.drop m).reverse.map flipChoice := by
    simp only [reversedWalk,hn]
    change pathPrefix (completeWalk S (reverseCompletedGaps n S (gapPrefix (n+1) z.1))
      (cs.reverse.map flipChoice)).2 (n+1-m) = _
    rw [completeWalk_pathPrefix_take _ _ _ _ (by simp [hlen]),← List.map_take,List.take_reverse,hlen]
    rw [show n+1-(n+1-m)=m by omega]
  simp only [continuousPath,hn,hrev,← pathEnd_prefix]
  change pathEnd 0 (pathPrefix (reversedWalk S z).2 (n+1-m)) =
    pathEnd 0 (pathPrefix z.2 m)-pathEnd 0 cs
  rw [he]
  have hend : pathEnd 0 cs = pathEnd (pathEnd 0 (cs.take m)) (cs.drop m) := by
    rw [← pathEnd_append,List.take_append_drop]
  have hback := pathEnd_reversed (pathEnd 0 (cs.take m)) (cs.drop m)
  rw [← hend,show pathEnd 0 (cs.take m)=pathEnd 0 (pathPrefix z.2 m) from
    congrArg (pathEnd 0) (pathPrefix_take z.2 hm)] at hback
  have he' := pathEnd_add (pathEnd 0 cs) 0 ((cs.drop m).reverse.map flipChoice)
  rw [add_zero] at he'
  rw [he'] at hback
  exact eq_sub_of_add_eq' hback

/-- For a path with no jumps the forward and reversed positions are zero. -/
theorem reversedWalk_position_zero (S : ℝ≥0) (z : WalkSpace)
    (hn : (realizedJumpClock z.1).count S=0) {t : ℝ} (ht0 : 0≤t) (ht : t≤S) :
    continuousPath 0 (reversedWalk S z) ((S:ℝ)-t) =
      continuousPath 0 z t-continuousPath 0 z S := by
  let w := completeWalk S (fun i : Fin 0 => i.elim0) []
  have hw : reversedWalk S z=w := by simp [reversedWalk,hn,w]
  have hgood : GoodGaps w.1 := goodGaps_completeWalk S _ _ (fun i => i.elim0)
  have hbound : (S:ℝ)-t < (realizedJumpClock w.1).jumpTime 0 := by
    rw [realizedJumpClock_of_good _ hgood,goodJumpClock_jumpTime,arrivalTime_zero]
    change (S:ℝ)-t < (S:ℝ)+2
    linarith
  have hcount := ((realizedJumpClock w.1).count_eq_zero_iff _).2 hbound
  have hforward : (realizedJumpClock z.1).count t=0 :=
    Nat.le_zero.mp ((realizedJumpClock z.1).monotone_count ht |>.trans_eq hn)
  simp [continuousPath,hw,hcount,hforward,hn,walkState_zero]

theorem reversedWalk_position_of_no_jump (S : ℝ≥0) (z : WalkSpace) (hg : GoodGaps z.1)
    (hno : ∀ k, (realizedJumpClock z.1).jumpTime k≠S)
    {t : ℝ} (ht0 : 0≤t) (ht : t≤S)
    (hnt : ∀ k, (realizedJumpClock z.1).jumpTime k≠t) :
    continuousPath 0 (reversedWalk S z) ((S:ℝ)-t) =
      continuousPath 0 z t-continuousPath 0 z S := by
  cases hn : (realizedJumpClock z.1).count S with
  | zero => exact reversedWalk_position_zero S z hn ht0 ht
  | succ n => exact reversedWalk_position S z hg n hn hno ht0 ht hnt

/-- Integral of a function of the reversed positions from S-t to S
equals its integral along the initial segment of the original path. -/
theorem integral_reversedWalk (S : ℝ≥0) (z : WalkSpace) (hg : GoodGaps z.1)
    (hno : ∀ k, (realizedJumpClock z.1).jumpTime k≠S)
    (f : Lattice → ℝ) (t : ℝ≥0) (ht : t≤S) :
    (∫ s in ((S:ℝ)-t)..(S:ℝ),
      f (continuousPath 0 (reversedWalk S z) s+continuousPath 0 z S)) =
    walkOccupation f t z := by
  let A := fun s : ℝ => f (continuousPath 0 (reversedWalk S z) s+continuousPath 0 z S)
  change (∫ s in ((S:ℝ)-t)..(S:ℝ),A s) = _
  have he := intervalIntegral.integral_comp_sub_left A (a:=0) (b:=(t:ℝ)) (S:ℝ)
  simp only [sub_zero] at he
  rw [← he]
  unfold walkOccupation
  apply intervalIntegral.integral_congr_ae
  have hno' : ∀ᵐ s : ℝ ∂volume, ∀ k, (realizedJumpClock z.1).jumpTime k≠s := by
    have hz := (Set.countable_range (realizedJumpClock z.1).jumpTime).measure_zero volume
    apply ae_iff.2
    simpa [Set.range,not_forall] using hz
  filter_upwards [hno'] with s hs hst
  rw [uIoc_of_le t.coe_nonneg] at hst
  have hpos := reversedWalk_position_of_no_jump S z hg hno hst.1.le (hst.2.trans ht) hs
  simp [A,hpos]

/-- The jumps already made by the reversed walk at S-t are precisely
the reverse of the jumps of the original walk strictly after t. -/
theorem reversedWalk_prefix_of_no_jump (S : ℝ≥0) (z : WalkSpace) (hg : GoodGaps z.1)
    (hno : ∀ k, (realizedJumpClock z.1).jumpTime k≠S)
    {t : ℝ} (ht0 : 0≤t) (ht : t≤S)
    (hnt : ∀ k, (realizedJumpClock z.1).jumpTime k≠t) :
    pathPrefix (reversedWalk S z).2 ((realizedJumpClock (reversedWalk S z).1).count ((S:ℝ)-t)) =
      ((pathPrefix z.2 ((realizedJumpClock z.1).count S)).drop
        ((realizedJumpClock z.1).count t)).reverse.map flipChoice := by
  cases hn : (realizedJumpClock z.1).count S with
  | zero =>
    let w := completeWalk S (fun i : Fin 0 => i.elim0) []
    have hw : reversedWalk S z=w := by simp [reversedWalk,hn,w]
    have hgood : GoodGaps w.1 := goodGaps_completeWalk S _ _ (fun i => i.elim0)
    have hb : (S:ℝ)-t < (realizedJumpClock w.1).jumpTime 0 := by
      rw [realizedJumpClock_of_good _ hgood,goodJumpClock_jumpTime,arrivalTime_zero]
      change (S:ℝ)-t < (S:ℝ)+2
      linarith
    rw [hw,((realizedJumpClock w.1).count_eq_zero_iff _).2 hb]
    simp [pathPrefix]
  | succ n =>
    let m := (realizedJumpClock z.1).count t
    let cs := pathPrefix z.2 (n+1)
    have hm : m≤n+1 := ((realizedJumpClock z.1).monotone_count ht).trans_eq hn
    have hlen : cs.length=n+1 := List.length_ofFn
    rw [reversedWalk_count_complement S z hg n hn hno ht0 ht hnt]
    simp only [reversedWalk,hn]
    change pathPrefix (completeWalk S (reverseCompletedGaps n S (gapPrefix (n+1) z.1))
      (cs.reverse.map flipChoice)).2 (n+1-m) = (cs.drop m).reverse.map flipChoice
    rw [completeWalk_pathPrefix_take _ _ _ _ (by simp [hlen]),← List.map_take,List.take_reverse,hlen]
    rw [show n+1-(n+1-m)=m by omega]

/-- Every measurable observable determined by the walk up to S has the
same annealed expectation on the reversed walk, after reversing the
orientations at the terminal vertex. -/
theorem lintegral_reversedWalk (S : ℝ≥0)
    (F : Environment dfix × WalkSpace → ℝ≥0∞) (hF : Measurable F)
    (hfinite : ∀ ω z, GoodGaps z.1 → ∀ N, (realizedJumpClock z.1).count S=N →
      F (ω,completeWalk S (gapPrefix N z.1) (pathPrefix z.2 N))=F (ω,z)) :
    (∫⁻ q : Environment dfix × WalkSpace,
      F (reverse (translate (continuousPath 0 q.2 S) q.1),reversedWalk S q.2)
        ∂annealedLaw dfix 0) = ∫⁻ q,F q ∂annealedLaw dfix 0 := by
  let D : ℕ → Set (Environment dfix × WalkSpace) := fun N =>
    {q | (realizedJumpClock q.2.1).count S=N}
  have hD (N : ℕ) : MeasurableSet (D N) :=
    ((measurable_count _).comp (measurable_fst.comp measurable_snd)) (measurableSet_singleton _)
  have hdis : Pairwise (Function.onFun Disjoint D) := by
    intro n m h
    apply Set.disjoint_left.2
    intro q hq hq'
    exact h (hq.symm.trans hq')
  have hcover : ⋃ N,D N = Set.univ := by
    ext q
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    exact ⟨(realizedJumpClock q.2.1).count S,rfl⟩
  rw [← Measure.restrict_univ (μ:=annealedLaw dfix 0),← hcover,
    lintegral_iUnion hD hdis,lintegral_iUnion hD hdis]
  apply tsum_congr
  intro N
  have hr : (∫⁻ q in D N, F (q.1,completeWalk S (gapPrefix N q.2.1) (pathPrefix q.2.2 N))
      ∂annealedLaw dfix 0) = ∫⁻ q in D N,F q ∂annealedLaw dfix 0 := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=annealedLaw dfix 0) (hD N),
      ae_restrict_of_ae (s:=D N) (ae_good_annealed dfix 0)] with q hq hg
    exact hfinite q.1 q.2 hg N hq
  rw [← hr]
  cases N with
  | zero =>
    let w := completeWalk S (fun i : Fin 0 => i.elim0) []
    have h1 : (∫⁻ q in D 0,
        F (reverse (translate (continuousPath 0 q.2 S) q.1),reversedWalk S q.2)
          ∂annealedLaw dfix 0) =
        ∫⁻ q in D 0,F (reverse (translate (continuousPath 0 q.2 S) q.1),w)
          ∂annealedLaw dfix 0 := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=annealedLaw dfix 0) (hD 0)] with q hq
      simp only [D,Set.mem_ofPred_eq] at hq
      simp [reversedWalk,hq,w]
    rw [h1]
    have hf : Measurable (fun ω : Environment dfix => F (ω,w)) :=
      hF.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_completedPath_zero S _ hf]
    apply lintegral_congr
    intro q
    have hx : gapPrefix 0 q.2.1=(fun i : Fin 0 => i.elim0) := Subsingleton.elim _ _
    rw [hx]
    rfl
  | succ n =>
    let H (cs : List Choice) (p : Environment dfix × (Fin (n+1) → ℝ)) :=
      F (p.1,completeWalk S p.2 cs)
    have hH (cs : List Choice) : Measurable (H cs) :=
      hF.comp (measurable_fst.prodMk ((measurable_completeWalk S (n+1) cs).comp measurable_snd))
    have he := lintegral_completedPath_reversed (dfix:=dfix) n S S.coe_nonneg H hH
    rw [← he]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=annealedLaw dfix 0) (hD (n+1))] with q hq
    simp only [D,Set.mem_ofPred_eq] at hq
    simp [reversedWalk,hq,H]

/-- The reversed compensated process has the same annealed maximal
inequality as the forward compensated process. Its initial environment
has all orientations reversed, and the reward can depend on that reversal. -/
theorem lintegral_reversed_rewardRunningSquare (r : Environment dfix → Choice → ℝ)
    (hm : ∀ c,Measurable (fun ω => r ω c)) (S : ℝ≥0) :
    (∫⁻ q : Environment dfix × WalkSpace,
      rewardRunningSquare (reverse (translate (continuousPath 0 q.2 S) q.1))
        (fun x c => r (translate x (reverse (translate (continuousPath 0 q.2 S) q.1))) c)
        S (reversedWalk S q.2) ∂annealedLaw dfix 0) =
      ∫⁻ q : Environment dfix × WalkSpace,
      rewardRunningSquare q.1 (fun x c => r (translate x q.1) c) S q.2
        ∂annealedLaw dfix 0 :=
  lintegral_reversedWalk S _ (measurable_annealed_rewardRunningSquare r hm S)
    (fun ω z hg N hN => completeWalk_rewardRunningSquare S z hg N hN ω _)

end OrientedLines
