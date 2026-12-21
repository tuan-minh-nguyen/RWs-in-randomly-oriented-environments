module
public import OrientedLines.Model.CappedRewardProcess

/-! # Stopping the exponential process at a prescribed level -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal
namespace OrientedLines
variable {dfix : ℕ}

/-- The elapsed time available before the endpoint or the first crossing
within a holding interval. -/
noncomputable def exponentialCap (S a A β t : ℝ) : ℝ :=
  if β<0 then min (max 0 (S-t)) (max 0 ((a-A)/(-β))) else max 0 (S-t)

theorem exponentialCap_nonneg (S a A β t : ℝ) : 0≤exponentialCap S a A β t := by
  unfold exponentialCap
  split <;> positivity

theorem exponentialCap_le_remaining (S a A β t : ℝ) :
    exponentialCap S a A β t≤max 0 (S-t) := by
  unfold exponentialCap
  split
  · exact min_le_left _ _
  · rfl

/-- The stopped logarithm of the exponential process and its stopping indicator.
The initial value is zero, and after stopping the state is held fixed. -/
noncomputable def rewardExponentialStop (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b lam S a : ℝ) (z : WalkSpace) : ℕ → ℝ × Bool
  | 0 => (0,false)
  | n+1 =>
    let p := rewardExponentialStop ω r b lam S a z n
    if p.2 then p else
      let x := walkState 0 z.2 n
      let β := rewardExpRate ω r b lam x
      let h := exponentialCap S a p.1 β (gapStart z.1 n)
      if z.1 n≤h then
        let A := p.1+lam*r x (z.2 n)-β*z.1 n
        (A,decide (a≤A))
      else (p.1-β*h,true)

theorem measurable_exponentialCap : Measurable (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
    exponentialCap p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold exponentialCap
  apply Measurable.ite
  · exact measurableSet_lt (by fun_prop) measurable_const
  · fun_prop
  · fun_prop

theorem measurable_rewardExponentialStop (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b lam S a : ℝ) (n : ℕ) : Measurable (fun z : WalkSpace =>
      rewardExponentialStop ω r b lam S a z n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let p : WalkSpace → ℝ × Bool := fun z => rewardExponentialStop ω r b lam S a z n
    let x : WalkSpace → Lattice := fun z => walkState 0 z.2 n
    let β : WalkSpace → ℝ := fun z => rewardExpRate ω r b lam (x z)
    let h : WalkSpace → ℝ := fun z => exponentialCap S a (p z).1 (β z) (gapStart z.1 n)
    let A : WalkSpace → ℝ := fun z => (p z).1+lam*r (x z) (z.2 n)-β z*z.1 n
    have hp : Measurable p := ih
    have hx : Measurable x := (measurable_walkState 0 n).comp measurable_snd
    have hβ : Measurable β := (measurable_of_countable (rewardExpRate ω r b lam)).comp hx
    have hg : Measurable (fun z : WalkSpace => gapStart z.1 n) :=
      (measurable_gapStart n).comp measurable_fst
    have hh : Measurable h := measurable_exponentialCap.comp
      (measurable_const.prodMk (measurable_const.prodMk ((measurable_fst.comp hp).prodMk
        (hβ.prodMk hg))))
    have hR : Measurable (fun z : WalkSpace => r (x z) (z.2 n)) :=
      (measurable_of_countable (fun q : Lattice × Choice => r q.1 q.2)).comp
        (hx.prodMk ((measurable_pi_apply n).comp measurable_snd))
    have hn : Measurable (fun z : WalkSpace => z.1 n) :=
      (measurable_pi_apply n).comp measurable_fst
    have hA : Measurable A := ((measurable_fst.comp hp).add (measurable_const.mul hR)).sub
      (hβ.mul hn)
    have hd : Measurable (fun z : WalkSpace => decide (a≤A z)) := by
      rw [show (fun z : WalkSpace => decide (a≤A z)) =
        fun z => if a≤A z then true else false by
          funext z
          by_cases hz : a≤A z <;> simp [hz]]
      exact Measurable.ite (measurableSet_le measurable_const hA) measurable_const measurable_const
    change Measurable (fun z => if (p z).2 then p z else if z.1 n≤h z then
      (A z,decide (a≤A z)) else ((p z).1-β z*h z,true))
    exact Measurable.ite
      ((measurable_snd.comp hp) (measurableSet_singleton true)) hp
      (Measurable.ite (measurableSet_le hn hh) (hA.prodMk hd)
        (((measurable_fst.comp hp).sub (hβ.mul hh)).prodMk measurable_const))

theorem gapStart_congr_prefix (g g' : ClockSpace) (n : ℕ) (h : ∀ k<n,g k=g' k) :
    gapStart g n=gapStart g' n := by
  unfold gapStart
  exact Finset.sum_congr rfl fun k hk => h k (Finset.mem_range.mp hk)

theorem rewardExponentialStop_congr_prefix (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b lam S a : ℝ) (z w : WalkSpace) (n : ℕ)
    (hg : ∀ k<n,z.1 k=w.1 k) (hC : ∀ k<n,z.2 k=w.2 k) :
    rewardExponentialStop ω r b lam S a z n=rewardExponentialStop ω r b lam S a w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgn : ∀ k<n,z.1 k=w.1 k := fun k hk => hg k (by omega)
    have hCn : ∀ k<n,z.2 k=w.2 k := fun k hk => hC k (by omega)
    rw [rewardExponentialStop,rewardExponentialStop,ih hgn hCn,
      walkState_congr_prefix _ _ n hCn n le_rfl,gapStart_congr_prefix _ _ n hgn,
      hg n (by omega),hC n (by omega)]

/-- Each truncation at a finite number of holding intervals has exponential
mean at most one, including the stopping rule within each interval. -/
theorem lintegral_rewardExponentialStop_le (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b lam S a : ℝ) (hlam : 0<lam) (hlb : lam*b<3) (hr : ∀ x c,|r x c|≤b)
    (n : ℕ) : (∫⁻ z,ENNReal.ofReal (Real.exp
      (rewardExponentialStop ω r b lam S a z n).1) ∂quenchedLaw ω 0)≤1 := by
  induction n with
  | zero => simp [rewardExponentialStop]
  | succ n ih =>
    let p : WalkSpace → ℝ × Bool := fun z => rewardExponentialStop ω r b lam S a z n
    let W : WalkSpace → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (p z).1)
    let W₀ : WalkSpace → ℝ≥0∞ := fun z => if (p z).2 then 0 else W z
    let W₁ : WalkSpace → ℝ≥0∞ := fun z => if (p z).2 then W z else 0
    let x : WalkSpace → Lattice := fun z => walkState 0 z.2 n
    let β : WalkSpace → ℝ := fun z => rewardExpRate ω r b lam (x z)
    let h : WalkSpace → ℝ := fun z => exponentialCap S a (p z).1 (β z) (gapStart z.1 n)
    have hp : Measurable p := measurable_rewardExponentialStop _ _ _ _ _ _ _
    have hW : Measurable W := ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_fst.comp hp))
    have hset : MeasurableSet {z : WalkSpace | (p z).2=true} :=
      (measurable_snd.comp hp) (measurableSet_singleton _)
    have hW₀ : Measurable W₀ := Measurable.ite hset measurable_const hW
    have hW₁ : Measurable W₁ := Measurable.ite hset hW measurable_const
    have hx : Measurable x := (measurable_walkState 0 n).comp measurable_snd
    have hβ : Measurable β := (measurable_of_countable (rewardExpRate ω r b lam)).comp hx
    have hh : Measurable h := measurable_exponentialCap.comp
      (measurable_const.prodMk (measurable_const.prodMk ((measurable_fst.comp hp).prodMk
        (hβ.prodMk ((measurable_gapStart n).comp measurable_fst)))))
    have hpre (z w : WalkSpace) (hg : ∀ k<n,z.1 k=w.1 k) (hC : ∀ k<n,z.2 k=w.2 k) :
        W₀ z=W₀ w ∧ h z=h w := by
      have he := rewardExponentialStop_congr_prefix ω r b lam S a z w n hg hC
      constructor
      · simp only [W₀,W,p,he]
      · simp only [h,p,β,x,he,walkState_congr_prefix _ _ n hC n le_rfl,
          gapStart_congr_prefix _ _ n hg]
    let B : WalkSpace → ℝ≥0∞ := fun z =>
      W₀ z*cappedRewardFactor ω r b lam (x z) (h z) (z.1 n) (z.2 n)
    have he (z : WalkSpace) : ENNReal.ofReal (Real.exp
        (rewardExponentialStop ω r b lam S a z (n+1)).1)=W₁ z+B z := by
      unfold rewardExponentialStop
      change ENNReal.ofReal (Real.exp (if (p z).2 then p z else if z.1 n≤h z then
        ((p z).1+lam*r (x z) (z.2 n)-β z*z.1 n,_) else ((p z).1-β z*h z,true)).1)=_
      by_cases hs : (p z).2=true
      · simp [hs,W₁,W₀,B,W]
      · simp only [hs,Bool.false_eq_true,if_false,W₁,W₀,B,W,zero_add,cappedRewardFactor,
          show rewardExpRate ω r b lam (x z)=β z from rfl]
        split
        · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
          congr 2
          ring
        · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
          congr 2
          ring
    have he' (z : WalkSpace) : W₁ z+W₀ z=W z := by
      by_cases hz : (p z).2=true <;> simp [W₁,W₀,hz]
    simp_rw [he]
    rw [lintegral_add_left hW₁]
    calc
      _ ≤ (∫⁻ z,W₁ z ∂quenchedLaw ω 0)+∫⁻ z,W₀ z ∂quenchedLaw ω 0 := by
        exact add_le_add le_rfl (lintegral_adaptiveCappedReward_le ω r b lam hlam hlb hr n W₀ h hW₀ hh
          (fun z => exponentialCap_nonneg _ _ _ _ _) hpre)
      _ = ∫⁻ z,W z ∂quenchedLaw ω 0 := by
        rw [← lintegral_add_left hW₁]
        exact lintegral_congr he'
      _ ≤ 1 := ih

theorem rewardExponentialStop_active_lt (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b lam S a : ℝ) (ha : 0<a) (z : WalkSpace) (n : ℕ) :
    (rewardExponentialStop ω r b lam S a z n).2=false →
      (rewardExponentialStop ω r b lam S a z n).1<a := by
  cases n with
  | zero => simp [rewardExponentialStop,ha]
  | succ n =>
    rw [rewardExponentialStop]
    split
    · rename_i he
      simp [he]
    · dsimp only
      split <;> simp

theorem rewardExponentialStop_succ_eq_of_stopped (ω : Environment dfix)
    (r : Lattice → Choice → ℝ) (b lam S a : ℝ) (z : WalkSpace) (n : ℕ)
    (h : (rewardExponentialStop ω r b lam S a z n).2=true) :
    rewardExponentialStop ω r b lam S a z (n+1)=rewardExponentialStop ω r b lam S a z n := by
  rw [rewardExponentialStop]
  simp [h]

theorem rewardExponentialStop_active_eq_sum (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b lam S a : ℝ) (z : WalkSpace) (n : ℕ)
    (h : (rewardExponentialStop ω r b lam S a z n).2=false) :
    (rewardExponentialStop ω r b lam S a z n).1=
      ∑ k∈Finset.range n,(lam*r (walkState 0 z.2 k) (z.2 k)-
        rewardExpRate ω r b lam (walkState 0 z.2 k)*z.1 k) := by
  induction n with
  | zero => simp [rewardExponentialStop]
  | succ n ih =>
    let p := rewardExponentialStop ω r b lam S a z n
    let β := rewardExpRate ω r b lam (walkState 0 z.2 n)
    let c := exponentialCap S a p.1 β (gapStart z.1 n)
    by_cases hp : p.2=true
    · rw [rewardExponentialStop_succ_eq_of_stopped _ _ _ _ _ _ _ _ hp] at h
      simp [p] at hp
      simp [hp] at h
    · have hp' : p.2=false := by cases he : p.2 <;> simp_all
      have he : rewardExponentialStop ω r b lam S a z (n+1)=
          if z.1 n≤c then (p.1+lam*r (walkState 0 z.2 n) (z.2 n)-β*z.1 n,
            decide (a≤p.1+lam*r (walkState 0 z.2 n) (z.2 n)-β*z.1 n))
            else (p.1-β*c,true) := by
        rw [rewardExponentialStop]
        change (if p.2 then p else _) = _
        rw [if_neg hp]
      rw [he] at h ⊢
      by_cases hc : z.1 n≤c
      · simp only [hc,if_true]
        rw [Finset.sum_range_succ,← ih hp']
        change p.1+lam*r (walkState 0 z.2 n) (z.2 n)-β*z.1 n =
          p.1+(lam*r (walkState 0 z.2 n) (z.2 n)-β*z.1 n)
        ring
      · simp [hc] at h

/-- A completed holding interval can stop before the endpoint only
by crossing the exponential threshold. -/
theorem rewardExponentialStop_stopped_ge (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b lam S a : ℝ) (ha : 0<a) (z : WalkSpace) (hg : GoodGaps z.1)
    (n : ℕ) (hn : gapStart z.1 n≤S)
    (hs : (rewardExponentialStop ω r b lam S a z n).2=true) :
    a≤(rewardExponentialStop ω r b lam S a z n).1 := by
  induction n with
  | zero => simp [rewardExponentialStop] at hs
  | succ n ih =>
    rw [gapStart_succ] at hn
    have hgpos : 0<z.1 n := hg.1 n
    have hn' : gapStart z.1 n≤S := by linarith
    let p := rewardExponentialStop ω r b lam S a z n
    let β := rewardExpRate ω r b lam (walkState 0 z.2 n)
    let h := exponentialCap S a p.1 β (gapStart z.1 n)
    by_cases hp : p.2=true
    · rw [rewardExponentialStop_succ_eq_of_stopped _ _ _ _ _ _ _ _ hp]
      exact ih hn' hp
    · have hp' : p.2=false := by cases he : p.2 <;> simp_all
      have hlt : p.1<a := rewardExponentialStop_active_lt _ _ _ _ _ _ ha _ _ hp'
      have hst : rewardExponentialStop ω r b lam S a z (n+1) =
          if z.1 n≤h then (p.1+lam*r (walkState 0 z.2 n) (z.2 n)-β*z.1 n,
            decide (a≤p.1+lam*r (walkState 0 z.2 n) (z.2 n)-β*z.1 n)) else
          (p.1-β*h,true) := by
        rw [rewardExponentialStop]
        change (if p.2 then p else _) = _
        rw [if_neg hp]
      rw [hst] at hs ⊢
      by_cases hh : z.1 n≤h
      · simp [hh] at hs ⊢
        exact hs
      · simp only [hh,if_false]
        have hrem : z.1 n≤max 0 (S-gapStart z.1 n) :=
          le_trans (by linarith) (le_max_right _ _)
        have hβ : β<0 := by
          by_contra! hβ
          exact hh (by simpa [h,exponentialCap,not_lt.mpr hβ] using hrem)
        have hx : 0<(a-p.1)/(-β) := div_pos (by linarith) (by linarith)
        have hcap : h=(a-p.1)/(-β) := by
          dsimp [h,exponentialCap]
          rw [if_pos hβ,max_eq_right hx.le,min_eq_right]
          by_contra! hc
          apply hh
          dsimp [h,exponentialCap]
          rw [if_pos hβ,max_eq_right hx.le,min_eq_left hc.le]
          exact hrem
        rw [hcap]
        have he : β*((a-p.1)/(-β))=p.1-a := by
          field_simp [show β≠0 by linarith]
          ring
        linarith

/-- The probability of reaching the exponential threshold in the sequence
of capped holding intervals. -/
theorem measure_rewardExponentialStop_hit_le (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b lam S a : ℝ) (ha : 0<a) (hlam : 0<lam) (hlb : lam*b<3) (hr : ∀ x c,|r x c|≤b) :
    quenchedLaw ω 0 {z | ∃ n,a≤(rewardExponentialStop ω r b lam S a z n).1}≤
      1/ENNReal.ofReal (Real.exp a) := by
  let E : ℕ → Set WalkSpace := fun n => {z | a≤(rewardExponentialStop ω r b lam S a z n).1}
  have hE : Monotone E := by
    apply monotone_nat_of_le_succ
    intro n z hz
    have hp : (rewardExponentialStop ω r b lam S a z n).2=true := by
      by_contra! h
      have h' : (rewardExponentialStop ω r b lam S a z n).2=false := by
        cases he : (rewardExponentialStop ω r b lam S a z n).2 <;> simp_all
      exact (not_lt_of_ge hz) (rewardExponentialStop_active_lt _ _ _ _ _ _ ha _ _ h')
    change a≤(rewardExponentialStop ω r b lam S a z (n+1)).1
    rw [rewardExponentialStop_succ_eq_of_stopped _ _ _ _ _ _ _ _ hp]
    exact hz
  have he : {z : WalkSpace | ∃ n,a≤(rewardExponentialStop ω r b lam S a z n).1}=⋃ n,E n := by
    ext z
    simp [E]
  rw [he,hE.directed_le.measure_iUnion]
  apply iSup_le
  intro n
  let F : WalkSpace → ℝ≥0∞ := fun z => ENNReal.ofReal
    (Real.exp (rewardExponentialStop ω r b lam S a z n).1)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_fst.comp (measurable_rewardExponentialStop _ _ _ _ _ _ _)))
  have he' : E n={z | ENNReal.ofReal (Real.exp a)≤F z} := by
    ext z
    simp [E,F,ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le]
  rw [he']
  exact (meas_ge_le_lintegral_div hF.aemeasurable
    (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top).trans
    (by gcongr; exact lintegral_rewardExponentialStop_le _ _ _ _ _ _ hlam hlb hr n)

/-- Expression of the running exponential in terms of completed holding
intervals and elapsed time in the current interval. -/
theorem rewardExponent_eq_sum (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b lam : ℝ) (z : WalkSpace) (hg : GoodGaps z.1) (t : ℝ≥0) :
    let n := (realizedJumpClock z.1).count t
    lam*walkRewardSum r t z-walkOccupation (rewardExpRate ω r b lam) t z =
      (∑ k∈Finset.range n,(lam*r (walkState 0 z.2 k) (z.2 k)-
        rewardExpRate ω r b lam (walkState 0 z.2 k)*z.1 k)) -
      rewardExpRate ω r b lam (walkState 0 z.2 n)*((t:ℝ)-gapStart z.1 n) := by
  dsimp only
  let c := realizedJumpClock z.1
  let n := c.count t
  have hj (k : ℕ) : c.jumpTime k=gapStart z.1 (k+1) := by
    rw [show c=goodJumpClock z.1 hg from realizedJumpClock_of_good _ hg,
      goodJumpClock_jumpTime,gapStart_succ_eq_arrivalTime]
  have hstart (k : ℕ) (hk : k≤n) : gapStart z.1 k≤t := by
    cases k with
    | zero => simp
    | succ k =>
      rw [← hj]
      exact c.jumpTime_le_of_lt_count (by change k+1≤c.count t at hk; omega)
  have hn : (t:ℝ)<gapStart z.1 (n+1) := by rw [← hj]; exact c.lt_jumpTime_count t
  have he (k : ℕ) (hk : k<n) :
      observedHolding t k z=z.1 k := by
    rw [observedHolding_eq_gap t z hg,min_eq_left]
    have h := hstart (k+1) (by omega)
    rw [gapStart_succ] at h
    exact le_trans (by linarith) (le_max_right _ _)
  have he' : observedHolding t n z=(t:ℝ)-gapStart z.1 n := by
    rw [observedHolding_eq_gap t z hg,max_eq_right (sub_nonneg.mpr (hstart n le_rfl)),
      min_eq_right]
    rw [gapStart_succ] at hn
    linarith
  rw [walkOccupation_eq_sum,walkRewardSum,Finset.sum_range_succ]
  change lam*(∑ k∈Finset.range n,r (walkState 0 z.2 k) (z.2 k)) -
    ((∑ k∈Finset.range n,observedHolding t k z*rewardExpRate ω r b lam (observedVertex t k z))+
      observedHolding t n z*rewardExpRate ω r b lam (observedVertex t n z))=_
  rw [he']
  have hv (k : ℕ) (hk : k≤n) : observedVertex t k z=walkState 0 z.2 k := by
    simp [observedVertex,show (realizedJumpClock z.1).count t=n from rfl,min_eq_left hk]
  have hs : (∑ k∈Finset.range n,observedHolding t k z*rewardExpRate ω r b lam (observedVertex t k z))=
      ∑ k∈Finset.range n,rewardExpRate ω r b lam (walkState 0 z.2 k)*z.1 k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [he k (Finset.mem_range.mp hk),hv k (Finset.mem_range.mp hk).le,mul_comm]
  rw [hs,hv n le_rfl,Finset.mul_sum,Finset.sum_sub_distrib]
  ring

/-- If the running exponential exceeds the threshold at any real time,
the capped process reaches the threshold by a finite step. -/
theorem rewardExponentialStop_hit_of_time (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b lam S a : ℝ) (ha : 0<a) (z : WalkSpace) (hg : GoodGaps z.1)
    (t : ℝ≥0) (ht : (t:ℝ)≤S)
    (hgt : a<lam*walkRewardSum r t z-walkOccupation (rewardExpRate ω r b lam) t z) :
    ∃ n,a≤(rewardExponentialStop ω r b lam S a z n).1 := by
  let c := realizedJumpClock z.1
  let n := c.count t
  let p := rewardExponentialStop ω r b lam S a z n
  let β := rewardExpRate ω r b lam (walkState 0 z.2 n)
  let h := exponentialCap S a p.1 β (gapStart z.1 n)
  have hj (k : ℕ) : c.jumpTime k=gapStart z.1 (k+1) := by
    rw [show c=goodJumpClock z.1 hg from realizedJumpClock_of_good _ hg,
      goodJumpClock_jumpTime,gapStart_succ_eq_arrivalTime]
  have hstart : gapStart z.1 n≤t := by
    cases hn : n with
    | zero => simp
    | succ k =>
      rw [← hj]
      exact c.jumpTime_le_of_lt_count (by change k<n; omega)
  have hnext : (t:ℝ)<gapStart z.1 n+z.1 n := by
    rw [← gapStart_succ,← hj]
    exact c.lt_jumpTime_count t
  by_cases hp : p.2=true
  · exact ⟨n,rewardExponentialStop_stopped_ge _ _ _ _ _ _ ha z hg n (hstart.trans ht) hp⟩
  · have hp' : p.2=false := by cases he : p.2 <;> simp_all
    have hlt : p.1<a := rewardExponentialStop_active_lt _ _ _ _ _ _ ha z n hp'
    have he := rewardExponent_eq_sum ω r b lam z hg t
    dsimp only at he
    change lam*walkRewardSum r t z-walkOccupation (rewardExpRate ω r b lam) t z =
      (∑ k∈Finset.range n,(lam*r (walkState 0 z.2 k) (z.2 k)-
        rewardExpRate ω r b lam (walkState 0 z.2 k)*z.1 k)) -
      β*((t:ℝ)-gapStart z.1 n) at he
    rw [← rewardExponentialStop_active_eq_sum ω r b lam S a z n hp'] at he
    change _ = p.1-β*((t:ℝ)-gapStart z.1 n) at he
    rw [he] at hgt
    have hβ : β<0 := by
      by_contra! hβ
      have := mul_nonneg hβ (sub_nonneg.mpr hstart)
      linarith
    have hx : 0<(a-p.1)/(-β) := div_pos (by linarith) (by linarith)
    have hratio : (a-p.1)/(-β)<(t:ℝ)-gapStart z.1 n := by
      apply (div_lt_iff₀ (by linarith : 0 < -β)).2
      nlinarith
    have hcap : h=(a-p.1)/(-β) := by
      dsimp [h,exponentialCap]
      rw [if_pos hβ,max_eq_right hx.le,min_eq_right]
      exact le_trans (le_of_lt hratio) (le_trans (by linarith) (le_max_right _ _))
    have hh : ¬z.1 n≤h := by rw [hcap]; linarith
    refine ⟨n+1,?_⟩
    rw [rewardExponentialStop]
    change a≤(if p.2 then p else if z.1 n≤h then _ else (p.1-β*h,true)).1
    rw [if_neg hp,if_neg hh,hcap]
    have hmul : β*((a-p.1)/(-β))=p.1-a := by
      field_simp [show β≠0 by linarith]
      ring
    linarith

/-- Exponential maximum bound for the actual continuous-time marked walk,
for every real horizon and threshold. -/
theorem measure_rewardExponent_max_le (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b lam : ℝ) (S : ℝ≥0) (a : ℝ) (ha : 0<a)
    (hlam : 0<lam) (hlb : lam*b<3) (hr : ∀ x c,|r x c|≤b) :
    quenchedLaw ω 0 {z | ∃ t : ℝ≥0,t≤S ∧
      a<lam*walkRewardSum r t z-walkOccupation (rewardExpRate ω r b lam) t z}≤
      1/ENNReal.ofReal (Real.exp a) := by
  refine (measure_mono_ae ?_).trans (measure_rewardExponentialStop_hit_le
    ω r b lam S a ha hlam hlb hr)
  filter_upwards [ae_goodGaps_quenchedLaw ω 0] with z hz h
  obtain ⟨t,ht,hgt⟩ := h
  exact rewardExponentialStop_hit_of_time ω r b lam S a ha z hz t (by exact_mod_cast ht) hgt

theorem rewardExponent_eq_compensated (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b lam : ℝ) (z : WalkSpace) (t : ℝ≥0) :
    lam*walkRewardSum r t z-walkOccupation (rewardExpRate ω r b lam) t z =
      lam*compensatedReward ω r t z-(lam^2/(2*(1-lam*b/3)))*
        walkOccupation (rewardRate ω (fun x c => (r x c)^2)) t z := by
  unfold compensatedReward
  have he : walkOccupation (rewardExpRate ω r b lam) t z =
      lam*walkOccupation (rewardRate ω r) t z+
        (lam^2/(2*(1-lam*b/3)))*walkOccupation (rewardRate ω (fun x c => (r x c)^2)) t z := by
    simp only [walkOccupation_eq_sum]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    unfold rewardExpRate
    ring
  rw [he]
  ring

/-- One-sided Freedman bound for the compensated reward with its integrated
squared-jump rate on the original continuous-time quenched path. -/
theorem measure_compensatedReward_max_le (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b y v : ℝ) (hy : 0<y) (hv : 0<v) (hb : 0≤b)
    (hr : ∀ x c,|r x c|≤b) (S : ℝ≥0) :
    quenchedLaw ω 0 {z | (∃ t : ℝ≥0,t≤S ∧ y<compensatedReward ω r t z) ∧
      walkOccupation (rewardRate ω (fun x c => (r x c)^2)) S z≤v}≤
        ENNReal.ofReal (Real.exp (-(y^2/(2*(v+b*y/3))))) := by
  let D := v+b*y/3
  let lam := y/D
  let a := y^2/(2*D)
  have hD : 0<D := by dsimp [D]; positivity
  have hlam : 0<lam := div_pos hy hD
  have ha : 0<a := by dsimp [a]; positivity
  have hb' : lam*b<3 := by
    change y/D*b<3
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hD).2
    dsimp [D]
    linarith
  have hcoef : 0≤lam^2/(2*(1-lam*b/3)) := by
    have hp : 0<1-lam*b/3 := by linarith
    positivity
  have he : lam*y-(lam^2/(2*(1-lam*b/3)))*v=a := by
    have h1 : 1-lam*b/3=v/D := by
      dsimp [lam,D]
      field_simp [hD.ne']
      ring
    rw [h1]
    dsimp [lam,a]
    field_simp [hD.ne',hv.ne']
    ring
  refine le_trans (measure_mono ?_) (le_trans
    (measure_rewardExponent_max_le ω r b lam S a ha hlam hb' hr) ?_)
  · intro z hz
    obtain ⟨⟨t,ht,hyt⟩,hvS⟩ := hz
    refine ⟨t,ht,?_⟩
    rw [rewardExponent_eq_compensated]
    have hvt := (walkOccupation_mono _ (rewardRate_nonneg ω _ (fun x c => sq_nonneg (r x c))) ht z).trans hvS
    have h₁ := mul_lt_mul_of_pos_left hyt hlam
    have h₂ := mul_le_mul_of_nonneg_left hvt hcoef
    linarith
  · rw [one_div,← ENNReal.ofReal_inv_of_pos (Real.exp_pos a),← Real.exp_neg]

theorem compensatedReward_neg (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (t : ℝ≥0) (z : WalkSpace) :
    compensatedReward ω (fun x c => -r x c) t z = -compensatedReward ω r t z := by
  have h := congrFun (congrFun (compensatedReward_sub ω (fun _ _ => 0) r) t) z
  have hz : compensatedReward ω (fun _ _ => 0) t z=0 := by
    simp [compensatedReward,walkRewardSum,walkOccupation,rewardRate]
  simpa [zero_sub,hz,Pi.sub_apply] using h

/-- Two-sided continuous-time Freedman inequality, at all real times. -/
theorem measure_compensatedReward_abs_max_le (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b y v : ℝ) (hy : 0<y) (hv : 0<v) (hb : 0≤b)
    (hr : ∀ x c,|r x c|≤b) (S : ℝ≥0) :
    quenchedLaw ω 0 {z | (∃ t : ℝ≥0,t≤S ∧ y < |compensatedReward ω r t z|) ∧
      walkOccupation (rewardRate ω (fun x c => (r x c)^2)) S z≤v}≤
        2*ENNReal.ofReal (Real.exp (-(y^2/(2*(v+b*y/3))))) := by
  let A : Set WalkSpace := {z | (∃ t : ℝ≥0,t≤S ∧ y<compensatedReward ω r t z) ∧
    walkOccupation (rewardRate ω (fun x c => (r x c)^2)) S z≤v}
  let B : Set WalkSpace := {z | (∃ t : ℝ≥0,t≤S ∧ y<compensatedReward ω (fun x c => -r x c) t z) ∧
    walkOccupation (rewardRate ω (fun x c => (-r x c)^2)) S z≤v}
  have he : {z : WalkSpace | (∃ t : ℝ≥0,t≤S ∧ y < |compensatedReward ω r t z|) ∧
      walkOccupation (rewardRate ω (fun x c => (r x c)^2)) S z≤v}=A∪B := by
    ext z
    simp only [Set.mem_ofPred_eq,A,B,Set.mem_union,neg_sq,compensatedReward_neg,
      abs_eq_max_neg,lt_max_iff]
    constructor
    · rintro ⟨⟨t,ht,h | h⟩,hb⟩
      · exact Or.inl ⟨⟨t,ht,h⟩,hb⟩
      · exact Or.inr ⟨⟨t,ht,h⟩,hb⟩
    · rintro (⟨⟨t,ht,h⟩,hb⟩ | ⟨⟨t,ht,h⟩,hb⟩)
      · exact ⟨⟨t,ht,Or.inl h⟩,hb⟩
      · exact ⟨⟨t,ht,Or.inr h⟩,hb⟩
  rw [he]
  refine (measure_union_le A B).trans ?_
  have hA := measure_compensatedReward_max_le ω r b y v hy hv hb hr S
  have hB := measure_compensatedReward_max_le ω (fun x c => -r x c) b y v hy hv hb
    (fun x c => by simpa using hr x c) S
  simpa only [two_mul] using add_le_add hA hB

end OrientedLines
