module
public import OrientedLines.Model.ShiftedCompletedPath

/-! # Exponential maxima in the shifted environment -/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete
variable {dfix R : ℕ} [NeZero R]

def shiftedRewardTailEvent (r : ShiftedEnvironment dfix R → Choice → ℝ)
    (d : ShiftedEnvironment dfix R → ℝ) (S : ℝ≥0) (y v : ℝ) :
    Set (ShiftedWalkSpace dfix R) :=
  {q | ENNReal.ofReal (y^2)<rewardRunningSquare q.1.1
    (fun x c => r (shiftedTranslate x (q.1.1,q.2)) c) S q.1.2 ∧
    walkOccupation (fun x => d (shiftedTranslate x (q.1.1,q.2))) S q.1.2≤v}

theorem measurableSet_shiftedRewardTailEvent (r : ShiftedEnvironment dfix R → Choice → ℝ)
    (d : ShiftedEnvironment dfix R → ℝ) (hr : ∀ c,Measurable (fun w => r w c))
    (hd : Measurable d) (S : ℝ≥0) (y v : ℝ) :
    MeasurableSet (shiftedRewardTailEvent r d S y v) :=
  (measurableSet_lt measurable_const (measurable_shifted_rewardRunningSquare r hr S)).inter
    (measurableSet_le (measurable_shifted_stationaryOccupation d hd S) measurable_const)

theorem measure_shiftedRewardTailEvent_le (r : ShiftedEnvironment dfix R → Choice → ℝ)
    (d : ShiftedEnvironment dfix R → ℝ) (hr : ∀ c,Measurable (fun w => r w c))
    (hd : Measurable d) (b y v : ℝ) (hy : 0<y) (hv : 0<v) (hb : 0≤b)
    (hbound : ∀ w c,|r w c|≤b)
    (hD : ∀ w,shiftedRewardRate (fun η c => (r η c)^2) w≤d w) (S : ℝ≥0) :
    shiftedAnnealedLaw dfix R (shiftedRewardTailEvent r d S y v)≤
      2*ENNReal.ofReal (Real.exp (-(y^2/(2*(v+b*y/3))))) := by
  let E := shiftedRewardTailEvent r d S y v
  have hE : MeasurableSet E := measurableSet_shiftedRewardTailEvent r d hr hd S y v
  change (annealedLaw dfix 0).prod (cellShiftLaw R) E≤_
  rw [Measure.prod_apply_symm hE]
  calc
    _ ≤ ∫⁻ θ : CellShift R,2*ENNReal.ofReal (Real.exp (-(y^2/(2*(v+b*y/3)))))
        ∂cellShiftLaw R := by
      apply lintegral_mono
      intro θ
      let B := (fun q : Environment dfix × WalkSpace => (q,θ)) ⁻¹' E
      have hB : MeasurableSet B := (measurable_id.prodMk measurable_const) hE
      change annealedLaw dfix 0 B≤_
      rw [annealedLaw,Measure.compProd_apply hB]
      simp_rw [quenchedKernel_apply]
      calc
        _ ≤ ∫⁻ ω : Environment dfix,2*ENNReal.ofReal (Real.exp (-(y^2/(2*(v+b*y/3)))))
            ∂environmentLaw dfix := by
          apply lintegral_mono
          intro ω
          refine (measure_mono ?_).trans (measure_compensatedReward_abs_max_le ω
            (fun x c => r (shiftedTranslate x (ω,θ)) c) b y v hy hv hb (fun x c => hbound _ _) S)
          intro z hz
          change ENNReal.ofReal (y^2)<rewardRunningSquare ω
            (fun x c => r (shiftedTranslate x (ω,θ)) c) S z ∧
            walkOccupation (fun x => d (shiftedTranslate x (ω,θ))) S z≤v at hz
          refine ⟨(rewardRunningSquare_gt_iff _ _ _ _ hy.le).mp hz.1,le_trans ?_ hz.2⟩
          unfold walkOccupation
          apply intervalIntegral.integral_mono_on S.coe_nonneg
          · exact (realizedJumpClock z.1).intervalIntegrable_subordinate
              (fun k => rewardRate ω (fun x c => (r (shiftedTranslate x (ω,θ)) c)^2)
                (walkState 0 z.2 k)) 0 S
          · exact (realizedJumpClock z.1).intervalIntegrable_subordinate
              (fun k => d (shiftedTranslate (walkState 0 z.2 k) (ω,θ))) 0 S
          · intro t ht
            change rewardRate ω (fun x c => (r (shiftedTranslate x (ω,θ)) c)^2)
              (continuousPath 0 z t)≤d (shiftedTranslate (continuousPath 0 z t) (ω,θ))
            rw [show rewardRate ω (fun x c => (r (shiftedTranslate x (ω,θ)) c)^2)
                (continuousPath 0 z t) =
                shiftedRewardRate (fun w c => (r w c)^2) (shiftedTranslate (continuousPath 0 z t) (ω,θ)) from
                shiftedRewardRate_translate (fun w c => (r w c)^2) (ω,θ) _]
            exact hD _
        _ = _ := by simp
    _ = _ := by simp

theorem measure_reversed_shiftedRewardTailEvent (r : ShiftedEnvironment dfix R → Choice → ℝ)
    (d : ShiftedEnvironment dfix R → ℝ) (hr : ∀ c,Measurable (fun w => r w c))
    (hd : Measurable d) (S : ℝ≥0) (y v : ℝ) :
    shiftedAnnealedLaw dfix R (reversedShiftedWalk S ⁻¹' shiftedRewardTailEvent r d S y v)=
      shiftedAnnealedLaw dfix R (shiftedRewardTailEvent r d S y v) := by
  let E := shiftedRewardTailEvent r d S y v
  let F : ShiftedWalkSpace dfix R → ℝ≥0∞ := E.indicator fun _ => 1
  have hE : MeasurableSet E := measurableSet_shiftedRewardTailEvent r d hr hd S y v
  have hF : Measurable F := measurable_const.indicator hE
  have hfinite (ω : Environment dfix) (z : WalkSpace) (θ : CellShift R) (hg : GoodGaps z.1)
      (N : ℕ) (hN : (realizedJumpClock z.1).count S=N) :
      F ((ω,completeWalk S (gapPrefix N z.1) (pathPrefix z.2 N)),θ)=F ((ω,z),θ) := by
    have he : ((ω,completeWalk S (gapPrefix N z.1) (pathPrefix z.2 N)),θ)∈E ↔ ((ω,z),θ)∈E := by
      simp only [E,shiftedRewardTailEvent,Set.mem_ofPred_eq,completeWalk_rewardRunningSquare S z hg N hN,
        completeWalk_occupation S z hg N hN]
    by_cases hz : ((ω,z),θ)∈E
    · simp [F,he.mpr hz,hz]
    · simp [F,he.not.mpr hz,hz]
  have h := lintegral_reversedShiftedWalk S F hF hfinite
  have he : (fun q : ShiftedWalkSpace dfix R => F (reversedShiftedWalk S q)) =
      (reversedShiftedWalk S ⁻¹' E).indicator fun _ => (1:ℝ≥0∞) := rfl
  rw [he,show F=E.indicator (fun _ => 1) from rfl,
    lintegral_indicator ((measurable_reversedShiftedWalk S) hE),lintegral_indicator hE,
    lintegral_const,lintegral_const,Measure.restrict_apply_univ,Measure.restrict_apply_univ,
    one_mul,one_mul] at h
  exact h

def shiftedCurrentReward (V : Axis → ShiftedEnvironment dfix R → ℝ)
    (w : ShiftedEnvironment dfix R) (c : Choice) : ℝ :=
  currentReward (fun i x => V i (shiftedTranslate x w)) 0 c

def shiftedCurrentDensity (V : Axis → ShiftedEnvironment dfix R → ℝ)
    (w : ShiftedEnvironment dfix R) : ℝ :=
  ∑ i : Axis, ((V i w)^2+(V i (shiftedTranslate (-unitVec i) w))^2)

omit [NeZero R] in
theorem shiftedCurrentReward_translate (V : Axis → ShiftedEnvironment dfix R → ℝ)
    (w : ShiftedEnvironment dfix R) (x : Lattice) (c : Choice) :
    shiftedCurrentReward V (shiftedTranslate x w) c=currentReward (fun i z => V i (shiftedTranslate z w)) x c := by
  unfold shiftedCurrentReward currentReward
  split
  · simp
  · simp [shiftedTranslate_comp,sub_eq_add_neg,add_comm]

theorem measurable_shiftedCurrentReward (V : Axis → ShiftedEnvironment dfix R → ℝ)
    (hV : ∀ i,Measurable (V i)) (c : Choice) : Measurable (fun w => shiftedCurrentReward V w c) := by
  unfold shiftedCurrentReward currentReward
  split
  · simpa using hV c.1
  · exact ((hV c.1).comp (measurePreserving_shiftedTranslate _).measurable).neg

theorem measurable_shiftedCurrentDensity (V : Axis → ShiftedEnvironment dfix R → ℝ)
    (hV : ∀ i,Measurable (V i)) : Measurable (shiftedCurrentDensity V) :=
  Finset.measurable_sum _ fun i _ => ((hV i).pow_const 2).add
    (((hV i).comp (measurePreserving_shiftedTranslate _).measurable).pow_const 2)

omit [NeZero R] in
theorem shiftedCurrentReward_abs_le (V : Axis → ShiftedEnvironment dfix R → ℝ) (b : ℝ)
    (hV : ∀ i w,|V i w|≤b) (w : ShiftedEnvironment dfix R) (c : Choice) :
    |shiftedCurrentReward V w c|≤b := by
  unfold shiftedCurrentReward currentReward
  split <;> simpa using hV c.1 _

omit [NeZero R] in
theorem shiftedCurrentReward_rate_le (V : Axis → ShiftedEnvironment dfix R → ℝ)
    (w : ShiftedEnvironment dfix R) :
    shiftedRewardRate (fun η c => (shiftedCurrentReward V η c)^2) w≤shiftedCurrentDensity V w := by
  have h := currentQuadraticRate_le w.1 (fun i x => V i (shiftedTranslate x w)) 0
  simpa [shiftedRewardRate,shiftedCurrentReward,shiftedCurrentDensity,currentDensity] using h

def shiftedReverse (w : ShiftedEnvironment dfix R) : ShiftedEnvironment dfix R :=
  (reverse w.1,w.2)

omit [NeZero R] in
theorem measurable_shiftedReverse : Measurable (shiftedReverse (dfix:=dfix) (R:=R)) :=
  (measurable_reverse.comp measurable_fst).prodMk measurable_snd

omit [NeZero R] in
@[simp] theorem shiftedReverse_reverse (w : ShiftedEnvironment dfix R) :
    shiftedReverse (shiftedReverse w)=w := by simp [shiftedReverse]

omit [NeZero R] in
theorem shiftedReverse_translate (x : Lattice) (w : ShiftedEnvironment dfix R) :
    shiftedReverse (shiftedTranslate x w)=shiftedTranslate x (shiftedReverse w) := rfl

omit [NeZero R] in
theorem shiftedCurrentDensity_reverse (V : Axis → ShiftedEnvironment dfix R → ℝ)
    (w : ShiftedEnvironment dfix R) :
    shiftedCurrentDensity (fun i η => V i (shiftedReverse η)) (shiftedReverse w)=
      shiftedCurrentDensity V w := by
  unfold shiftedCurrentDensity
  apply Finset.sum_congr rfl
  intro i hi
  simp only [shiftedReverse_translate,shiftedReverse_reverse]

/-- The original current divergence, including the independent shift. -/
def shiftedCurrentDivergence (V : Axis → ShiftedEnvironment dfix R → ℝ)
    (w : ShiftedEnvironment dfix R) : ℝ :=
  ∑ i : Axis, (V i (shiftedTranslate (-unitVec i) w)-V i w)

omit [NeZero R] in
theorem shiftedCurrentDivergence_translate (V : Axis → ShiftedEnvironment dfix R → ℝ)
    (w : ShiftedEnvironment dfix R) (x : Lattice) :
    shiftedCurrentDivergence V (shiftedTranslate x w)=
      -(∑ i : Axis,(V i (shiftedTranslate x w)-V i (shiftedTranslate (x-unitVec i) w))) := by
  unfold shiftedCurrentDivergence
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [shiftedTranslate_comp,show -unitVec i+x=x-unitVec i by abel,neg_sub]

/-- The manuscript's (curtail) for the independent uniform shift, with
the same constant as in the unshifted case. -/
theorem measure_shiftedCurrentDivergenceRunningTail_le (V : Axis → ShiftedEnvironment dfix R → ℝ)
    (hV : ∀ i,Measurable (V i)) (b x v : ℝ) (hb : 0≤b) (hx : 0<x) (hv : 0<v)
    (hbound : ∀ i w,|V i w|≤b) (S : ℝ≥0) :
    shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R |
      ENNReal.ofReal (x^2)<occupationRunningSquare
        (fun z => shiftedCurrentDivergence V (shiftedTranslate z (q.1.1,q.2))) S q.1.2 ∧
      walkOccupation (fun z => shiftedCurrentDensity V (shiftedTranslate z (q.1.1,q.2))) S q.1.2≤v}≤
        4*ENNReal.ofReal (Real.exp (-(x^2/(32*(v+b*x))))) := by
  let W : Axis → ShiftedEnvironment dfix R → ℝ := fun i w => V i (shiftedReverse w)
  let y := x/4
  have hy : 0<y := by positivity
  let E := shiftedRewardTailEvent (shiftedCurrentReward V) (shiftedCurrentDensity V) S y v
  let E' := shiftedRewardTailEvent (shiftedCurrentReward W) (shiftedCurrentDensity W) S y v
  let T := reversedShiftedWalk (R:=R) (dfix:=dfix) S
  have hW i : Measurable (W i) := (hV i).comp measurable_shiftedReverse
  have hboundW i w : |W i w|≤b := hbound i (shiftedReverse w)
  have hE := measure_shiftedRewardTailEvent_le (shiftedCurrentReward V)
    (shiftedCurrentDensity V) (measurable_shiftedCurrentReward V hV)
    (measurable_shiftedCurrentDensity V hV) b y v hy hv hb
    (shiftedCurrentReward_abs_le V b hbound) (shiftedCurrentReward_rate_le V) S
  have hE' := measure_shiftedRewardTailEvent_le (shiftedCurrentReward W)
    (shiftedCurrentDensity W) (measurable_shiftedCurrentReward W hW)
    (measurable_shiftedCurrentDensity W hW) b y v hy hv hb
    (shiftedCurrentReward_abs_le W b hboundW) (shiftedCurrentReward_rate_le W) S
  have hT : shiftedAnnealedLaw dfix R (T ⁻¹' E')=shiftedAnnealedLaw dfix R E' :=
    measure_reversed_shiftedRewardTailEvent _ _ (measurable_shiftedCurrentReward W hW)
      (measurable_shiftedCurrentDensity W hW) S y v
  have hq : ∀ᵐ q : Environment dfix × WalkSpace ∂annealedLaw dfix 0,
      ∀ a : ℚ,∀ k,(realizedJumpClock q.2.1).jumpTime k≠(min S (a:ℝ).toNNReal:ℝ) :=
    ae_all_iff.2 fun a => ae_no_fixed_jump_annealed (min S (a:ℝ).toNNReal:ℝ)
  have hmp := (measurePreserving_fst (μ:=annealedLaw dfix 0) (ν:=cellShiftLaw R)).quasiMeasurePreserving
  have hsub : ∀ᵐ q : ShiftedWalkSpace dfix R ∂shiftedAnnealedLaw dfix R,
      q∈{q : ShiftedWalkSpace dfix R |
        ENNReal.ofReal (x^2)<occupationRunningSquare
          (fun z => shiftedCurrentDivergence V (shiftedTranslate z (q.1.1,q.2))) S q.1.2 ∧
        walkOccupation (fun z => shiftedCurrentDensity V (shiftedTranslate z (q.1.1,q.2))) S q.1.2≤v} →
      q∈E∪T ⁻¹' E' := by
    filter_upwards [ae_good_shiftedAnnealed (dfix:=dfix) (R:=R),
      hmp.ae (ae_no_fixed_jump_annealed (dfix:=dfix) S),hmp.ae hq] with q hg hno hqt h
    by_contra! hnot
    have hn₁ : q∉E := fun hE => hnot (Or.inl hE)
    have hn₂ : T q∉E' := fun hE => hnot (Or.inr hE)
    obtain ⟨hmax,hdens⟩ := h
    let w : ShiftedEnvironment dfix R := (q.1.1,q.2)
    let X := continuousPath 0 q.1.2 S
    let w' : ShiftedEnvironment dfix R := ((T q).1.1,(T q).2)
    let U : Axis → Lattice → ℝ := fun i z => V i (shiftedTranslate z w)
    let U' : Axis → Lattice → ℝ := fun i z => U i (z+X)
    have hw : w'=shiftedReverse (shiftedTranslate X w) := rfl
    have hrW (z : Lattice) : shiftedReverse (shiftedTranslate z w')=shiftedTranslate (z+X) w := by
      rw [hw,← shiftedReverse_translate,shiftedReverse_reverse,shiftedTranslate_comp]
    have hrD (z : Lattice) : shiftedCurrentDensity W (shiftedTranslate z w')=
        shiftedCurrentDensity V (shiftedTranslate (z+X) w) := by
      rw [← hrW,← shiftedCurrentDensity_reverse V (shiftedReverse (shiftedTranslate z w')),
        shiftedReverse_reverse]
    have hdens' : walkOccupation (fun z => shiftedCurrentDensity W (shiftedTranslate z w'))
        S (T q).1.2≤v := by
      simp only [walkOccupation,hrD]
      have hh := integral_reversedWalk S q.1.2 hg hno
        (fun z => shiftedCurrentDensity V (shiftedTranslate z w)) S le_rfl
      simp only [sub_self] at hh
      exact hh.trans_le hdens
    have hA : rewardRunningSquare q.1.1 (currentReward U) S q.1.2≤ENNReal.ofReal (y^2) := by
      by_contra! ha
      apply hn₁
      refine ⟨?_,hdens⟩
      simpa only [shiftedCurrentReward_translate] using ha
    have hB : rewardRunningSquare (translate X (reverse q.1.1))
        (currentReward U') S (T q).1.2≤ENNReal.ofReal (y^2) := by
      by_contra! ha
      apply hn₂
      refine ⟨?_,hdens'⟩
      change ENNReal.ofReal (y^2)<rewardRunningSquare (T q).1.1
        (fun z c => shiftedCurrentReward W (shiftedTranslate z w') c) S (T q).1.2
      simp only [shiftedCurrentReward_translate]
      have heq (i : Axis) (z : Lattice) : W i (shiftedTranslate z w')=U' i z := by
        dsimp [W,U',U]
        rw [hrW]
      simp_rw [heq]
      exact ha
    have he : occupationRunningSquare (fun z => shiftedCurrentDivergence V (shiftedTranslate z w))
        S q.1.2=occupationRunningSquare (fun z => ∑ i : Axis,(U i z-U i (z-unitVec i))) S q.1.2 := by
      simp only [occupationRunningSquare,shiftedCurrentDivergence_translate,walkOccupation]
      simp_rw [intervalIntegral.integral_neg,neg_sq]
      rfl
    have hfb := occupationRunningSquare_current_le S q.1.1 q.1.2 hg hno hqt U
    change _≤3*rewardRunningSquare q.1.1 (currentReward U) S q.1.2+
      6*rewardRunningSquare (translate X (reverse q.1.1)) (currentReward U') S (T q).1.2 at hfb
    have hmax' : occupationRunningSquare
        (fun z => shiftedCurrentDivergence V (shiftedTranslate z w)) S q.1.2≤
        ENNReal.ofReal (x^2) := by
      rw [he]
      refine hfb.trans ((add_le_add (mul_le_mul_right hA _) (mul_le_mul_right hB _)).trans ?_)
      rw [← add_mul,show (3:ℝ≥0∞)+6=9 by norm_num,
        ← ENNReal.ofReal_ofNat (n:=9),← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [y]
      nlinarith [sq_nonneg x]
    exact (not_lt_of_ge hmax') hmax
  calc
    _ ≤ shiftedAnnealedLaw dfix R (E∪T ⁻¹' E') := measure_mono_ae hsub
    _ ≤ shiftedAnnealedLaw dfix R E+shiftedAnnealedLaw dfix R (T ⁻¹' E') := measure_union_le _ _
    _ ≤ 2*ENNReal.ofReal (Real.exp (-(y^2/(2*(v+b*y/3)))))+
        2*ENNReal.ofReal (Real.exp (-(y^2/(2*(v+b*y/3))))) := by
      rw [hT]
      exact add_le_add hE hE'
    _ ≤ _ := by
      rw [← add_mul,show (2:ℝ≥0∞)+2=4 by norm_num]
      apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have h₁ : 0<2*(v+b*y/3) := by positivity
      have h₃ : 0<32*(v+b*x/12) := by positivity
      have he : y^2/(2*(v+b*y/3))=x^2/(32*(v+b*x/12)) := by
        apply (div_eq_div_iff h₁.ne' h₃.ne').2
        dsimp [y]
        ring
      rw [he]
      apply neg_le_neg
      apply div_le_div_of_nonneg_left (sq_nonneg x) h₃
      nlinarith

end OrientedLines
