module
public import OrientedLines.Model.RewardInterpolation
public import OrientedLines.Model.PathSpaceMeasurability
public import OrientedLines.Path.SkorokhodApproximation

/-! # Path regularity, smoothing and small jumps of the dyadic martingales -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Finset WithLp
open scoped ENNReal NNReal Topology OrientedLines
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

variable {dfix R : ℕ} [NeZero R]

theorem rightContinuous_compensatedReward (ω : Environment dfix) (r : Lattice→Choice→ℝ)
    (z : WalkSpace) (t : ℝ≥0) :
    ContinuousWithinAt (fun u=>compensatedReward ω r u z) (Ioi t) t := by
  let A (n : ℕ) := ∑ k∈Finset.range n,r (walkState 0 z.2 k) (z.2 k)
  let X := (realizedJumpClock z.1).subordinatePath A
  have h := X.rightContinuous t
  have he : (fun u=>compensatedReward ω r u z)=(fun u=>X u-walkOccupation (rewardRate ω r) u z) := by
    funext u; simp [X,A,compensatedReward,walkRewardSum]
  rw [he]
  exact h.sub (continuous_walkOccupation (rewardRate ω r) z).continuousAt.continuousWithinAt

theorem exists_leftLimit_compensatedReward (ω : Environment dfix) (r : Lattice→Choice→ℝ)
    (z : WalkSpace) (t : ℝ≥0) :
    ∃ l,Tendsto (fun u=>compensatedReward ω r u z) (𝓝[<]t) (𝓝 l) := by
  let A (n : ℕ) := ∑ k∈Finset.range n,r (walkState 0 z.2 k) (z.2 k)
  let X := (realizedJumpClock z.1).subordinatePath A
  obtain ⟨l,hl⟩ := X.leftLimit t
  have he : (fun u=>compensatedReward ω r u z)=(fun u=>X u-walkOccupation (rewardRate ω r) u z) := by
    funext u; simp [X,A,compensatedReward,walkRewardSum]
  rw [he]
  exact ⟨l-walkOccupation (rewardRate ω r) t z,hl.sub (continuous_walkOccupation (rewardRate ω r) z).continuousAt.continuousWithinAt⟩

theorem mixedMartingale_jump_four_le (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (s a T : ℝ) (S : ℝ≥0) (q : ShiftedWalkSpace dfix R) (hgood : GoodGaps q.1.2.1)
    (t : ℝ≥0) (ht₀ : 0<t) (ht : t≤S) :
    ENNReal.ofReal ((∑ i : Axis,(mixedMartingale κ s a T (q.1.1,q.2) i t q.1.2-
      (fun v=>mixedMartingale κ s a T (q.1.1,q.2) i v q.1.2).leftLim t)^2)^2)≤
      mixedVectorJumpFourth κ s a T S q := by
  let c := realizedJumpClock q.1.2.1
  by_cases hj : ∃ n : ℕ,(t:ℝ)=c.jumpTime n
  · obtain ⟨n,hn⟩ := hj
    have hte : t=(c.jumpTime n).toNNReal := by apply NNReal.eq; rw [hn,Real.coe_toNNReal _ (by rw [←hn]; positivity)]
    have he (i : Axis) : mixedMartingale κ s a T (q.1.1,q.2) i t q.1.2-
        (fun v=>mixedMartingale κ s a T (q.1.1,q.2) i v q.1.2).leftLim t =
        mixedNormalizedReward κ s a T (shiftedEnvAtJump n q) (q.1.2.2 n) i := by
      rw [hte]
      exact compensatedReward_sub_leftLim_at_jump _ _ _ _
    simp_rw [he]
    have hjump : jumpDuring 0 S n q.1.2.1=1 := by
      have he' : c.jumpTime n=arrivalTime q.1.2.1 n := by
        dsimp [c];rw [realizedJumpClock_of_good _ hgood,goodJumpClock_jumpTime]
      rw [jumpDuring,←he',←hn]
      simp [Set.indicator,ht₀,ht]
    have h := ENNReal.le_tsum (f:=fun k=>ENNReal.ofReal ((∑ i : Axis,
      (mixedNormalizedReward κ s a T (shiftedEnvAtJump k q) (q.1.2.2 k) i)^2)^2)*
      jumpDuring 0 S k q.1.2.1) n
    rw [hjump,mul_one] at h
    exact h
  · have he (i : Axis) : mixedMartingale κ s a T (q.1.1,q.2) i t q.1.2-
        (fun v=>mixedMartingale κ s a T (q.1.1,q.2) i v q.1.2).leftLim t=0 := by
      have hc : ContinuousAt (fun v=>mixedMartingale κ s a T (q.1.1,q.2) i v q.1.2) t :=
        continuousAt_compensatedReward_of_not_jump _ _ _ t ht₀ (fun n hn=>hj ⟨n,hn⟩)
      rw [hc.continuousWithinAt.leftLim_eq,sub_self]
    simp [he]

omit [NeZero R] in
noncomputable def dyadicSmoothMartingale (hd : dfix=2∨dfix=3) (A n : ℕ)
    (ω : Environment dfix) (θ : DyadicShiftFamily) (z : WalkSpace) : C(ℝ≥0,EuclideanSpace ℝ Axis) :=
  let T := (2:ℝ)^n
  let l := mixedCutoffIndex A T
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let κ := multiplierPlaquette (dyadicMultipliers dfix
    (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  ⟨fun t=>toLp 2 (fun i=>smoothMixedMartingale (R:=R) κ s a T (ω,θ l) i (T.toNNReal*t) z),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i=>
      (continuous_smoothMixedMartingale κ s a T (ω,θ l) i z).comp (continuous_const.mul continuous_id))⟩

omit [NeZero R] in
theorem measurable_dyadicSmoothMartingale (hd : dfix=2∨dfix=3) (A n : ℕ)
    (ω : Environment dfix) (θ : DyadicShiftFamily) :
    Measurable (dyadicSmoothMartingale hd A n ω θ) := by
  apply measurable_halfLine_of_eval
  intro t
  unfold dyadicSmoothMartingale
  dsimp only [ContinuousMap.coe_mk]
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ fun i=>measurable_smoothMixedMartingale _ _ _ _ _ _ _)

omit [NeZero R] in
noncomputable def dyadicJumpFourth (hd : dfix=2∨dfix=3) (A n : ℕ) (m : ℝ≥0)
    (ω : Environment dfix) (θ : DyadicShiftFamily) (z : WalkSpace) : ℝ≥0∞ :=
  let T := (2:ℝ)^n
  let l := mixedCutoffIndex A T
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let κ := multiplierPlaquette (dyadicMultipliers dfix
    (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  mixedVectorJumpFourth (R:=R) κ s a T (T.toNNReal*m) ((ω,z),θ l)

omit [NeZero R] in
theorem measurable_dyadicJumpFourth (hd : dfix=2∨dfix=3) (A n : ℕ) (m : ℝ≥0)
    (ω : Environment dfix) (θ : DyadicShiftFamily) : Measurable (dyadicJumpFourth hd A n m ω θ) := by
  unfold dyadicJumpFourth
  exact (measurable_mixedVectorJumpFourth _ (measurable_multiplierPlaquette _) _ _ _ _).comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const)

omit [NeZero R] in
theorem dyadicSmoothMartingale_error_four_le (hd : dfix=2∨dfix=3) (A n : ℕ)
    (m : ℝ≥0) (ω : Environment dfix) (θ : DyadicShiftFamily) (z : WalkSpace)
    (hgood : GoodGaps z.1) (t : ℝ≥0) (ht : t≤m) :
    ENNReal.ofReal ((∑ i : Axis,(dyadicMixedMartingale hd A n ω θ i (((2:ℝ)^n).toNNReal*t) z-
      dyadicSmoothMartingale hd A n ω θ z t i)^2)^2)≤dyadicJumpFourth hd A n m ω θ z := by
  unfold dyadicMixedMartingale dyadicSmoothMartingale dyadicJumpFourth
  exact mixedMartingale_smooth_error_four_le _ _ _ _ _ ((ω,z),_) hgood _ (mul_le_mul_of_nonneg_left ht (by positivity))

end OrientedLines
