module

public import OrientedLines.Model.StationaryRewardSquare
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Quadratic variation of the compensated jump sums -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal Topology

namespace OrientedLines

variable {dfix : ℕ}

/-- Equally spaced times between s and t, with n+1 intervals. -/
noncomputable def rewardPartitionTime (s t : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  s + (k:ℝ≥0)*((t-s)/(n+1:ℕ))

theorem rewardPartitionTime_zero (s t : ℝ≥0) (n : ℕ) :
    rewardPartitionTime s t n 0=s := by simp [rewardPartitionTime]

theorem rewardPartitionTime_end (s t : ℝ≥0) (hst : s≤t) (n : ℕ) :
    rewardPartitionTime s t n (n+1)=t := by
  unfold rewardPartitionTime
  have h : ((n+1:ℕ):ℝ≥0) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ h,add_tsub_cancel_of_le hst]

theorem monotone_rewardPartitionTime (s t : ℝ≥0) (n : ℕ) :
    Monotone (rewardPartitionTime s t n) := by
  intro i j hij
  unfold rewardPartitionTime
  gcongr

theorem rewardPartitionTime_sub (s t : ℝ≥0) (hst : s≤t) (n k : ℕ) :
    (rewardPartitionTime s t n (k+1):ℝ) - (rewardPartitionTime s t n k:ℝ) =
      ((t:ℝ)-s)/(n+1:ℕ) := by
  simp only [rewardPartitionTime,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_div,
    NNReal.coe_sub hst,NNReal.coe_natCast,Nat.cast_add,Nat.cast_one,NNReal.coe_one]
  ring

theorem tendsto_rewardPartition_mesh (s t : ℝ≥0) :
    Tendsto (fun n : ℕ => ((t:ℝ)-s)/(n+1:ℕ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => ((n:ℝ)+1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_zero,Function.comp_apply] using
    (tendsto_const_nhds (x := ((t:ℝ)-s))).mul (tendsto_inv_atTop_zero.comp hn)

/-- The finite sum of squared increments of a real-valued path. -/
noncomputable def rewardPartitionSquares (F : ℝ≥0 → ℝ) (s t : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), (F (rewardPartitionTime s t n (k+1)) -
    F (rewardPartitionTime s t n k))^2

theorem sum_rewardPartition_sub (F : ℝ≥0 → ℝ) (s t : ℝ≥0) (hst : s≤t) (n : ℕ) :
    (∑ k ∈ range (n+1), (F (rewardPartitionTime s t n (k+1)) -
      F (rewardPartitionTime s t n k))) = F t-F s := by
  rw [Finset.sum_range_sub (fun k => F (rewardPartitionTime s t n k)),
    rewardPartitionTime_zero,rewardPartitionTime_end s t hst]

/-- On a compact interval a strictly increasing jump clock has a positive
minimum distance between successive jumps. -/
theorem exists_clock_min_gap (c : JumpClock) (t : ℝ) :
    ∃ δ : ℝ,0<δ ∧ ∀ k < c.count t, δ ≤ c.jumpTime (k+1)-c.jumpTime k := by
  let f (k : ℕ) := c.jumpTime (k+1)-c.jumpTime k
  have hf (k : ℕ) : 0<f k := sub_pos.mpr (c.strictMono (Nat.lt_succ_self k))
  let S := range (c.count t+1)
  have hne : S.Nonempty := by simp [S]
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image S f hne
  refine ⟨f k,hf k,?_⟩
  intro j hj
  exact hmin j (mem_range.mpr (Nat.lt_succ_of_lt hj))

theorem count_subinterval_le_one (c : JumpClock) {a b t δ : ℝ}
    (hbt : b≤t) (hδ : ∀ k < c.count t,δ≤c.jumpTime (k+1)-c.jumpTime k)
    (hab : b-a<δ) :
    c.count b≤c.count a+1 := by
  by_contra! h
  have h₁ : a<c.jumpTime (c.count a) := c.lt_jumpTime_count a
  have h₂ : c.jumpTime (c.count a+1)≤b := c.jumpTime_le_of_lt_count h
  have h₃ : c.count a<c.count t := by
    have hmon := c.monotone_count hbt
    omega
  have h₄ := hδ (c.count a) h₃
  linarith

/-- Eventually each interval of the partition contains at most one jump. -/
theorem eventually_partition_count_le_one (c : JumpClock) (s t : ℝ≥0) (hst : s≤t) :
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ range (n+1),
      c.count (rewardPartitionTime s t n (k+1)) ≤
        c.count (rewardPartitionTime s t n k)+1 := by
  obtain ⟨δ,hδ,hgap⟩ := exists_clock_min_gap c t
  filter_upwards [(tendsto_rewardPartition_mesh s t).eventually_lt_const hδ] with n hn k hk
  refine count_subinterval_le_one c (t:=(t:ℝ)) (δ:=δ) ?_ hgap ?_
  · have h : rewardPartitionTime s t n (k+1) ≤ rewardPartitionTime s t n (n+1) :=
      monotone_rewardPartitionTime s t n (Nat.succ_le_of_lt (mem_range.mp hk))
    rw [rewardPartitionTime_end s t hst] at h
    exact_mod_cast h
  · rw [rewardPartitionTime_sub s t hst]
    exact hn

/-- If an interval contains at most one jump, its squared jump-sum increment
is exactly the increment of the squared marked sum. -/
theorem walkRewardSum_increment_sq (r : Lattice → Choice → ℝ) {s t : ℝ≥0}
    (hst : s≤t) (z : WalkSpace)
    (h : (realizedJumpClock z.1).count t≤(realizedJumpClock z.1).count s+1) :
    (walkRewardSum r t z-walkRewardSum r s z)^2 =
      walkRewardSum (fun x c => (r x c)^2) t z -
        walkRewardSum (fun x c => (r x c)^2) s z := by
  let c := realizedJumpClock z.1
  have hm : c.count s≤c.count t := c.monotone_count (show (s:ℝ)≤t from hst)
  rw [walkRewardSum_sub_eq r hst,walkRewardSum_sub_eq _ hst]
  change (∑ n ∈ Ico (c.count s) (c.count t),r (walkState 0 z.2 n) (z.2 n))^2 =
    ∑ n ∈ Ico (c.count s) (c.count t),(r (walkState 0 z.2 n) (z.2 n))^2
  have he : c.count t=c.count s ∨ c.count t=c.count s+1 := by
    change c.count t≤c.count s+1 at h
    omega
  rcases he with he|he
  · simp [he]
  · simp [he,Nat.Ico_succ_singleton]

theorem eventually_rewardPartitionSquares_jump (r : Lattice → Choice → ℝ)
    (s t : ℝ≥0) (hst : s≤t) (z : WalkSpace) :
    ∀ᶠ n : ℕ in atTop,
      rewardPartitionSquares (fun u => walkRewardSum r u z) s t n =
        walkRewardSum (fun x c => (r x c)^2) t z -
          walkRewardSum (fun x c => (r x c)^2) s z := by
  let r₂ : Lattice → Choice → ℝ := fun x c => (r x c)^2
  filter_upwards [eventually_partition_count_le_one (realizedJumpClock z.1) s t hst] with n hn
  let P := rewardPartitionTime s t n
  change (∑ k ∈ range (n+1), (walkRewardSum r (P (k+1)) z - walkRewardSum r (P k) z)^2) =
    walkRewardSum r₂ t z-walkRewardSum r₂ s z
  have he (k : ℕ) (hk : k ∈ range (n+1)) :
      (walkRewardSum r (P (k+1)) z - walkRewardSum r (P k) z)^2 =
      walkRewardSum r₂ (P (k+1)) z - walkRewardSum r₂ (P k) z :=
    walkRewardSum_increment_sq r (monotone_rewardPartitionTime s t n (Nat.le_succ k)) z (hn k hk)
  rw [Finset.sum_congr rfl he]
  exact sum_rewardPartition_sub (fun u => walkRewardSum r₂ u z) s t hst n


theorem abs_walkRewardSum_sub_le (r : Lattice → Choice → ℝ) {s t : ℝ≥0}
    (hst : s≤t) (z : WalkSpace) :
    |walkRewardSum r t z-walkRewardSum r s z| ≤
      walkRewardSum (fun x c => |r x c|) t z-walkRewardSum (fun x c => |r x c|) s z := by
  rw [walkRewardSum_sub_eq r hst,walkRewardSum_sub_eq _ hst]
  exact Finset.abs_sum_le_sum_abs _ _

theorem abs_rewardRate_le (ω : Environment dfix) (r : Lattice → Choice → ℝ) (x : Lattice) :
    |rewardRate ω r x| ≤ rewardRate ω (fun y c => |r y c|) x := by
  unfold rewardRate
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg (jumpRate_nonneg _ _ _),le_refl]

theorem abs_walkOccupation_rewardRate_sub_le (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    {s t : ℝ≥0} (hst : s≤t) (z : WalkSpace) :
    |walkOccupation (rewardRate ω r) t z-walkOccupation (rewardRate ω r) s z| ≤
      walkOccupation (rewardRate ω (fun x c => |r x c|)) t z-
        walkOccupation (rewardRate ω (fun x c => |r x c|)) s z := by
  rw [walkOccupation_sub_eq,walkOccupation_sub_eq]
  have hab : (s:ℝ)≤t := hst
  have hi (f : Lattice → ℝ) :
      IntervalIntegrable (fun u => f (continuousPath 0 z u)) volume s t :=
    (realizedJumpClock z.1).intervalIntegrable_subordinate (f ∘ walkState 0 z.2) s t
  calc
    _ ≤ ∫ u in (s:ℝ)..t, |rewardRate ω r (continuousPath 0 z u)| := by
      simpa only [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_integral_norm
        (f:=fun u => rewardRate ω r (continuousPath 0 z u)) (μ:=volume) hab)
    _ ≤ _ := intervalIntegral.integral_mono hab (hi (fun x => |rewardRate ω r x|))
      (hi (rewardRate ω (fun x c => |r x c|))) (fun u => abs_rewardRate_le ω r _)

/-- The occupation integral is Lipschitz on every bounded time interval,
with a constant depending only on the finite visited path. -/
theorem exists_walkOccupation_lipschitz (f : Lattice → ℝ) (T : ℝ≥0) (z : WalkSpace) :
    ∃ C : ℝ,0≤C ∧ ∀ s t : ℝ≥0, s≤t → t≤T →
      |walkOccupation f t z-walkOccupation f s z| ≤ C*((t:ℝ)-s) := by
  let c := realizedJumpClock z.1
  let C := ∑ k ∈ range (c.count T+1), |f (walkState 0 z.2 k)|
  refine ⟨C,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro s t hst ht
  have hab : (s:ℝ)≤t := hst
  rw [walkOccupation_sub_eq]
  have h : ∀ u∈uIoc (s:ℝ) t, ‖f (continuousPath 0 z u)‖≤C := by
    intro u hu
    rw [uIoc_of_le hab] at hu
    have huT : u≤(T:ℝ) := hu.2.trans ht
    have hcount := c.monotone_count huT
    rw [Real.norm_eq_abs,continuousPath]
    exact Finset.single_le_sum (fun k _ => abs_nonneg (f (walkState 0 z.2 k)))
      (mem_range.mpr (Nat.lt_succ_of_le hcount))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using
    intervalIntegral.norm_integral_le_of_norm_le_const h

/-- A deterministic upper bound on squared partition increments, in terms of
a nondecreasing majorant of the absolute increments. -/
theorem rewardPartitionSquares_le (F A : ℝ≥0 → ℝ) (s t : ℝ≥0) (hst : s≤t)
    (hA : ∀ u v : ℝ≥0, u≤v → |F v-F u|≤A v-A u) (n : ℕ) :
    rewardPartitionSquares F s t n ≤ (A t-A s)^2 := by
  let P := rewardPartitionTime s t n
  have h (k : ℕ) := hA (P k) (P (k+1)) (monotone_rewardPartitionTime s t n (Nat.le_succ k))
  unfold rewardPartitionSquares
  calc
    _ ≤ ∑ k ∈ range (n+1), (A (P (k+1))-A (P k))^2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← sq_abs (F (P (k+1))-F (P k))]
      exact pow_le_pow_left₀ (abs_nonneg _) (h k) 2
    _ ≤ (∑ k ∈ range (n+1), (A (P (k+1))-A (P k)))^2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => (abs_nonneg _).trans (h k)
    _ = _ := by rw [sum_rewardPartition_sub A s t hst n]

private theorem abs_sub_sq_sub_sq_le (j h : ℝ) :
    |(j-h)^2-j^2| ≤ |h| * (2 * |j| + |h|) := by
  rw [show (j-h)^2-j^2=h*(h-2*j) by ring,abs_mul]
  gcongr
  calc
    _ ≤ |h|+|2*j| := abs_sub _ _
    _ = _ := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; ring

/-- Squared increments of a pure jump sum are unaffected in the limit of fine
partitions by subtraction of a Lipschitz occupation integral. -/
theorem tendsto_rewardPartitionSquares_sub (J H A B : ℝ≥0 → ℝ)
    (s t : ℝ≥0) (hst : s≤t)
    (hA : ∀ u v : ℝ≥0, u≤v → |J v-J u|≤A v-A u)
    (hB : ∀ u v : ℝ≥0, u≤v → |H v-H u|≤B v-B u)
    (C : ℝ) (hC : 0≤C)
    (hH : ∀ u v : ℝ≥0, u≤v → v≤t → |H v-H u|≤C*((v:ℝ)-u)) :
    Tendsto (fun n : ℕ => rewardPartitionSquares (fun u => J u-H u) s t n -
      rewardPartitionSquares J s t n) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simp only [sub_zero,Real.norm_eq_abs]
  let D (n : ℕ) := C*(((t:ℝ)-s)/(n+1:ℕ))
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=C)).mul (tendsto_rewardPartition_mesh s t)
  apply squeeze_zero (fun _ => abs_nonneg _) _ (show Tendsto
      (fun n => D n*(2*(A t-A s)+(B t-B s))) atTop (𝓝 0) from by
        simpa only [zero_mul] using hD.mul (tendsto_const_nhds (x:=2*(A t-A s)+(B t-B s))))
  intro n
  let P := rewardPartitionTime s t n
  let j (k : ℕ) := J (P (k+1))-J (P k)
  let h (k : ℕ) := H (P (k+1))-H (P k)
  let a (k : ℕ) := A (P (k+1))-A (P k)
  let b (k : ℕ) := B (P (k+1))-B (P k)
  have hm (k : ℕ) : P k≤P (k+1) := monotone_rewardPartitionTime s t n (Nat.le_succ k)
  have hja (k : ℕ) : |j k|≤a k := hA _ _ (hm k)
  have hhb (k : ℕ) : |h k|≤b k := hB _ _ (hm k)
  have hd (k : ℕ) (hk : k∈range (n+1)) : |h k|≤D n := by
    have hle : P (k+1)≤t := by
      have h := monotone_rewardPartitionTime s t n (Nat.succ_le_of_lt (mem_range.mp hk))
      rwa [rewardPartitionTime_end s t hst] at h
    have h' := hH _ _ (hm k) hle
    dsimp only [P] at h'
    rw [rewardPartitionTime_sub s t hst] at h'
    exact h'
  have he : rewardPartitionSquares (fun u => J u-H u) s t n -
      rewardPartitionSquares J s t n = ∑ k ∈ range (n+1), ((j k-h k)^2-(j k)^2) := by
    unfold rewardPartitionSquares
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [j,h,P]
    ring
  rw [he]
  calc
    _ ≤ ∑ k ∈ range (n+1), |(j k-h k)^2-(j k)^2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (n+1), D n*(2*a k+b k) := by
      refine Finset.sum_le_sum fun k hk => (abs_sub_sq_sub_sq_le _ _).trans ?_
      have hDn : 0≤D n := mul_nonneg hC (div_nonneg (sub_nonneg.mpr (show (s:ℝ)≤t from hst)) (by positivity))
      exact mul_le_mul (hd k hk) (by linarith [hja k,hhb k]) (add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _)) hDn
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
      change D n*(2*(∑ k ∈ range (n+1), (A (P (k+1))-A (P k)))+
        ∑ k ∈ range (n+1), (B (P (k+1))-B (P k))) = _
      rw [sum_rewardPartition_sub A s t hst n,sum_rewardPartition_sub B s t hst n]

/-- The quadratic variation of the compensated jump reward along these
partitions converges, path by path, to the sum of the squared jump rewards. -/
theorem tendsto_rewardPartitionSquares_compensated (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (s t : ℝ≥0) (hst : s≤t) (z : WalkSpace) :
    Tendsto (fun n : ℕ => rewardPartitionSquares (fun u => compensatedReward ω r u z) s t n)
      atTop (𝓝 (walkRewardSum (fun x c => (r x c)^2) t z -
        walkRewardSum (fun x c => (r x c)^2) s z)) := by
  let J := fun u => walkRewardSum r u z
  let H := fun u => walkOccupation (rewardRate ω r) u z
  let A := fun u => walkRewardSum (fun x c => |r x c|) u z
  let B := fun u => walkOccupation (rewardRate ω (fun x c => |r x c|)) u z
  obtain ⟨C,hC,hLip⟩ := exists_walkOccupation_lipschitz (rewardRate ω r) t z
  have hdiff := tendsto_rewardPartitionSquares_sub J H A B s t hst
    (fun u v huv => abs_walkRewardSum_sub_le r huv z)
    (fun u v huv => abs_walkOccupation_rewardRate_sub_le ω r huv z) C hC hLip
  have hj := eventually_rewardPartitionSquares_jump r s t hst z
  have hjT : Tendsto (fun n => rewardPartitionSquares J s t n) atTop
      (𝓝 (walkRewardSum (fun x c => (r x c)^2) t z -
        walkRewardSum (fun x c => (r x c)^2) s z)) :=
    tendsto_const_nhds.congr' (hj.mono fun _ h => h.symm)
  have h := hdiff.add hjT
  simpa only [sub_add_cancel,zero_add,compensatedReward,J,H] using h


/-- An increasing bound for the total variation of the compensated reward. -/
noncomputable def rewardVariationBound (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (t : ℝ≥0) (z : WalkSpace) : ℝ :=
  walkRewardSum (fun x c => |r x c|) t z +
    walkOccupation (rewardRate ω (fun x c => |r x c|)) t z

theorem rewardVariationBound_nonneg (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (t : ℝ≥0) (z : WalkSpace) : 0≤rewardVariationBound ω r t z := by
  unfold rewardVariationBound
  have hJ := walkRewardSum_mono (fun x c => |r x c|) (fun _ _ => abs_nonneg _)
    (show (0:ℝ≥0)≤t from bot_le) z
  have hH := walkOccupation_mono (rewardRate ω (fun x c => |r x c|))
    (rewardRate_nonneg ω _ (fun _ _ => abs_nonneg _)) (show (0:ℝ≥0)≤t from bot_le) z
  rw [walkRewardSum_zero] at hJ
  rw [walkOccupation_zero] at hH
  exact add_nonneg hJ hH

theorem abs_compensatedReward_sub_le (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    {s t : ℝ≥0} (hst : s≤t) (z : WalkSpace) :
    |compensatedReward ω r t z-compensatedReward ω r s z| ≤
      rewardVariationBound ω r t z-rewardVariationBound ω r s z := by
  unfold compensatedReward rewardVariationBound
  have H := abs_sub (walkRewardSum r t z-walkRewardSum r s z)
    (walkOccupation (rewardRate ω r) t z-walkOccupation (rewardRate ω r) s z)
  have hJ := abs_walkRewardSum_sub_le r hst z
  have hH := abs_walkOccupation_rewardRate_sub_le ω r hst z
  have he : walkRewardSum r t z - walkOccupation (rewardRate ω r) t z -
      (walkRewardSum r s z - walkOccupation (rewardRate ω r) s z) =
      (walkRewardSum r t z-walkRewardSum r s z)-
        (walkOccupation (rewardRate ω r) t z-walkOccupation (rewardRate ω r) s z) := by ring
  rw [he]
  linarith

theorem rewardPartitionSquares_compensated_le (ω : Environment dfix)
    (r : Lattice → Choice → ℝ) (s t : ℝ≥0) (hst : s≤t) (n : ℕ) (z : WalkSpace) :
    rewardPartitionSquares (fun u => compensatedReward ω r u z) s t n ≤
      (rewardVariationBound ω r t z)^2 := by
  refine (rewardPartitionSquares_le (fun u => compensatedReward ω r u z)
    (fun u => rewardVariationBound ω r u z) s t hst
    (fun u v huv => abs_compensatedReward_sub_le ω r huv z) n).trans ?_
  have h := abs_compensatedReward_sub_le ω r hst z
  apply pow_le_pow_left₀ ((abs_nonneg _).trans h) _ 2
  linarith [rewardVariationBound_nonneg ω r s z]

section Martingale

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {M : ℝ≥0 → Ω → ℝ}

/-- Conditional orthogonality of a martingale increment to its initial value,
in the form needed for the partition calculation. -/
theorem setIntegral_martingale_sq_increment (hM : Martingale M ℱ μ)
    (hI : ∀ t,MemLp (M t) 2 μ) {u v : ℝ≥0} (huv : u≤v)
    {A : Set Ω} (hA : MeasurableSet[ℱ u] A) :
    (∫ z in A, (M v z-M u z)^2 ∂μ) =
      (∫ z in A, (M v z)^2 ∂μ) - ∫ z in A, (M u z)^2 ∂μ := by
  have hprod : Integrable (M u * M v) μ := (hI u).integrable_mul (hI v)
  have hcond := condExp_mul_of_stronglyMeasurable_left (m:=ℱ u) (hM.stronglyAdapted u)
    hprod (hM.integrable v)
  have heq : μ[M u * M v | ℱ u] =ᵐ[μ] fun z => (M u z)^2 := by
    filter_upwards [hcond,hM.condExp_ae_eq huv] with z hz1 hz2
    simp only [Pi.mul_apply] at hz1
    rw [hz1,hz2,pow_two]
  have hcross : (∫ z in A, M u z*M v z ∂μ) = ∫ z in A,(M u z)^2 ∂μ := by
    change (∫ z in A, (M u*M v) z ∂μ) = _
    rw [← setIntegral_condExp (ℱ.le u) hprod hA]
    exact setIntegral_congr_ae (ℱ.le u _ hA) (heq.mono fun z hz _ => hz)
  have hv := (hI v).integrable_sq.integrableOn (s:=A)
  have hu := (hI u).integrable_sq.integrableOn (s:=A)
  have hprod' : IntegrableOn (fun z => 2*(M u z*M v z)) A μ := (hprod.const_mul 2).integrableOn
  calc
    _ = ∫ z in A, ((M v z)^2+(M u z)^2)-2*(M u z*M v z) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by ring
    _ = _ := by
      change (∫ z in A, ((fun x => M v x^2)+(fun x => M u x^2)) z-2*(M u z*M v z) ∂μ) = _
      rw [integral_sub (hv.add hu) hprod']
      simp only [Pi.add_apply]
      rw [integral_add hv hu,integral_const_mul,hcross]
      ring

/-- The conditional expected sum of squared increments telescopes to the
difference of the second moments. -/
theorem setIntegral_martingale_partitionSquares (hM : Martingale M ℱ μ)
    (hI : ∀ t,MemLp (M t) 2 μ) {s t : ℝ≥0} (hst : s≤t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) (n : ℕ) :
    (∫ z in A, rewardPartitionSquares (fun u => M u z) s t n ∂μ) =
      (∫ z in A,(M t z)^2 ∂μ) - ∫ z in A,(M s z)^2 ∂μ := by
  let P := rewardPartitionTime s t n
  unfold rewardPartitionSquares
  have hInt (k : ℕ) : Integrable (fun z => (M (P (k+1)) z-M (P k) z)^2) (μ.restrict A) :=
    ((hI _).sub (hI _)).integrable_sq.integrableOn
  rw [integral_finsetSum _ (fun k _ => hInt k)]
  have he (k : ℕ) (hk : k ∈ range (n+1)) :
      (∫ z in A,(M (P (k+1)) z-M (P k) z)^2 ∂μ) =
        (∫ z in A,(M (P (k+1)) z)^2 ∂μ) - ∫ z in A,(M (P k) z)^2 ∂μ := by
    have hs : s≤P k := by
      have hh := monotone_rewardPartitionTime s t n (Nat.zero_le k)
      rwa [rewardPartitionTime_zero] at hh
    exact setIntegral_martingale_sq_increment hM hI
      (monotone_rewardPartitionTime s t n (Nat.le_succ k)) (ℱ.mono hs _ hA)
  rw [Finset.sum_congr rfl he]
  exact sum_rewardPartition_sub (fun u => ∫ z in A,(M u z)^2 ∂μ) s t hst n

end Martingale

end OrientedLines
