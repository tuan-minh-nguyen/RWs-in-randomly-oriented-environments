module

public import OrientedLines.Model.OneDirectionJumpCovariance
public import OrientedLines.Model.SkeletonRewards

/-!
# The corrected martingale on the actual quenched jump skeleton

The walk equals the corrected martingale minus the corrector increment plus
a sum of low-frequency drift values. Conditional covariances refer to the
martingale increments for the original choices, not a surrogate chain.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set OrientedLines.Analysis
open scoped ENNReal
namespace OrientedLines

theorem choicePMF_translate (ω : Environment 1) (x : Lattice) :
    choicePMF ω x = choicePMF (translate x ω) 0 := by
  ext c
  rw [choicePMF_apply, choicePMF_apply, jumpRate_translate, add_zero]

/-- The corrected, conditionally centred martingale on the original jump skeleton. -/
noncomputable def correctedSkeletonMartingale (u : Environment 1 → ℝ) (ω : Environment 1)
    (i : Axis) : ℕ → Skeleton → ℝ :=
  skeletonRewardMartingale ω (fun x c => correctedJump u (translate x ω) c i)

theorem correctedSkeletonMartingale_isMartingale (u : Environment 1 → ℝ) (ω : Environment 1)
    (i : Axis) :
    Martingale (correctedSkeletonMartingale u ω i) skeletonFiltration (skeletonLaw ω 0) :=
  martingale_skeletonReward ω _

private theorem ae_all_translate {p : Environment 1 → Prop}
    (hp : ∀ᵐ ω ∂environmentLaw 1, p ω) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice, p (translate x ω) :=
  ae_all_iff.2 fun x => (measurePreserving_translate (dfix := 1) x).quasiMeasurePreserving.ae hp

private theorem sum_correctedSkeletonReward (u : Environment 1 → ℝ) (ω : Environment 1)
    (i : Axis) (n : ℕ) (C : Skeleton) :
    (∑ k ∈ Finset.range n, correctedJump u (translate (walkState 0 C k) ω) (C k) i) =
      (walkState 0 C n i : ℝ) +
        if i = 0 then u (translate (walkState 0 C n) ω) - u ω else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hi : i = 0
    · simp only [correctedJump, hi, if_true, translate_translate, walkState_succ, Pi.add_apply,
        Int.cast_add]
      rw [add_comm (spatialJump (C n)) (walkState 0 C n)]
      ring
    · simp [correctedJump, hi, walkState_succ, Pi.add_apply, Int.cast_add]

/-- The cutoff decomposition holds for every path of the original skeleton
outside a single null set of environments. -/
theorem ae_correctedSkeleton_decomposition {P : ℝ} [Fact (0 < P)]
    (i : OrientedAxis 1) (hi : i.1 = 0)
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) P) :
    let u := realFourierCorrector i K
    let v := realPartLp (lowFreqDrift i K)
    ∀ᵐ ω ∂environmentLaw 1, ∀ j : Axis, ∀ n : ℕ, ∀ C : Skeleton,
      correctedSkeletonMartingale u ω j n C =
        (walkState 0 C n j : ℝ) +
          if j = 0 then
            u (translate (walkState 0 C n) ω) - u ω -
              (∑ k ∈ Finset.range n, v (translate (walkState 0 C k) ω) / 3)
          else 0 := by
  let u := realFourierCorrector i K
  let v := realPartLp (lowFreqDrift i K)
  filter_upwards [ae_all_translate (ae_correctedJump_mean i hi K)] with ω hω j n C
  have hmean (k : ℕ) :
      skeletonRewardMean ω (fun x c => correctedJump u (translate x ω) c j) k C =
        if j = 0 then v (translate (walkState 0 C k) ω) / 3 else 0 := by
    rw [skeletonRewardMean, choicePMF_translate]
    exact hω (walkState 0 C k) j
  change (∑ k ∈ Finset.range n,
      (correctedJump u (translate (walkState 0 C k) ω) (C k) j -
        skeletonRewardMean ω (fun x c => correctedJump u (translate x ω) c j) k C)) = _
  rw [Finset.sum_sub_distrib, sum_correctedSkeletonReward]
  simp_rw [hmean]
  split_ifs
  · ring
  · simp

/-- The predictable covariance of the true martingale increments. The
low-frequency term is subtracted on the axial diagonal in discrete time. -/
theorem ae_condExp_correctedSkeleton_cov {P : ℝ} [Fact (0 < P)]
    (i : OrientedAxis 1) (hi : i.1 = 0)
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) P) :
    let u := realFourierCorrector i K
    let v := realPartLp (lowFreqDrift i K)
    ∀ᵐ ω ∂environmentLaw 1, ∀ a b : Axis, ∀ n : ℕ,
      let M := correctedSkeletonMartingale u ω a
      let N := correctedSkeletonMartingale u ω b
      (skeletonLaw ω 0)[fun C => (M (n + 1) C - M n C) * (N (n + 1) C - N n C) |
        skeletonFiltration n] =ᵐ[skeletonLaw ω 0] fun C =>
          let η := translate (walkState 0 C n) ω
          correctedJumpRateProduct u η a b / 3 -
            if a = 0 ∧ b = 0 then (v η / 3) ^ 2 else 0 := by
  let u := realFourierCorrector i K
  let v := realPartLp (lowFreqDrift i K)
  filter_upwards [ae_all_translate (ae_correctedJump_mean i hi K)] with ω hω a b n
  let r (j : Axis) (x : Lattice) (c : Choice) := correctedJump u (translate x ω) c j
  have h := ae_condExp_skeletonRewardMartingale_cov ω (r a) (r b) n
  filter_upwards [h] with C hC
  dsimp only [correctedSkeletonMartingale] at hC ⊢
  rw [hC]
  change cov[fun c => correctedJump u (translate (walkState 0 C n) ω) c a,
    fun c => correctedJump u (translate (walkState 0 C n) ω) c b;
    (choicePMF ω (walkState 0 C n)).toMeasure] = _
  rw [choicePMF_translate, correctedJump_covariance_eq, hω (walkState 0 C n) a,
    hω (walkState 0 C n) b]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, pow_two, u]

end OrientedLines
