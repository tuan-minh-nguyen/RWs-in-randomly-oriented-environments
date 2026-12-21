module

public import OrientedLines.Model.CurrentRewards

/-! # Annealed compensation of stationary jump rewards -/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace OrientedLines

variable {dfix : ℕ}

/-- Compensation for a nonnegative stationary reward under the annealed law.
The rate and reward are evaluated at the environment immediately before the jump. -/
theorem lintegral_annealed_stationaryReward (r : Environment dfix → Choice → ℝ)
    (hr : ∀ ω c, 0 ≤ r ω c) (hm : ∀ c, Measurable (fun ω => r ω c))
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫⁻ q : Environment dfix × WalkSpace, ∑' n,
      ENNReal.ofReal (r (annealedEnvAtJump n q) (q.2.2 n)) *
        jumpDuring s t n q.2.1 ∂annealedLaw dfix 0) =
      ENNReal.ofReal ((t:ℝ)-s) *
      ∫⁻ ω, ENNReal.ofReal (∑ c : Choice, jumpRate ω 0 c * r ω c)
        ∂environmentLaw dfix := by
  let f : Environment dfix → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (∑ c : Choice, jumpRate ω 0 c * r ω c)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (Finset.measurable_sum _
    fun c _ => (measurable_jumpRate 0 c).mul (hm c))
  let J : Environment dfix × WalkSpace → ℝ≥0∞ := fun q => ∑' n,
    ENNReal.ofReal (r (annealedEnvAtJump n q) (q.2.2 n)) * jumpDuring s t n q.2.1
  let H : Environment dfix × WalkSpace → ℝ≥0∞ := fun q => ∑' n,
    holdDuring s t n q.2.1 * f (annealedEnvAtJump n q)
  have hr' : Measurable (fun p : Environment dfix × Choice => r p.1 p.2) :=
    measurable_from_prod_countable_left hm
  have hJ : Measurable J := Measurable.tsum fun n =>
    (ENNReal.measurable_ofReal.comp (hr'.comp
      ((measurable_annealedEnvAtJump n).prodMk
        ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))))).mul
        (((measurable_jumpDuring s t n).comp measurable_fst).comp measurable_snd)
  have hH : Measurable H := Measurable.tsum fun n =>
    (((measurable_holdDuring s t n).comp measurable_fst).comp measurable_snd).mul
      (hf.comp (measurable_annealedEnvAtJump n))
  have he : (∫⁻ q,J q ∂annealedLaw dfix 0) = ∫⁻ q,H q ∂annealedLaw dfix 0 := by
    rw [lintegral_annealedLaw 0 J hJ,lintegral_annealedLaw 0 H hH]
    apply lintegral_congr
    intro ω
    have h := lintegral_jumpReward_eq_rateHolds_history ω
      (fun x c => r (translate x ω) c) (fun x c => hr _ _) hst
      (A:=Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ,skeletonReward] at h
    change (∫⁻ z, ∑' n, ENNReal.ofReal (r (translate (walkState 0 z.2 n) ω) (z.2 n)) *
      jumpDuring s t n z.1 ∂quenchedLaw ω 0) = _
    rw [h]
    apply lintegral_congr
    intro z
    refine tsum_congr fun n => ?_
    dsimp only [H,f,annealedEnvAtJump]
    rw [mul_comm]
    simp only [jumpRate_translate,add_zero]
  change (∫⁻ q,J q ∂annealedLaw dfix 0) = _
  rw [he]
  exact lintegral_stationary_holds f hf s.coe_nonneg (by exact_mod_cast hst)


/-- The stationary current reward evaluated at the origin. -/
def stationaryCurrentReward (V : Axis → Environment dfix → ℝ) (ω : Environment dfix)
    (c : Choice) : ℝ := currentReward (fun i x => V i (translate x ω)) 0 c

theorem stationaryCurrentReward_translate (V : Axis → Environment dfix → ℝ)
    (ω : Environment dfix) (x : Lattice) (c : Choice) :
    stationaryCurrentReward V (translate x ω) c =
      currentReward (fun i y => V i (translate y ω)) x c := by
  unfold stationaryCurrentReward currentReward
  split
  · simp
  · simp [translate_translate,sub_eq_add_neg,add_comm]

theorem measurable_stationaryCurrentReward (V : Axis → Environment dfix → ℝ)
    (hV : ∀ i, Measurable (V i)) (c : Choice) :
    Measurable (fun ω => stationaryCurrentReward V ω c) := by
  unfold stationaryCurrentReward currentReward
  by_cases h : c.2
  · simp only [h,if_true]
    exact (hV _).comp (measurable_translate _)
  · simp only [h]
    exact ((hV _).comp (measurable_translate _)).neg

/-- Expected sum of squared current jumps, under the actual annealed law. -/
theorem lintegral_annealed_currentSquares_le (V : Axis → Environment dfix → ℝ)
    (hV : ∀ i, Measurable (V i)) {s t : ℝ≥0} (hst : s≤t) :
    (∫⁻ q : Environment dfix × WalkSpace, ∑' n, ENNReal.ofReal
      ((currentReward (fun i x => V i (translate x q.1)) (walkState 0 q.2.2 n) (q.2.2 n))^2) *
      jumpDuring s t n q.2.1 ∂annealedLaw dfix 0) ≤
    ENNReal.ofReal ((t:ℝ)-s) * (2 * ∑ i : Axis,
      ∫⁻ ω, ENNReal.ofReal ((V i ω)^2) ∂environmentLaw dfix) := by
  let r : Environment dfix → Choice → ℝ := fun ω c => (stationaryCurrentReward V ω c)^2
  have hr : ∀ c, Measurable (fun ω => r ω c) :=
    fun c => (measurable_stationaryCurrentReward V hV c).pow_const 2
  have h := lintegral_annealed_stationaryReward r (fun ω c => sq_nonneg _) hr hst
  have he (q : Environment dfix × WalkSpace) n :
      r (annealedEnvAtJump n q) (q.2.2 n) =
      (currentReward (fun i x => V i (translate x q.1)) (walkState 0 q.2.2 n) (q.2.2 n))^2 := by
    simp only [r,annealedEnvAtJump,stationaryCurrentReward_translate]
  simp_rw [← he]
  rw [h]
  let f : Environment dfix → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (∑ c : Choice, jumpRate ω 0 c * r ω c)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (Finset.measurable_sum _ fun c _ => (measurable_jumpRate 0 c).mul (hr c))
  change ENNReal.ofReal ((t:ℝ)-s) * (∫⁻ ω,f ω ∂environmentLaw dfix) ≤ _
  rw [← lintegral_stationary_holds f hf s.coe_nonneg (by exact_mod_cast hst)]
  have hcomp (q : Environment dfix × WalkSpace) n :
    f (annealedEnvAtJump n q) =
    ENNReal.ofReal (∑ c : Choice,jumpRate q.1 (walkState 0 q.2.2 n) c *
      (currentReward (fun i x => V i (translate x q.1)) (walkState 0 q.2.2 n) c)^2) := by
    simp only [f,r,annealedEnvAtJump,stationaryCurrentReward_translate,jumpRate_translate,add_zero]
  simp_rw [hcomp]
  exact lintegral_currentQuadraticRate_le V hV s.coe_nonneg (by exact_mod_cast hst)

end OrientedLines
