module

public import OrientedLines.Model.EnvironmentChain
public import OrientedLines.Model.WalkMean
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Rewards on the quenched jump skeleton

The conditional mean of a reward of the current prefix and the next jump
is computed by the actual conditional choice law. No global boundedness
of the spatial reward is needed: each finite prefix takes finitely many values.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set Preorder
open scoped ENNReal
namespace OrientedLines

abbrev Skeleton := ℕ → Choice

/-- At step (n), the first (n) original choices have been observed. -/
def skeletonFiltration : Filtration ℕ (inferInstance : MeasurableSpace Skeleton) where
  seq
    | 0 => ⊥
    | n + 1 => MeasurableSpace.comap (frestrictLe n) inferInstance
  mono' := by
    intro a b hab
    cases a with
    | zero => exact bot_le
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        have h : a ≤ b := by omega
        change MeasurableSpace.comap (frestrictLe a : Skeleton → _) _ ≤
          MeasurableSpace.comap (frestrictLe b : Skeleton → _) _
        rw [← frestrictLe₂_comp_frestrictLe h, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (Measurable.of_discrete (f := frestrictLe₂ h)).comap_le
  le' n := by
    cases n with
    | zero => exact bot_le
    | succ n => exact (measurable_frestrictLe n).comap_le

private theorem measured_prefix (k : ℕ) :
    Measurable[skeletonFiltration (k + 1)] (frestrictLe k : Skeleton → _) :=
  fun _ h => ⟨_, h, rfl⟩

private theorem integrable_finite_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Finite β] [MeasurableSingletonClass β] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → β} (hf : Measurable f) (G : β → ℝ) : Integrable (fun x => G (f x)) μ := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun y => ‖G y‖).bddAbove
  exact Integrable.of_bound ((measurable_of_countable G).comp hf).aestronglyMeasurable
    b (Filter.Eventually.of_forall fun x => hb (Set.mem_range_self (f x)))

variable {dfix : ℕ}

private theorem prefix_reward_integral (ω : Environment dfix) (k : ℕ)
    (F : (((i : Finset.Iic k) → Choice) × Choice) → ℝ) :
    (∫ C, F (frestrictLe k C, C (k + 1)) ∂skeletonLaw ω 0) =
      ∫ C, (∫ c, F (frestrictLe k C, c)
        ∂nextChoiceKernel ω 0 k (frestrictLe k C)) ∂skeletonLaw ω 0 := by
  let μ := skeletonLaw ω 0
  have hm : Measurable (fun C : Skeleton => (frestrictLe k C, C (k + 1))) :=
    (measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
  rw [← integral_map hm.aemeasurable (measurable_of_countable F).aestronglyMeasurable,
    skeleton_step]
  have : IsProbabilityMeasure (μ.map (frestrictLe k)) :=
    Measure.isProbabilityMeasure_map (measurable_frestrictLe k).aemeasurable
  have hF : Integrable F ((μ.map (frestrictLe k)) ⊗ₘ nextChoiceKernel ω 0 k) :=
    integrable_finite_comp measurable_id F
  rw [Measure.integral_compProd hF]
  exact integral_map (measurable_frestrictLe k).aemeasurable
    (measurable_of_countable (fun v => ∫ c, F (v,c) ∂nextChoiceKernel ω 0 k v)).aestronglyMeasurable

/-- The predictable one-step mean of the reward (r(x,c)) in the quenched walk. -/
noncomputable def skeletonRewardMean (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (n : ℕ) (C : Skeleton) : ℝ :=
  ∫ c, r (walkState 0 C n) c ∂(choicePMF ω (walkState 0 C n)).toMeasure

/-- The reward earned by the next jump. -/
def skeletonReward (r : Lattice → Choice → ℝ) (n : ℕ) (C : Skeleton) : ℝ :=
  r (walkState 0 C n) (C n)

private theorem measurable_rewardMean (ω : Environment dfix) (r : Lattice → Choice → ℝ) (n : ℕ) :
    Measurable[skeletonFiltration n] (skeletonRewardMean ω r n) := by
  cases n with
  | zero =>
    have h : skeletonRewardMean ω r 0 = fun _ => ∫ c, r 0 c ∂(choicePMF ω 0).toMeasure := by
      funext C
      rw [skeletonRewardMean, walkState_zero]
    rw [h]
    exact measurable_const
  | succ n =>
    have h : skeletonRewardMean ω r (n + 1) =
        (fun v => ∫ c, r (prefixState 0 v) c ∂(choicePMF ω (prefixState 0 v)).toMeasure)
          ∘ frestrictLe n := by
      funext C
      simp only [skeletonRewardMean, Function.comp_apply, prefixState_frestrictLe]
    rw [h]
    exact (measurable_of_countable _).comp (measured_prefix n)

private theorem measurable_reward (r : Lattice → Choice → ℝ) (n : ℕ) :
    Measurable[skeletonFiltration (n + 1)] (skeletonReward r n) := by
  cases n with
  | zero =>
    have h : skeletonReward r 0 =
        (fun v : (i : Finset.Iic 0) → Choice => r 0 (v ⟨0, by simp⟩)) ∘ frestrictLe 0 := by
      funext C
      rw [skeletonReward, walkState_zero]
      rfl
    rw [h]
    exact (measurable_of_countable _).comp (measured_prefix 0)
  | succ n =>
    let F := fun (v : (i : Finset.Iic (n + 1)) → Choice) =>
      r (prefixState 0 (k := n) (frestrictLe₂ (π := fun _ : ℕ => Choice) (Nat.le_succ n) v)) (v ⟨n + 1, by simp⟩)
    have h : skeletonReward r (n + 1) = F ∘ frestrictLe (n + 1) := by
      funext C
      change r (walkState 0 C (n + 1)) (C (n + 1)) =
        r (prefixState 0 (frestrictLe₂ (Nat.le_succ n) (frestrictLe (n + 1) C))) (C (n + 1))
      have H := congrFun (frestrictLe₂_comp_frestrictLe (π := fun _ : ℕ => Choice)
        (Nat.le_succ n)) C
      change frestrictLe₂ (Nat.le_succ n) (frestrictLe (n + 1) C) = frestrictLe n C at H
      rw [H, prefixState_frestrictLe]
    rw [h]
    exact (measurable_of_countable F).comp (measured_prefix (n + 1))

theorem integrable_of_measurable_prefix {μ : Measure Skeleton}
    [IsFiniteMeasure μ] (k : ℕ) {f : Skeleton → ℝ}
    (hf : Measurable[skeletonFiltration k] f) : Integrable f μ := by
  cases k with
  | zero =>
    let x₀ : Skeleton := fun _ => (0, true)
    have h : f = fun _ => f x₀ := by
      funext x
      have hs : MeasurableSet[⊥] (f ⁻¹' {f x₀}) := hf (measurableSet_singleton _)
      rcases MeasurableSpace.measurableSet_bot_iff.mp hs with he | he
      · have hm : x₀ ∈ f ⁻¹' {f x₀} := rfl
        rw [he] at hm
        exact hm.elim
      · have hm : x ∈ f ⁻¹' {f x₀} := by rw [he]; exact mem_univ x
        exact hm
    rw [h]
    exact integrable_const _
  | succ k =>
    classical
    let e : ((i : Finset.Iic k) → Choice) → Skeleton :=
      fun v n => if hn : n ≤ k then v ⟨n, Finset.mem_Iic.2 hn⟩ else (0, true)
    have he (x : Skeleton) : frestrictLe k (e (frestrictLe k x)) = frestrictLe k x := by
      funext a
      simp [e, Finset.mem_Iic.mp a.2]
    have h : f = (f ∘ e) ∘ frestrictLe k := by
      funext x
      have hs : MeasurableSet[skeletonFiltration (k + 1)] (f ⁻¹' {f x}) :=
        hf (measurableSet_singleton _)
      obtain ⟨A, _, hA⟩ := hs
      have hx : frestrictLe k x ∈ A := by
        change x ∈ frestrictLe k ⁻¹' A
        rw [hA]
        rfl
      have hx' : e (frestrictLe k x) ∈ f ⁻¹' {f x} := by
        rw [← hA]
        change frestrictLe k (e (frestrictLe k x)) ∈ A
        rw [he]
        exact hx
      exact hx'.symm
    rw [h]
    exact integrable_finite_comp (f := (frestrictLe k : Skeleton → _))
      (measurable_frestrictLe k) (f ∘ e)

private theorem integral_reward_set_eq (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (n : ℕ) (S : Set Skeleton) (hS : MeasurableSet[skeletonFiltration n] S) :
    (∫ C in S, skeletonRewardMean ω r n C ∂skeletonLaw ω 0) =
      ∫ C in S, skeletonReward r n C ∂skeletonLaw ω 0 := by
  classical
  cases n with
  | zero =>
    change MeasurableSet[⊥] S at hS
    rcases MeasurableSpace.measurableSet_bot_iff.mp hS with rfl | rfl
    · simp
    · simp only [Measure.restrict_univ, skeletonRewardMean, skeletonReward, walkState_zero,
        integral_const, probReal_univ, one_smul]
      rw [← skeletonLaw_map_zero, integral_map (measurable_pi_apply 0).aemeasurable
        (measurable_of_countable (r 0)).aestronglyMeasurable]
  | succ n =>
    obtain ⟨A, hA, rfl⟩ := hS
    let F : (((i : Finset.Iic n) → Choice) × Choice) → ℝ :=
      fun p => if p.1 ∈ A then r (prefixState 0 p.1) p.2 else 0
    have hf := prefix_reward_integral ω n F
    have hs : MeasurableSet ((frestrictLe n : Skeleton → _) ⁻¹' A) :=
      (measurable_frestrictLe n) hA
    rw [← integral_indicator hs, ← integral_indicator hs]
    refine Eq.trans ?_ (hf.symm.trans ?_)
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall fun C => by
        simp only [Set.indicator, skeletonRewardMean, Set.mem_preimage, F,
          prefixState_frestrictLe, nextChoiceKernel_eq]
        split <;> simp
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall fun C => by
        simp [Set.indicator, F, skeletonReward, prefixState_frestrictLe]

/-- Quenched conditional expectation of the next reward given the original
past choices. The statement includes the first jump. -/
theorem ae_condExp_skeletonReward (ω : Environment dfix) (r : Lattice → Choice → ℝ) (n : ℕ) :
    (skeletonLaw ω 0)[skeletonReward r n | skeletonFiltration n] =ᵐ[skeletonLaw ω 0]
      skeletonRewardMean ω r n := by
  have hi := integrable_of_measurable_prefix (n + 1) (measurable_reward r n)
    (μ := skeletonLaw ω 0)
  have hm := integrable_of_measurable_prefix n (measurable_rewardMean ω r n)
    (μ := skeletonLaw ω 0)
  exact (ae_eq_condExp_of_forall_setIntegral_eq (skeletonFiltration.le n) hi
    (fun _ _ _ => hm.integrableOn)
    (fun S hS _ => integral_reward_set_eq ω r n S hS)
    (measurable_rewardMean ω r n).stronglyMeasurable.aestronglyMeasurable).symm

/-- The cumulative centred reward on the original quenched jump skeleton. -/
noncomputable def skeletonRewardMartingale (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (n : ℕ) (C : Skeleton) : ℝ :=
  ∑ k ∈ Finset.range n, (skeletonReward r k C - skeletonRewardMean ω r k C)

theorem martingale_skeletonReward (ω : Environment dfix) (r : Lattice → Choice → ℝ) :
    Martingale (skeletonRewardMartingale ω r) skeletonFiltration (skeletonLaw ω 0) := by
  have hint (n : ℕ) : Integrable (skeletonReward r n) (skeletonLaw ω 0) :=
    integrable_of_measurable_prefix (n + 1) (measurable_reward r n)
  have hmean (n : ℕ) : StronglyMeasurable[skeletonFiltration n]
      (skeletonRewardMean ω r n) := (measurable_rewardMean ω r n).stronglyMeasurable
  have hm_int (n : ℕ) : Integrable (skeletonRewardMean ω r n) (skeletonLaw ω 0) :=
    integrable_of_measurable_prefix n (measurable_rewardMean ω r n)
  have hmeas (n : ℕ) : Measurable[skeletonFiltration n] (skeletonRewardMartingale ω r n) := by
    exact Finset.measurable_sum _ fun k hk =>
      ((measurable_reward r k).mono (skeletonFiltration.mono (Finset.mem_range.1 hk))
        le_rfl).sub
      ((measurable_rewardMean ω r k).mono (skeletonFiltration.mono (Finset.mem_range.1 hk).le)
        le_rfl)
  refine martingale_of_condExp_sub_eq_zero_nat (fun n => (hmeas n).stronglyMeasurable)
    (fun n => integrable_of_measurable_prefix n (hmeas n)) fun n => ?_
  have heq : skeletonRewardMartingale ω r (n + 1) - skeletonRewardMartingale ω r n =
      skeletonReward r n - skeletonRewardMean ω r n := by
    funext C
    simp only [Pi.sub_apply, skeletonRewardMartingale, Finset.sum_range_succ]
    ring
  rw [heq]
  filter_upwards [condExp_sub (hint n) (hm_int n) (skeletonFiltration n),
    ae_condExp_skeletonReward ω r n] with C h₁ h₂
  rw [h₁, Pi.sub_apply, h₂, condExp_of_stronglyMeasurable (skeletonFiltration.le n)
    (hmean n) (hm_int n), sub_self, Pi.zero_apply]

theorem skeletonRewardMartingale_succ_sub (ω : Environment dfix)
    (r : Lattice → Choice → ℝ) (n : ℕ) (C : Skeleton) :
    skeletonRewardMartingale ω r (n + 1) C - skeletonRewardMartingale ω r n C =
      skeletonReward r n C - skeletonRewardMean ω r n C := by
  simp only [skeletonRewardMartingale, Finset.sum_range_succ]
  ring

/-- Conditional covariance of two martingale increments, with exactly the
choice law at the current departure point. -/
theorem ae_condExp_skeletonRewardMartingale_cov (ω : Environment dfix)
    (r s : Lattice → Choice → ℝ) (n : ℕ) :
    let M := skeletonRewardMartingale ω r
    let N := skeletonRewardMartingale ω s
    (skeletonLaw ω 0)[fun C => (M (n + 1) C - M n C) * (N (n + 1) C - N n C) |
      skeletonFiltration n] =ᵐ[skeletonLaw ω 0] fun C =>
        let x := walkState 0 C n
        cov[r x, s x; (choicePMF ω x).toMeasure] := by
  let Q : Lattice → Choice → ℝ := fun x c =>
    let ν := (choicePMF ω x).toMeasure
    (r x c - ∫ b, r x b ∂ν) * (s x c - ∫ b, s x b ∂ν)
  have h (C : Skeleton) :
      (skeletonRewardMartingale ω r (n+1) C - skeletonRewardMartingale ω r n C) *
        (skeletonRewardMartingale ω s (n+1) C - skeletonRewardMartingale ω s n C) =
        skeletonReward Q n C := by
    rw [skeletonRewardMartingale_succ_sub, skeletonRewardMartingale_succ_sub]
    rfl
  dsimp only
  simp_rw [h]
  exact ae_condExp_skeletonReward ω Q n

end OrientedLines

namespace OrientedLines
variable {dfix : ℕ}

theorem sum_choice_jump_mul (ω : Environment dfix) (x : Lattice) (i j : Axis) :
    ∑ c : Choice, (jumpRate ω x c / 3) * ((spatialJump c i : ℝ)*(spatialJump c j : ℝ)) =
      if i=j then 1/3 else 0 := by
  rw [Fintype.sum_prod_type]
  have h (k l : Axis) (b : Bool) : (spatialJump (k,b) l : ℝ) = if k=l then (sgn b : ℝ) else 0 := by
    by_cases he : k=l
    · subst k
      simp [spatialJump,unitVec,Pi.smul_apply]
    · simp [spatialJump,unitVec,Pi.smul_apply,he,Ne.symm he]
  have hs (k : Axis) : (∑ b : Bool, jumpRate ω x (k,b)/3 *
      ((spatialJump (k,b) i : ℝ)*(spatialJump (k,b) j : ℝ))) =
      if k=i ∧ k=j then 1/3 else 0 := by
    rw [Fintype.sum_bool]
    simp only [h]
    split_ifs <;> first | (exfalso; tauto) | (norm_num [sgn,jumpRate] <;> ring)
  simp_rw [hs]
  by_cases hij : i=j
  · subst j
    simp
  · have hh (k : Axis) : ¬(k=i ∧ k=j) := fun hk => hij (hk.1.symm.trans hk.2)
    simp [hh,hij]

theorem skeletonRewardMean_free (ω : Environment dfix) (i : Axis)
    (hi : dfix ≤ (i : ℕ)) (n : ℕ) (C : Skeleton) :
    skeletonRewardMean ω (fun _ c => (spatialJump c i : ℝ)) n C = 0 := by
  unfold skeletonRewardMean
  rw [PMF.integral_eq_sum]
  simp only [toReal_choicePMF,smul_eq_mul,sum_choice_spatialJump]
  simp [drift,not_lt_of_ge hi]

theorem skeletonRewardMartingale_free_eq (ω : Environment dfix) (i : Axis)
    (hi : dfix ≤ (i : ℕ)) (n : ℕ) (C : Skeleton) :
    skeletonRewardMartingale ω (fun _ c => (spatialJump c i : ℝ)) n C = (walkState 0 C n i : ℝ) := by
  induction n with
  | zero => simp [skeletonRewardMartingale]
  | succ n ih =>
    have h := skeletonRewardMartingale_succ_sub ω (fun _ c => (spatialJump c i : ℝ)) n C
    rw [skeletonRewardMean_free ω i hi,skeletonReward,sub_zero,ih] at h
    rw [walkState_succ,Pi.add_apply,Int.cast_add]
    linarith

theorem martingale_free_skeleton (ω : Environment dfix) (i : Axis) (hi : dfix ≤ (i : ℕ)) :
    Martingale (fun n C => (walkState 0 C n i : ℝ)) skeletonFiltration (skeletonLaw ω 0) := by
  have h := martingale_skeletonReward ω (fun _ c => (spatialJump c i : ℝ))
  rw [show skeletonRewardMartingale ω (fun _ c => (spatialJump c i : ℝ)) =
    fun n C => (walkState 0 C n i : ℝ) from funext fun n => funext (skeletonRewardMartingale_free_eq ω i hi n)] at h
  exact h

theorem ae_condExp_free_jump_mul (ω : Environment dfix) (i j : Axis) (n : ℕ) :
    (skeletonLaw ω 0)[fun C => ((walkState 0 C (n+1) i : ℝ) - (walkState 0 C n i : ℝ)) *
      ((walkState 0 C (n+1) j : ℝ) - (walkState 0 C n j : ℝ)) | skeletonFiltration n] =ᵐ[skeletonLaw ω 0]
        fun _ => if i=j then 1/3 else 0 := by
  have h := ae_condExp_skeletonReward ω
    (fun _ c => (spatialJump c i : ℝ)*(spatialJump c j : ℝ)) n
  have hmean (C : Skeleton) : skeletonRewardMean ω
      (fun _ c => (spatialJump c i : ℝ)*(spatialJump c j : ℝ)) n C = if i=j then 1/3 else 0 := by
    unfold skeletonRewardMean
    rw [PMF.integral_eq_sum]
    simp only [toReal_choicePMF,smul_eq_mul,sum_choice_jump_mul]
  rw [show skeletonRewardMean ω (fun _ c => (spatialJump c i : ℝ)*(spatialJump c j : ℝ)) n =
    fun _ => if i=j then 1/3 else 0 from funext hmean] at h
  have heq : (fun C : Skeleton => ((walkState 0 C (n+1) i : ℝ) - (walkState 0 C n i : ℝ)) *
      ((walkState 0 C (n+1) j : ℝ) - (walkState 0 C n j : ℝ))) =
      skeletonReward (fun _ c => (spatialJump c i : ℝ)*(spatialJump c j : ℝ)) n := by
    funext C
    simp [walkState_succ,Int.cast_add,skeletonReward]
  rw [heq]
  exact h
end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
variable {dfix : ℕ}

/-- The predictable covariance of the free coordinates on the quenched jump skeleton,
expressed as the compensated product martingale. -/
theorem martingale_free_skeleton_product (ω : Environment dfix) (i j : Axis)
    (hi : dfix ≤ (i : ℕ)) (hj : dfix ≤ (j : ℕ)) :
    Martingale (fun n C => (walkState 0 C n i : ℝ)*(walkState 0 C n j : ℝ) -
      (if i = j then (n : ℝ)/3 else 0)) skeletonFiltration (skeletonLaw ω 0) := by
  classical
  let μ := skeletonLaw ω 0
  let M : ℕ → Skeleton → ℝ := fun n C => (walkState 0 C n i : ℝ)
  let N : ℕ → Skeleton → ℝ := fun n C => (walkState 0 C n j : ℝ)
  let c : ℝ := if i=j then 1/3 else 0
  have hM : Martingale M skeletonFiltration μ := martingale_free_skeleton ω i hi
  have hN : Martingale N skeletonFiltration μ := martingale_free_skeleton ω j hj
  have hc (n : ℕ) : (if i=j then (n:ℝ)/3 else 0) = (n:ℝ)*c := by
    by_cases h : i=j <;> simp [c,h,div_eq_mul_inv]
  simp_rw [hc]
  change Martingale (fun n C => M n C*N n C-(n:ℝ)*c) skeletonFiltration μ
  have hP (n : ℕ) : StronglyMeasurable[skeletonFiltration n] (fun C => M n C*N n C-(n:ℝ)*c) :=
    ((hM.stronglyMeasurable n).mul (hN.stronglyMeasurable n)).sub stronglyMeasurable_const
  refine martingale_of_condExp_sub_eq_zero_nat hP
    (fun n => integrable_of_measurable_prefix n (hP n).measurable) fun n => ?_
  let dM := M (n+1)-M n
  let dN := N (n+1)-N n
  have hdM : StronglyMeasurable[skeletonFiltration (n+1)] dM :=
    (hM.stronglyMeasurable _).sub ((hM.stronglyMeasurable n).mono (skeletonFiltration.mono (Nat.le_succ n)))
  have hdN : StronglyMeasurable[skeletonFiltration (n+1)] dN :=
    (hN.stronglyMeasurable _).sub ((hN.stronglyMeasurable n).mono (skeletonFiltration.mono (Nat.le_succ n)))
  have hMi := (hM.stronglyMeasurable n).mono (skeletonFiltration.mono (Nat.le_succ n))
  have hNi := (hN.stronglyMeasurable n).mono (skeletonFiltration.mono (Nat.le_succ n))
  have hA : Integrable (M n*dN) μ := integrable_of_measurable_prefix _ (hMi.mul hdN).measurable
  have hB : Integrable (N n*dM) μ := integrable_of_measurable_prefix _ (hNi.mul hdM).measurable
  have hC : Integrable (dM*dN) μ := integrable_of_measurable_prefix _ (hdM.mul hdN).measurable
  have h0M : μ[dM | skeletonFiltration n] =ᵐ[μ] 0 := by
    dsimp [dM]
    filter_upwards [condExp_sub (hM.integrable (n+1)) (hM.integrable n) (skeletonFiltration n),
      hM.condExp_ae_eq (Nat.le_succ n),hM.condExp_ae_eq (le_refl n)] with x h1 h2 h3
    simp [h1,h2,h3]
  have h0N : μ[dN | skeletonFiltration n] =ᵐ[μ] 0 := by
    dsimp [dN]
    filter_upwards [condExp_sub (hN.integrable (n+1)) (hN.integrable n) (skeletonFiltration n),
      hN.condExp_ae_eq (Nat.le_succ n),hN.condExp_ae_eq (le_refl n)] with x h1 h2 h3
    simp [h1,h2,h3]
  have hCov : μ[dM*dN | skeletonFiltration n] =ᵐ[μ] fun _ => c :=
    ae_condExp_free_jump_mul ω i j n
  have hA0 := condExp_mul_of_stronglyMeasurable_left (hM.stronglyMeasurable n) hA
    ((hN.integrable (n+1)).sub (hN.integrable n))
  have hB0 := condExp_mul_of_stronglyMeasurable_left (hN.stronglyMeasurable n) hB
    ((hM.integrable (n+1)).sub (hM.integrable n))
  have hdiff : (fun C => M (n+1) C*N (n+1) C-((n+1:ℕ):ℝ)*c) -
      (fun C => M n C*N n C-(n:ℝ)*c) = M n*dN + N n*dM + dM*dN - fun _ => c := by
    funext C
    simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,dM,dN,Nat.cast_add,Nat.cast_one]
    ring
  rw [hdiff]
  filter_upwards [condExp_sub ((hA.add hB).add hC) (integrable_const c) (skeletonFiltration n),
    condExp_add (hA.add hB) hC (skeletonFiltration n),
    condExp_add hA hB (skeletonFiltration n),hA0,hB0,h0M,h0N,hCov] with C h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1,Pi.sub_apply,h2,Pi.add_apply,h3,Pi.add_apply,h4,h5,Pi.mul_apply,Pi.mul_apply,h6,h7,h8,
    condExp_const (skeletonFiltration.le n)]
  simp

theorem integral_free_skeleton_product (ω : Environment dfix) (i j : Axis)
    (hi : dfix ≤ (i : ℕ)) (hj : dfix ≤ (j : ℕ)) (n : ℕ) :
    (∫ C, (walkState 0 C n i : ℝ)*(walkState 0 C n j : ℝ) ∂skeletonLaw ω 0) =
      if i=j then (n:ℝ)/3 else 0 := by
  have h := martingale_free_skeleton_product ω i j hi hj
  have hzero := h.setIntegral_eq (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hzero
  have hM := martingale_free_skeleton ω i hi
  have hN := martingale_free_skeleton ω j hj
  have hI : Integrable (fun C => (walkState 0 C n i : ℝ)*(walkState 0 C n j : ℝ)) (skeletonLaw ω 0) :=
    integrable_of_measurable_prefix n ((hM.stronglyMeasurable n).mul (hN.stronglyMeasurable n)).measurable
  rw [integral_sub hI (integrable_const _),integral_const] at hzero
  simp [walkState_zero] at hzero
  linarith

end OrientedLines
