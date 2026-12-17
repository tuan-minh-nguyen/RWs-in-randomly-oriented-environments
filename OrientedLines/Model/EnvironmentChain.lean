module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import OrientedLines.Model.EnvironmentProcess
public import OrientedLines.Model.JumpChainStep

/-!
# The environment seen from the walker

At each jump the walker moves to a neighbour chosen with probability `jumpRate / 3`, so the
environment seen from its new position is obtained from the one seen from the old position by
a single unit translation drawn with those probabilities. The corresponding transfer operator
is `OrientedLines.transfer`,

`(Tg)(ω) = ∑_c (jumpRate ω 0 c / 3) · g(τ_{v_c} ω)`,

and it equals `g + 𝒢g / 3` for the generator `𝒢` of Section 2.1
(`OrientedLines.sum_choice_translate`). Since `∫ 𝒢g dℙ = 0`
(`OrientedLines.integral_envGenerator_eq_zero`), the law `ℙ` of the environment is invariant
for `T` (`OrientedLines.integral_transfer`).

Iterating gives the quenched expectation of a function of the environment seen from the walker
after `k` jumps as the `k`-th power of `T` (`OrientedLines.quenched_walk`), and hence the
stationarity of the environment seen from the walker under the annealed law
(`OrientedLines.integral_envSeen`): for every bounded measurable `g` and every `k`,

`𝐄[g(τ_{X_k} ω)] = 𝐄_ℙ[g]`.

This is the invariance of `ℙ` for the environment process used throughout Section 2.1 of the
manuscript.

The induction runs through the Markov property of the jump chain in the two forms supplied by
`OrientedLines.skeletonLaw_map_zero` (the first move) and `OrientedLines.skeleton_step` (every
later move).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal NNReal

namespace OrientedLines

noncomputable section

variable {dfix : ℕ}

theorem toReal_choicePMF (ω : Environment dfix) (x : Lattice) (c : Choice) :
    (choicePMF ω x c).toReal = jumpRate ω x c / 3 := by
  rw [choicePMF_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (jumpRate_nonneg ω x c) (by norm_num))

/-- the one-step transfer operator of the environment chain -/
noncomputable def transfer (g : Environment dfix → ℝ) (ω : Environment dfix) : ℝ :=
  ∑ c : Choice, (jumpRate ω 0 c / 3) * g (translate (spatialJump c) ω)

/-- the `k`-fold transfer operator -/
noncomputable def transferIter : ℕ → (Environment dfix → ℝ) → (Environment dfix → ℝ)
  | 0, g => g
  | (k + 1), g => transferIter k (transfer g)

theorem measurable_transfer {g : Environment dfix → ℝ} (hg : Measurable g) :
    Measurable (transfer g) := by
  unfold transfer
  refine Finset.measurable_sum _ fun c _ => ?_
  exact ((measurable_jumpRate 0 c).div_const 3).mul
    (hg.comp (measurable_translate (spatialJump c)))

theorem abs_transfer_le {g : Environment dfix → ℝ} {C : ℝ} (hC : ∀ ω, |g ω| ≤ C)
    (ω : Environment dfix) : |transfer g ω| ≤ C := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC ω)
  unfold transfer
  calc |∑ c : Choice, (jumpRate ω 0 c / 3) * g (translate (spatialJump c) ω)|
      ≤ ∑ c : Choice, |(jumpRate ω 0 c / 3) * g (translate (spatialJump c) ω)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Choice, (jumpRate ω 0 c / 3) * C := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [abs_mul, abs_of_nonneg (div_nonneg (jumpRate_nonneg ω 0 c) (by norm_num))]
        exact mul_le_mul_of_nonneg_left (hC _) (div_nonneg (jumpRate_nonneg ω 0 c) (by norm_num))
    _ = C := by rw [← Finset.sum_mul, jumpRate_third_sum, one_mul]

theorem measurable_transferIter (k : ℕ) {g : Environment dfix → ℝ} (hg : Measurable g) :
    Measurable (transferIter k g) := by
  induction k generalizing g with
  | zero => exact hg
  | succ k ih => exact ih (measurable_transfer hg)

theorem abs_transferIter_le (k : ℕ) {g : Environment dfix → ℝ} {C : ℝ}
    (hC : ∀ ω, |g ω| ≤ C) (ω : Environment dfix) : |transferIter k g ω| ≤ C := by
  induction k generalizing g with
  | zero => exact hC ω
  | succ k ih => exact ih (abs_transfer_le hC)

/-- one step of the environment chain, written with the generator -/
theorem sum_choice_translate (ω : Environment dfix) (g : Environment dfix → ℝ) :
    ∑ c : Choice, (jumpRate ω 0 c / 3) * g (translate (spatialJump c) ω)
      = g ω + envGenerator g ω / 3 := by
  unfold envGenerator
  have hsplit : ∑ c : Choice, jumpRate ω 0 c * (g (translate (spatialJump c) ω) - g ω)
      = (∑ c : Choice, jumpRate ω 0 c * g (translate (spatialJump c) ω)) - 3 * g ω := by
    rw [Finset.sum_congr rfl (fun c _ => by ring : ∀ c ∈ Finset.univ,
      jumpRate ω 0 c * (g (translate (spatialJump c) ω) - g ω)
        = jumpRate ω 0 c * g (translate (spatialJump c) ω) - jumpRate ω 0 c * g ω),
      Finset.sum_sub_distrib, ← Finset.sum_mul, jumpRate_sum]
  have hLHS : ∑ c : Choice, jumpRate ω 0 c / 3 * g (translate (spatialJump c) ω)
      = (∑ c : Choice, jumpRate ω 0 c * g (translate (spatialJump c) ω)) / 3 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hsplit, hLHS]
  ring

/-- **The law of the environment is invariant for one step of the environment chain.** -/
theorem integral_transfer {g : Environment dfix → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ ω, |g ω| ≤ C) :
    ∫ ω, (∑ c : Choice, (jumpRate ω 0 c / 3) * g (translate (spatialJump c) ω))
        ∂environmentLaw dfix
      = ∫ ω, g ω ∂environmentLaw dfix := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω => sum_choice_translate ω g)]
  rw [integral_add (integrable_of_bounded hg hC)
    ((integrable_envGenerator hg hC).div_const 3), integral_div,
    integral_envGenerator_eq_zero hg hC]
  simp

theorem integral_transferIter (k : ℕ) {g : Environment dfix → ℝ} {C : ℝ} (hg : Measurable g)
    (hC : ∀ ω, |g ω| ≤ C) :
    ∫ ω, transferIter k g ω ∂environmentLaw dfix = ∫ ω, g ω ∂environmentLaw dfix := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
      rw [show transferIter (k + 1) g = transferIter k (transfer g) from rfl,
        ih (measurable_transfer hg) (abs_transfer_le hC)]
      exact integral_transfer hg hC

theorem transfer_eq_translate (g : Environment dfix → ℝ) (ω : Environment dfix) (x : Lattice) :
    transfer g (translate x ω)
      = ∑ c : Choice, (jumpRate ω x c / 3) * g (translate (x + spatialJump c) ω) := by
  unfold transfer
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [jumpRate_translate, add_zero, translate_translate, add_comm]

theorem nextChoiceKernel_eq (ω : Environment dfix) (start : Lattice) (k : ℕ)
    (h : (i : Finset.Iic k) → Choice) :
    nextChoiceKernel ω start k h = (choicePMF ω (prefixState start h)).toMeasure := rfl

theorem integral_nextChoiceKernel (g : Environment dfix → ℝ) (ω : Environment dfix) (k : ℕ)
    (u : (i : Finset.Iic k) → Choice) :
    ∫ c, g (translate (prefixState 0 u + spatialJump c) ω) ∂(nextChoiceKernel ω 0 k u)
      = transfer g (translate (prefixState 0 u) ω) := by
  rw [nextChoiceKernel_eq, PMF.integral_eq_sum, transfer_eq_translate]
  exact Finset.sum_congr rfl fun c _ => by rw [toReal_choicePMF]; rfl

/-- one step of the quenched chain, from the initial distribution -/
theorem quenched_walk_one (g : Environment dfix → ℝ) (ω : Environment dfix) :
    ∫ C, g (translate (walkState 0 C 1) ω) ∂(skeletonLaw ω 0) = transfer g ω := by
  have hstate : ∀ C : ℕ → Choice, walkState 0 C 1 = spatialJump (C 0) := by
    intro C; simp [walkState_succ]
  have hF : Measurable (fun c : Choice => g (translate (spatialJump c) ω)) :=
    Measurable.of_discrete
  calc ∫ C, g (translate (walkState 0 C 1) ω) ∂(skeletonLaw ω 0)
      = ∫ C, (fun c : Choice => g (translate (spatialJump c) ω)) (C 0) ∂(skeletonLaw ω 0) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun C => ?_)
        simp only [hstate C]
    _ = ∫ c, g (translate (spatialJump c) ω)
          ∂((skeletonLaw ω 0).map (fun C => C 0)) := by
        rw [integral_map (measurable_pi_apply 0).aemeasurable hF.aestronglyMeasurable]
    _ = ∫ c, g (translate (spatialJump c) ω) ∂((choicePMF ω 0).toMeasure) := by
        rw [skeletonLaw_map_zero]
    _ = transfer g ω := by
        rw [PMF.integral_eq_sum]
        exact Finset.sum_congr rfl fun c _ => by
          rw [toReal_choicePMF]; rfl

/-- one step of the quenched chain, at every later time -/
theorem quenched_walk_succ {g : Environment dfix → ℝ} {C₀ : ℝ}
    (hC : ∀ ω, |g ω| ≤ C₀) (k : ℕ) (ω : Environment dfix) :
    ∫ C, g (translate (walkState 0 C (k + 2)) ω) ∂(skeletonLaw ω 0)
      = ∫ C, transfer g (translate (walkState 0 C (k + 1)) ω) ∂(skeletonLaw ω 0) := by
  classical
  set μ := skeletonLaw ω 0 with hμ
  set F : (((i : Finset.Iic k) → Choice) × Choice) → ℝ :=
    fun p => g (translate (prefixState 0 p.1 + spatialJump p.2) ω) with hF
  have hFmeas : Measurable F := Measurable.of_discrete
  have hpair : Measurable (fun C : ℕ → Choice => (frestrictLe k C, C (k + 1))) :=
    (measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
  have hstep1 : ∫ C, g (translate (walkState 0 C (k + 2)) ω) ∂μ
      = ∫ C, F (frestrictLe k C, C (k + 1)) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun C => ?_)
    show g (translate (walkState 0 C (k + 2)) ω)
      = g (translate (prefixState 0 (frestrictLe k C) + spatialJump (C (k + 1))) ω)
    rw [prefixState_frestrictLe, ← walkState_succ]
  have hstep2 : ∫ C, F (frestrictLe k C, C (k + 1)) ∂μ
      = ∫ p, F p ∂(μ.map (fun C => (frestrictLe k C, C (k + 1)))) :=
    (integral_map hpair.aemeasurable hFmeas.aestronglyMeasurable).symm
  have hstep3 : ∫ p, F p ∂(μ.map (fun C => (frestrictLe k C, C (k + 1))))
      = ∫ u, (∫ c, F (u, c) ∂(nextChoiceKernel ω 0 k u)) ∂(μ.map (frestrictLe k)) := by
    rw [skeleton_step]
    refine Measure.integral_compProd ?_
    have : IsProbabilityMeasure (μ.map (frestrictLe k)) :=
      Measure.isProbabilityMeasure_map (measurable_frestrictLe k).aemeasurable
    exact Integrable.of_bound hFmeas.aestronglyMeasurable C₀
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hC _)
  have hstep4 : ∫ u, (∫ c, F (u, c) ∂(nextChoiceKernel ω 0 k u)) ∂(μ.map (frestrictLe k))
      = ∫ u, transfer g (translate (prefixState 0 u) ω) ∂(μ.map (frestrictLe k)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact integral_nextChoiceKernel g ω k u
  have hstep5 : ∫ u, transfer g (translate (prefixState 0 u) ω) ∂(μ.map (frestrictLe k))
      = ∫ C, transfer g (translate (walkState 0 C (k + 1)) ω) ∂μ := by
    rw [integral_map (measurable_frestrictLe k).aemeasurable
      (Measurable.of_discrete (f := fun u : (i : Finset.Iic k) → Choice =>
        transfer g (translate (prefixState 0 u) ω))).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun C => ?_)
    show transfer g (translate (prefixState 0 (frestrictLe k C)) ω) = _
    rw [prefixState_frestrictLe]
  rw [hstep1, hstep2, hstep3, hstep4, hstep5]

/-- **The quenched expectation of a function of the environment seen from the walker is the
iterated transfer operator.** -/
theorem quenched_walk : ∀ (k : ℕ) {g : Environment dfix → ℝ} {C₀ : ℝ}, (∀ ω, |g ω| ≤ C₀) →
    ∀ ω : Environment dfix,
      ∫ C, g (translate (walkState 0 C k) ω) ∂(skeletonLaw ω 0) = transferIter k g ω := by
  intro k
  induction k with
  | zero =>
      intro g C₀ _ ω
      simp [transferIter]
  | succ k ih =>
      intro g C₀ hC ω
      match k with
      | 0 => rw [quenched_walk_one]; rfl
      | (j + 1) =>
          rw [quenched_walk_succ hC j ω]
          exact ih (C₀ := C₀) (abs_transfer_le hC) ω

/-- **Stationarity of the environment seen from the walker.** -/
theorem integral_envSeen {g : Environment dfix → ℝ} {C₀ : ℝ} (hg : Measurable g)
    (hC : ∀ ω, |g ω| ≤ C₀) (k : ℕ) :
    ∫ q, g (translate (walkState 0 q.2 k) q.1) ∂(annealedSkeletonLaw dfix 0)
      = ∫ ω, g ω ∂environmentLaw dfix := by
  have hmeas : Measurable
      (fun q : Environment dfix × (ℕ → Choice) => g (translate (walkState 0 q.2 k) q.1)) := by
    have h1 : Measurable (fun p : Environment dfix × Lattice => g (translate p.2 p.1)) :=
      measurable_from_prod_countable_left
        (fun x : Lattice => hg.comp (measurable_translate x))
    exact h1.comp (measurable_fst.prodMk ((measurable_walkState 0 k).comp measurable_snd))
  have hint : Integrable
      (fun q : Environment dfix × (ℕ → Choice) => g (translate (walkState 0 q.2 k) q.1))
      (annealedSkeletonLaw dfix 0) :=
    Integrable.of_bound hmeas.aestronglyMeasurable C₀
      (Filter.Eventually.of_forall fun q => by simpa [Real.norm_eq_abs] using hC _)
  unfold annealedSkeletonLaw at hint ⊢
  rw [Measure.integral_compProd hint]
  have heq : ∀ ω : Environment dfix,
      ∫ C, g (translate (walkState 0 C k) ω) ∂(skeletonKernel dfix 0 ω)
        = transferIter k g ω := by
    intro ω
    rw [skeletonKernel_apply]
    exact quenched_walk k hC ω
  rw [integral_congr_ae (Filter.Eventually.of_forall heq)]
  exact integral_transferIter k hg hC

end

end OrientedLines
