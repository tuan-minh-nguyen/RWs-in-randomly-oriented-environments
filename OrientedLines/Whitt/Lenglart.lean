-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/Lenglart.lean.
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Discrete Lenglart bound for ordered bounded stopping times

For a square-integrable real martingale-difference sequence `x`, this module
bounds a stopped partial-sum increment by the probability that its cumulative
conditional squared increments exceed `η₀`, plus `η₀ / ε²`.  The truncation set
is predictable: it includes an increment only while the cumulative conditional
square, including that increment, is at most `η₀`.

The proof is adapted from Atlas's private `measure_abs_sub_ge_le` and its five
supporting lemmas.  Source: `facebookresearch/atlas-lean`, immutable revision
`47c3de095f794cbbc4a749c1cacedb091bee7fe2`, file
`MathlibExt/Probability/Martingale/MartingaleTightness.lean`, lines 717--931.
The complete upstream licence, including its opening ML-use restriction notice,
is retained in `THIRD_PARTY_NOTICES.md`.  The
upstream file carries the notice “Copyright (c) Meta Platforms, Inc. and
affiliates. All rights reserved.”  The modified proof here is freshly
elaborated against Lean 4.33.1 and the SquareIce Mathlib pin; no foreign Lean
artifact is imported or used.

-/

@[expose] public section

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace OrientedLines.ContinuousNaturalTimeGridLenglart

noncomputable section

variable {Ω : Type*}

private lemma integral_mul_eq_zero_of_condExp_eq_zero {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (f : Filtration ℕ m) (k : ℕ) {g h : Ω → ℝ}
    (hg : StronglyMeasurable[f k] g) (hgh : Integrable (g * h) μ) (hh : Integrable h μ)
    (hce : μ[h | f k] =ᵐ[μ] 0) : ∫ ω, (g * h) ω ∂μ = 0 := by
  rw [← integral_condExp (f.le k)]
  calc ∫ ω, (μ[g * h | f k]) ω ∂μ = ∫ ω, (g * μ[h | f k]) ω ∂μ :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hg hgh hh)
    _ = 0 := by
        rw [integral_congr_ae (show g * μ[h | f k] =ᵐ[μ] 0 by
          filter_upwards [hce] with ω hω; simp [hω])]
        simp

/-- **Discrete Itô isometry for predictable indicator transforms.** For a square-integrable
martingale difference sequence `x` (`x i` is `f (i+1)`-measurable, `E[x i | f i] = 0`) and sets
`A i ∈ f i`, `E[(∑_{i<k} 1_{A i} x i)²] = ∑_{i<k} E[1_{A i} E[x i² | f i]]`. -/
private lemma integral_sq_sum_indicator {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Filtration ℕ m} {x : ℕ → Ω → ℝ}
    (hx : ∀ i, StronglyMeasurable[f (i + 1)] (x i)) (hmds : ∀ i, μ[x i | f i] =ᵐ[μ] 0)
    (hL2 : ∀ i, MemLp (x i) 2 μ) {A : ℕ → Set Ω} (hA : ∀ i, MeasurableSet[f i] (A i)) (k : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range k, (A i).indicator (x i) ω) ^ 2 ∂μ =
      ∑ i ∈ Finset.range k, ∫ ω, (A i).indicator (μ[fun ω => x i ω ^ 2 | f i]) ω ∂μ := by
  have hAm : ∀ i, MeasurableSet (A i) := fun i => f.le i _ (hA i)
  have hM2 : ∀ k, MemLp (fun ω => ∑ i ∈ Finset.range k, (A i).indicator (x i) ω) 2 μ :=
    fun k => memLp_finsetSum _ fun i _ => (hL2 i).indicator (hAm i)
  have hMmeas : ∀ k, StronglyMeasurable[f k]
      (fun ω => ∑ i ∈ Finset.range k, (A i).indicator (x i) ω) := by
    intro k
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
    have hi' : i + 1 ≤ k := by simp at hi; omega
    exact ((hx i).mono (f.mono hi')).indicator (f.mono (show i ≤ k by omega) _ (hA i))
  induction k with
  | zero => simp
  | succ k ih =>
    set M := fun ω => ∑ i ∈ Finset.range k, (A i).indicator (x i) ω with hM
    have hexp : (fun ω => (∑ i ∈ Finset.range (k + 1), (A i).indicator (x i) ω) ^ 2) =
        fun ω => M ω ^ 2 + 2 * ((M * (A k).indicator (1 : Ω → ℝ)) * x k) ω +
          (A k).indicator (fun ω => x k ω ^ 2) ω := by
      funext ω
      by_cases hω : ω ∈ A k
      · simp [Finset.sum_range_succ, hM, hω]; ring
      · simp [Finset.sum_range_succ, hM, hω]
    have hgk : StronglyMeasurable[f k] (M * (A k).indicator (1 : Ω → ℝ)) :=
      (hMmeas k).mul (stronglyMeasurable_const.indicator (hA k))
    have hgL2 : MemLp (M * (A k).indicator (1 : Ω → ℝ)) 2 μ := by
      have : M * (A k).indicator (1 : Ω → ℝ) = (A k).indicator M := by
        funext ω; by_cases hω : ω ∈ A k <;> simp [hω]
      rw [this]; exact (hM2 k).indicator (hAm k)
    have hint1 : Integrable (fun ω => M ω ^ 2) μ := (hM2 k).integrable_sq
    have hint2 : Integrable ((M * (A k).indicator (1 : Ω → ℝ)) * x k) μ :=
      hgL2.integrable_mul (hL2 k)
    have hint3 : Integrable (fun ω => x k ω ^ 2) μ := (hL2 k).integrable_sq
    rw [hexp, integral_add ?_ (hint3.indicator (hAm k)), integral_add hint1 (hint2.const_mul 2),
      integral_const_mul,
      integral_mul_eq_zero_of_condExp_eq_zero f k hgk hint2 ((hL2 k).integrable one_le_two)
        (hmds k), ih, Finset.sum_range_succ, integral_indicator (hAm k),
      integral_indicator (hAm k), setIntegral_condExp (f.le k) hint3 (hA k)]
    · ring
    · exact hint1.add (hint2.const_mul 2)

/-- Pointwise core of the Lenglart-type bound: the predictable truncation keeps the summed
conditional variances below `η₀`. -/
private lemma sum_indicator_le_of_nonneg (c : ℕ → ℝ) (σ ρ n : ℕ) {η₀ : ℝ} (hη₀ : 0 ≤ η₀)
    (hc : ∀ j < n, 0 ≤ c j) :
    ∑ i ∈ Finset.range n,
      (if σ ≤ i ∧ i < ρ ∧ ∑ j ∈ Finset.Ico σ (i + 1), c j ≤ η₀ then c i else 0) ≤ η₀ := by
  have key : ∀ I : Finset ℕ, (∀ i ∈ I, i < n ∧ σ ≤ i ∧ ∑ j ∈ Finset.Ico σ (i + 1), c j ≤ η₀) →
      ∑ i ∈ I, c i ≤ η₀ := by
    intro I hIp
    rcases I.eq_empty_or_nonempty with hI | hI
    · rw [hI, Finset.sum_empty]; exact hη₀
    set i₀ := I.max' hI
    have hi₀ := hIp i₀ (I.max'_mem hI)
    calc ∑ i ∈ I, c i ≤ ∑ j ∈ Finset.Ico σ (i₀ + 1), c j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j hj _ => ?_
          · intro i hi
            have hle : i ≤ i₀ := I.le_max' i hi
            have := (hIp i hi).2.1
            simp only [Finset.mem_Ico]; omega
          · have := hi₀.1
            simp only [Finset.mem_Ico] at hj
            exact hc j (by omega)
      _ ≤ η₀ := hi₀.2.2
  rw [← Finset.sum_filter]
  refine key _ fun i hi => ?_
  rw [Finset.mem_filter, Finset.mem_range] at hi
  exact ⟨hi.1, hi.2.1, hi.2.2.2⟩

/-- On the event where the summed conditional variances over `[σ, ρ)` are at most `η₀`, the
truncated transform is the whole increment `S ρ - S σ`. -/
private lemma sum_indicator_eq_of_le (x c : ℕ → ℝ) (σ ρ n : ℕ) {η₀ : ℝ}
    (hσρ : σ ≤ ρ) (hρn : ρ ≤ n) (hc : ∀ j < n, 0 ≤ c j)
    (hsmall : ∑ j ∈ Finset.Ico σ ρ, c j ≤ η₀) :
    ∑ i ∈ Finset.range n,
      (if σ ≤ i ∧ i < ρ ∧ ∑ j ∈ Finset.Ico σ (i + 1), c j ≤ η₀ then x i else 0) =
      ∑ i ∈ Finset.range ρ, x i - ∑ i ∈ Finset.range σ, x i := by
  have hcond : ∀ i, (σ ≤ i ∧ i < ρ ∧ ∑ j ∈ Finset.Ico σ (i + 1), c j ≤ η₀) ↔ (σ ≤ i ∧ i < ρ) := by
    intro i
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, le_trans ?_ hsmall⟩
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
        fun j hj _ => hc j ?_
      simp only [Finset.mem_Ico] at hj; omega
  simp_rw [hcond]
  rw [← Finset.sum_filter, ← Finset.sum_range_add_sum_Ico _ hσρ, add_sub_cancel_left]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

private lemma sum_Ico_eq_sum_indicator (c : ℕ → Ω → ℝ) (σ : Ω → ℕ) (i : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.Ico (σ ω) (i + 1), c j ω =
      ∑ j ∈ Finset.range (i + 1), {ω' | σ ω' ≤ j}.indicator (c j) ω := by
  have : ∀ j, {ω' | σ ω' ≤ j}.indicator (c j) ω = if σ ω ≤ j then c j ω else 0 := by
    intro j
    by_cases h : σ ω ≤ j <;> simp [h]
  simp_rw [this]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
  omega

/-- **Lenglart-type bound for a martingale difference row.** For stopping times `σ ≤ ρ ≤ n`,
`P(|S ρ - S σ| ≥ ε) ≤ P(∑_{σ ≤ j < ρ} E[x j² | f j] > η₀) + η₀ / ε²`.
Proof: truncate the transform `∑ 1_{σ ≤ i < ρ} x i` predictably once the summed conditional
variances would exceed `η₀`; the discrete Itô isometry bounds its second moment by `η₀`, and the
truncation is inactive on the event where the conditional variances stay below `η₀`. This is
the discrete form of Lenglart's domination inequality (E. Lenglart, *Relation de domination
entre deux processus*, Ann. IHP 13 (1977) 171–179) used by Jacod–Shiryaev, Lemma I.3.30. -/
theorem measure_abs_sub_stopped_le {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Filtration ℕ m} {x : ℕ → Ω → ℝ}
    (hx : ∀ i, StronglyMeasurable[f (i + 1)] (x i)) (hmds : ∀ i, μ[x i | f i] =ᵐ[μ] 0)
    (hL2 : ∀ i, MemLp (x i) 2 μ) {σ ρ : Ω → ℕ}
    (hσ : IsStoppingTime f (fun ω => (σ ω : WithTop ℕ)))
    (hρ : IsStoppingTime f (fun ω => (ρ ω : WithTop ℕ))) (n : ℕ)
    (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρn : ∀ ω, ρ ω ≤ n) {ε η₀ : ℝ} (hε : 0 < ε) (hη₀ : 0 < η₀) :
    μ {ω | ε ≤ |∑ i ∈ Finset.range (ρ ω), x i ω - ∑ i ∈ Finset.range (σ ω), x i ω|} ≤
      μ {ω | η₀ < ∑ j ∈ Finset.Ico (σ ω) (ρ ω), (μ[fun ω => x j ω ^ 2 | f j]) ω} +
        ENNReal.ofReal (η₀ / ε ^ 2) := by
  set c : ℕ → Ω → ℝ := fun j => μ[fun ω => x j ω ^ 2 | f j] with hc_def
  set A : ℕ → Set Ω := fun i =>
    {ω | σ ω ≤ i ∧ i < ρ ω ∧ ∑ j ∈ Finset.Ico (σ ω) (i + 1), c j ω ≤ η₀} with hA_def
  have hσle : ∀ i, MeasurableSet[f i] {ω | σ ω ≤ i} := by
    intro i
    simpa using hσ.measurableSet_le i
  have hρle : ∀ i, MeasurableSet[f i] {ω | ρ ω ≤ i} := by
    intro i
    simpa using hρ.measurableSet_le i
  have hAmeas : ∀ i, MeasurableSet[f i] (A i) := by
    intro i
    have hset : A i = {ω | σ ω ≤ i} ∩ ({ω | ρ ω ≤ i}ᶜ ∩
        (fun ω => ∑ j ∈ Finset.range (i + 1), {ω' | σ ω' ≤ j}.indicator (c j) ω) ⁻¹'
          Set.Iic η₀) := by
      ext ω
      simp only [hA_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_preimage, Set.mem_Iic, not_le, sum_Ico_eq_sum_indicator c σ i ω]
    rw [hset]
    refine (hσle i).inter ((hρle i).compl.inter ?_)
    have hg : Measurable[f i]
        (fun ω => ∑ j ∈ Finset.range (i + 1), {ω' | σ ω' ≤ j}.indicator (c j) ω) := by
      refine Finset.measurable_sum _ fun j hj => ?_
      have hji : j ≤ i := by simp at hj; omega
      exact (stronglyMeasurable_condExp.measurable.mono (f.mono hji) le_rfl).indicator
        (f.mono hji _ (hσle j))
    exact hg measurableSet_Iic
  set Y : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, (A i).indicator (x i) ω with hY
  have hind : ∀ (g : ℕ → Ω → ℝ) i ω, (A i).indicator (g i) ω =
      if σ ω ≤ i ∧ i < ρ ω ∧ ∑ j ∈ Finset.Ico (σ ω) (i + 1), c j ω ≤ η₀ then g i ω else 0 := by
    intro g i ω
    by_cases h : σ ω ≤ i ∧ i < ρ ω ∧ ∑ j ∈ Finset.Ico (σ ω) (i + 1), c j ω ≤ η₀
    · simp [hA_def, h]
    · simp [hA_def, h]
  have hcnn : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ c j ω := by
    rw [ae_all_iff]
    intro j
    exact condExp_nonneg (Eventually.of_forall fun ω => sq_nonneg (x j ω))
  -- second moment of the truncated transform
  have hY2 : ∫ ω, Y ω ^ 2 ∂μ ≤ η₀ := by
    rw [hY, integral_sq_sum_indicator hx hmds hL2 hAmeas n,
      ← integral_finsetSum _ fun i _ => integrable_condExp.indicator (f.le i _ (hAmeas i))]
    calc ∫ ω, ∑ i ∈ Finset.range n, (A i).indicator (c i) ω ∂μ ≤ ∫ _ω, η₀ ∂μ := by
          refine integral_mono_ae (integrable_finsetSum _ fun i _ =>
            integrable_condExp.indicator (f.le i _ (hAmeas i))) (integrable_const _) ?_
          filter_upwards [hcnn] with ω hω
          simp_rw [hind c]
          exact sum_indicator_le_of_nonneg (fun j => c j ω) (σ ω) (ρ ω) n hη₀.le
            fun j _ => hω j
      _ = η₀ := by simp
  have hYint : Integrable (fun ω => Y ω ^ 2) μ :=
    (memLp_finsetSum _ fun i _ => (hL2 i).indicator
      (f.le i _ (hAmeas i))).integrable_sq
  have hcheb : μ {ω | ε ^ 2 ≤ Y ω ^ 2} ≤ ENNReal.ofReal (η₀ / ε ^ 2) := by
    have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg (Y ω))
      hYint (ε ^ 2)
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h.trans hY2
  calc μ {ω | ε ≤ |∑ i ∈ Finset.range (ρ ω), x i ω - ∑ i ∈ Finset.range (σ ω), x i ω|}
      ≤ μ ({ω | η₀ < ∑ j ∈ Finset.Ico (σ ω) (ρ ω), c j ω} ∪ {ω | ε ^ 2 ≤ Y ω ^ 2}) := by
        refine measure_mono_ae ?_
        filter_upwards [hcnn] with ω hω hmem
        by_cases hsmall : η₀ < ∑ j ∈ Finset.Ico (σ ω) (ρ ω), c j ω
        · exact Or.inl hsmall
        · right
          push Not at hsmall
          have heq : Y ω = ∑ i ∈ Finset.range (ρ ω), x i ω - ∑ i ∈ Finset.range (σ ω), x i ω := by
            simp only [hY]
            simp_rw [hind x]
            exact sum_indicator_eq_of_le (fun i => x i ω) (fun j => c j ω) (σ ω) (ρ ω) n
              (hσρ ω) (hρn ω) (fun j _ => hω j) hsmall
          simp only [Set.mem_ofPred_eq] at hmem ⊢
          rw [heq, ← sq_abs (_ - _)]
          exact pow_le_pow_left₀ hε.le hmem 2
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl hcheb)

end

end OrientedLines.ContinuousNaturalTimeGridLenglart
