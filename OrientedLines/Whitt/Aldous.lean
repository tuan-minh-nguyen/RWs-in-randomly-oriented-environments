-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/Aldous.lean.
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

Adapted from facebookresearch/atlas-lean at
5faf17acdf1a0302c05c508b386ff2b86804bebd,
MathlibExt/Probability/Martingale/MartingaleTightness.lean,
lines 362–366, 416–423 and 938–1081. The upstream licence and notice
are reproduced in THIRD_PARTY_NOTICES.md.
-/
module

public import OrientedLines.Whitt.Lenglart
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Aldous's condition for martingale difference arrays

We allow arbitrary deterministic row lengths tending to infinity. We apply
the discrete Lenglart inequality to a pair of stopping times in a row and
control the intervening conditional variance on a fixed partition of [0,1].

See Jacod and Shiryaev, *Limit Theorems for Stochastic Processes*, 2nd ed.,
Theorems VI.4.5(ii) and VI.4.13.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal
open OrientedLines.ContinuousNaturalTimeGridLenglart

namespace OrientedLines.Whitt

variable {Ω : Type*}

/-- An `ℕ`-valued random time, viewed in `WithTop ℕ`, is a stopping time iff each `{σ ≤ i}` is
`f i`-measurable. -/
theorem isStoppingTime_natCast_iff {m : MeasurableSpace Ω} {f : Filtration ℕ m} {σ : Ω → ℕ} :
    IsStoppingTime f (fun ω => (σ ω : WithTop ℕ)) ↔ ∀ i, MeasurableSet[f i] {ω | σ ω ≤ i} := by
  simp only [IsStoppingTime, Nat.cast_withTop, WithTop.coe_le_coe]

/-- Row `n` has `r n` increments. We compare its partial sums at two ordered
stopping times at most `⌊r n * θ⌋₊` steps apart, uniformly over both times. -/
def AldousCondition {m : MeasurableSpace Ω} (r : ℕ → ℕ)
    (𝓕 : ℕ → Filtration ℕ m) (ξ : ℕ → ℕ → Ω → ℝ)
    (μ : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ θ : ℝ, 0 < θ ∧ ∃ N : ℕ, ∀ n, N ≤ n →
    ∀ σ ρ : Ω → ℕ, IsStoppingTime (𝓕 n) (fun ω => (σ ω : WithTop ℕ)) →
      IsStoppingTime (𝓕 n) (fun ω => (ρ ω : WithTop ℕ)) →
      (∀ ω, σ ω ≤ ρ ω ∧ ρ ω ≤ σ ω + ⌊(r n : ℝ) * θ⌋₊ ∧ ρ ω ≤ r n) →
      μ {ω | ε ≤ |∑ i ∈ Finset.range (ρ ω), ξ n i ω - ∑ i ∈ Finset.range (σ ω), ξ n i ω|} ≤
        ENNReal.ofReal η

/-- We estimate an increment of a nondecreasing sequence between two indices
at distance at most `⌊n / M⌋` by comparison with the identity at mesh `1 / M`. -/
private lemma sub_le_of_grid (V : ℕ → ℝ) (n M : ℕ) (hM : 0 < M) (hn : 0 < n)
    (hmono : ∀ a b, a ≤ b → b ≤ n → V a ≤ V b) {Δ : ℝ}
    (hdev : ∀ j < M + 3,
      |V ⌊(n : ℝ) * min ((j : ℝ) / M) 1⌋₊ - min ((j : ℝ) / M) 1| ≤ Δ)
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) (hbL : b ≤ a + ⌊(n : ℝ) * (1 / M)⌋₊) :
    V b - V a ≤ 2 / M + 2 * Δ := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  set j := a * M / n with hj
  have hjM : j ≤ M := by
    rw [hj]; exact Nat.div_le_of_le_mul (by nlinarith)
  have hjn : j * n ≤ a * M := Nat.div_mul_le_self _ _
  have hjlt : a * M < (j + 1) * n := by
    rw [hj, add_mul, one_mul]
    have := Nat.div_add_mod (a * M) n
    have := Nat.mod_lt (a * M) hn
    nlinarith
  have hfl : ⌊(n : ℝ) * (1 / M)⌋₊ = n / M := by
    rw [mul_one_div]; exact Nat.floor_div_eq_div n M
  have hbM : b * M ≤ a * M + n := by
    have h1 : b * M ≤ (a + n / M) * M := Nat.mul_le_mul_right M (hfl ▸ hbL)
    have h2 : n / M * M ≤ n := Nat.div_mul_le_self n M
    nlinarith
  set s : ℕ → ℝ := fun j => min ((j : ℝ) / M) 1 with hs
  have hsj : s j = (j : ℝ) / M := by
    simp only [hs]; rw [min_eq_left]; rw [div_le_one hMR]; exact_mod_cast hjM
  have hlow : ⌊(n : ℝ) * s j⌋₊ ≤ a := by
    rw [hsj]
    refine Nat.floor_le_of_le ?_
    rw [mul_div_assoc', div_le_iff₀ hMR]
    exact_mod_cast (show n * j ≤ a * M by linarith [hjn])
  have hhigh : b ≤ ⌊(n : ℝ) * s (j + 2)⌋₊ := by
    by_cases hj2 : j + 2 ≤ M
    · have : s (j + 2) = ((j + 2 : ℕ) : ℝ) / M := by
        simp only [hs]; rw [min_eq_left]; rw [div_le_one hMR]; exact_mod_cast hj2
      rw [this]
      refine Nat.le_floor ?_
      rw [mul_div_assoc', le_div_iff₀ hMR]
      have : b * M ≤ n * (j + 2) := by nlinarith
      exact_mod_cast this
    · have : s (j + 2) = 1 := by
        simp only [hs]; rw [min_eq_right]; rw [one_le_div hMR]; push_cast
        exact_mod_cast (show M ≤ j + 2 by omega)
      rw [this, mul_one, Nat.floor_natCast]; exact hbn
  have hsle : ∀ k, s k ≤ 1 := fun k => min_le_right _ _
  have hfloor_n : ∀ k, ⌊(n : ℝ) * s k⌋₊ ≤ n := fun k =>
    Nat.floor_le_of_le (by nlinarith [hsle k])
  have h1 := hdev j (by omega)
  have h2 := hdev (j + 2) (by omega)
  have hgap : s (j + 2) - s j ≤ 2 / M := by
    rw [hsj]
    have : s (j + 2) ≤ ((j + 2 : ℕ) : ℝ) / M := min_le_left _ _
    have : ((j + 2 : ℕ) : ℝ) / M - (j : ℝ) / M = 2 / M := by push_cast; ring
    linarith
  have hVb := hmono b _ hhigh (hfloor_n _)
  have hVa : V ⌊(n : ℝ) * s j⌋₊ ≤ V a := hmono _ a hlow (hab.trans hbn)
  have := abs_le.1 h1
  have := abs_le.1 h2
  simp only [hs] at *
  linarith

/-- Under convergence of the predictable quadratic variation in probability
to the identity at each fixed time, we have Aldous's condition. -/
theorem aldousCondition_of_martingaleDifference {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝓕 : ℕ → Filtration ℕ m} {ξ : ℕ → ℕ → Ω → ℝ}
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (hξ : ∀ n i, StronglyMeasurable[𝓕 n (i + 1)] (ξ n i))
    (hmds : ∀ n i, μ[ξ n i | 𝓕 n i] =ᵐ[μ] 0) (hL2 : ∀ n i, MemLp (ξ n i) 2 μ)
    (hQV : ∀ t ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure μ
      (fun (n : ℕ) ω => ∑ j ∈ Finset.range ⌊(r n : ℝ) * t⌋₊, (μ[fun ω => ξ n j ω ^ 2 | 𝓕 n j]) ω)
      atTop (fun _ => t)) :
    AldousCondition r 𝓕 ξ μ := by
  intro ε hε η hη
  set η₀ := ε ^ 2 * η / 2 with hη₀
  have hη₀pos : 0 < η₀ := by positivity
  set M : ℕ := ⌈8 / η₀⌉₊ + 1 with hM
  have hMpos : 0 < M := Nat.succ_pos _
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have h2M : 2 / (M : ℝ) ≤ η₀ / 4 := by
    rw [div_le_iff₀ hMR]
    have : 8 / η₀ ≤ (M : ℝ) := by rw [hM]; push_cast; linarith [Nat.le_ceil (8 / η₀)]
    rw [div_le_iff₀ hη₀pos] at this
    linarith
  set Δ := η₀ / 4 with hΔ
  set s : ℕ → ℝ := fun j => min ((j : ℝ) / M) 1 with hs
  have hsI : ∀ j, s j ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  set V : ℕ → ℕ → Ω → ℝ := fun n k ω =>
    ∑ j ∈ Finset.range k, (μ[fun ω => ξ n j ω ^ 2 | 𝓕 n j]) ω with hV
  set G : ℕ → Set Ω := fun n => ⋃ j ∈ Finset.range (M + 3),
    {ω | ENNReal.ofReal Δ ≤ edist (V n ⌊(r n : ℝ) * s j⌋₊ ω) (s j)} with hG
  have hGlim : Tendsto (fun n => ∑ j ∈ Finset.range (M + 3),
      μ {ω | ENNReal.ofReal Δ ≤ edist (V n ⌊(r n : ℝ) * s j⌋₊ ω) (s j)}) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∑ _j ∈ Finset.range (M + 3), (0 : ℝ≥0∞) by simp]
    exact tendsto_finsetSum _ fun j _ => hQV (s j) (hsI j) (ENNReal.ofReal Δ)
      (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hGlim).2 (ENNReal.ofReal (η / 2))
    (ENNReal.ofReal_pos.2 (by positivity)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hr.eventually (eventually_ge_atTop 1))
  refine ⟨1 / M, by positivity, max N N₁, fun n hn σ ρ hσ hρ hσρ => ?_⟩
  have hn1 : 0 < r n := hN₁ n ((le_max_right _ _).trans hn)
  have hL := measure_abs_sub_stopped_le (fun i => hξ n i) (hmds n) (hL2 n) hσ hρ (r n)
    (fun ω => (hσρ ω).1) (fun ω => (hσρ ω).2.2) hε hη₀pos
  have hcnn : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ (μ[fun ω => ξ n j ω ^ 2 | 𝓕 n j]) ω := by
    rw [ae_all_iff]
    exact fun j => condExp_nonneg (Eventually.of_forall fun ω => sq_nonneg (ξ n j ω))
  have hsub : μ {ω | η₀ < ∑ j ∈ Finset.Ico (σ ω) (ρ ω), (μ[fun ω => ξ n j ω ^ 2 | 𝓕 n j]) ω} ≤
      μ (G n) := by
    refine measure_mono_ae ?_
    filter_upwards [hcnn] with ω hω hbig
    change η₀ < ∑ j ∈ Finset.Ico (σ ω) (ρ ω), (μ[fun z => ξ n j z ^ 2 | 𝓕 n j]) ω at hbig
    change ω ∈ G n
    by_contra hG'
    simp only [hG, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, not_exists,
      not_le] at hG'
    have hmono : ∀ a b, a ≤ b → b ≤ r n → V n a ω ≤ V n b ω := by
      intro a b hab _
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hab)
        fun j _ _ => hω j
    have hgrid := sub_le_of_grid (fun k => V n k ω) (r n) M hMpos hn1 hmono (Δ := Δ)
      (fun j hj => by
        have := (edist_lt_ofReal.1 (hG' j hj)).le
        rw [Real.dist_eq] at this
        exact this) (hσρ ω).1 (hσρ ω).2.2 (hσρ ω).2.1
    rw [Finset.sum_Ico_eq_sub _ (hσρ ω).1] at hbig
    simp only [hV] at hgrid
    linarith only [hbig, hgrid, h2M, hΔ, hη₀pos]
  have hGle : μ (G n) ≤ ENNReal.ofReal (η / 2) :=
    (measure_biUnion_finset_le _ _).trans (hN n ((le_max_left _ _).trans hn)).le
  calc _ ≤ _ := hL
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
        refine add_le_add (hsub.trans hGle) (le_of_eq ?_)
        congr 1
        rw [hη₀]; field_simp
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end OrientedLines.Whitt
