-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/GridMesh.lean.
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous brackets on deterministic partitions

For each continuous nondecreasing bracket, we control the sum of the
expected values of `x * min x 1` over the increments `x` as the mesh tends
to zero. We choose a sufficiently fine partition separately for each
member of the sequence.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace OrientedLines.Whitt

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- On a fixed interval, we apply dominated convergence with
the total bracket increment as an integrable bound. -/
theorem tendsto_grid_sum_integral_min {T : ℝ≥0} {B : ℝ≥0 → Ω → ℝ}
    (hB : ∀ u, Integrable (B u) μ)
    (hc : ∀ᵐ ω ∂μ, Continuous (fun u => B u ω))
    (hm : ∀ᵐ ω ∂μ, Monotone (fun u => B u ω))
    (t : ℕ → ℕ → ℝ≥0) (ht : ∀ k, Monotone (t k))
    (hT : ∀ k, t k k ≤ T)
    (hmesh : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ i < k, dist (t k (i+1)) (t k i) < δ) :
    Tendsto (fun k => ∑ i ∈ Finset.range k,
      ∫ ω, (B (t k (i+1)) ω - B (t k i) ω) *
        min (B (t k (i+1)) ω - B (t k i) ω) 1 ∂μ) atTop (𝓝 0) := by
  let D (k i : ℕ) := B (t k (i+1)) - B (t k i)
  let S (k : ℕ) (ω : Ω) := ∑ i ∈ Finset.range k, D k i ω * min (D k i ω) 1
  let C := B T - B 0
  have hD (k i) : Integrable (fun ω => D k i ω * min (D k i ω) 1) μ := by
    have hi : Integrable (D k i) μ := (hB _).sub (hB _)
    refine hi.mul_bdd (hi.aemeasurable.min aemeasurable_const).aestronglyMeasurable (c := 1) ?_
    filter_upwards [hm] with ω hmono
    have h0 : 0 ≤ D k i ω := sub_nonneg.mpr (hmono (ht k i.le_succ))
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min h0 zero_le_one)]
    exact min_le_right _ _
  have hS (k) : Integrable (S k) μ := integrable_finsetSum _ fun i _ => hD k i
  have hsum (k) : (∫ ω, S k ω ∂μ) = ∑ i ∈ Finset.range k,
      ∫ ω, (B (t k (i+1)) ω - B (t k i) ω) *
        min (B (t k (i+1)) ω - B (t k i) ω) 1 ∂μ :=
    integral_finsetSum _ fun i _ => hD k i
  simp_rw [← hsum]
  have hnonneg (k ω) (hmono : Monotone (fun u => B u ω)) : 0 ≤ S k ω := by
    refine Finset.sum_nonneg fun i _ => ?_
    have h0 : 0 ≤ D k i ω := sub_nonneg.mpr (hmono (ht k i.le_succ))
    exact mul_nonneg h0 (le_min h0 zero_le_one)
  have hbound (k ω) (hmono : Monotone (fun u => B u ω)) {a : ℝ} (ha : 0 ≤ a)
      (had : ∀ i < k, min (D k i ω) 1 ≤ a) : S k ω ≤ a * C ω := by
    calc
      S k ω ≤ ∑ i ∈ Finset.range k, a * D k i ω := by
        apply Finset.sum_le_sum
        intro i hi
        rw [mul_comm (D k i ω)]
        exact mul_le_mul_of_nonneg_right (had i (Finset.mem_range.mp hi))
          (sub_nonneg.mpr (hmono (ht k i.le_succ)))
      _ = a * (B (t k k) ω - B (t k 0) ω) := by
        rw [← Finset.mul_sum, show (∑ i ∈ Finset.range k, D k i ω) =
          B (t k k) ω - B (t k 0) ω from Finset.sum_range_sub (fun i => B (t k i) ω) k]
      _ ≤ a * C ω := mul_le_mul_of_nonneg_left
        (sub_le_sub (hmono (hT k)) (hmono bot_le)) ha
  rw [← integral_zero Ω ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence C
    (fun k => (hS k).aestronglyMeasurable) ((hB T).sub (hB 0)) ?_ ?_
  · intro k
    filter_upwards [hm] with ω hmono
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg k ω hmono)]
    exact (hbound k ω hmono zero_le_one (fun _ _ => min_le_right _ _)).trans_eq (one_mul _)
  · filter_upwards [hm, hc] with ω hmono hcont
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous
      (hcont.continuousOn (s := Icc 0 T))
    have hC : 0 ≤ C ω := sub_nonneg.mpr (hmono bot_le)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε / (C ω + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
    filter_upwards [hmesh δ hδ] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg k ω hmono)]
    refine lt_of_le_of_lt (hbound k ω hmono hη.le ?_) ?_
    · intro i hi
      have h := hδ' (t k (i+1)) ⟨bot_le, (ht k hi).trans (hT k)⟩
        (t k i) ⟨bot_le, (ht k hi.le).trans (hT k)⟩ (hk i hi)
      rw [Real.dist_eq] at h
      exact (min_le_left _ _).trans ((le_abs_self _).trans h.le)
    · calc
        η * C ω < η * (C ω + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη
        _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma exists_sum_prefix_tendsto_zero {f : ℕ → ℕ → ℕ → ℝ}
    (h0 : ∀ n k i, 0 ≤ f n k i)
    (h : ∀ n, Tendsto (fun k => ∑ i ∈ Finset.range k, f n k i) atTop (𝓝 0)) :
    ∃ R : ℕ → ℕ, ∀ r : ℕ → ℕ, (∀ n, R n ≤ r n) →
      ∀ j : ℕ → ℕ, (∀ n, j n ≤ r n) →
        Tendsto (fun n => ∑ i ∈ Finset.range (j n), f n (r n) i) atTop (𝓝 0) := by
  have hR (n : ℕ) := eventually_atTop.1
    ((h n).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)))
  choose R hR using hR
  refine ⟨R, fun r hr j hj => squeeze_zero
    (fun n => Finset.sum_nonneg fun i _ => h0 n (r n) i)
    (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hj n))
    (fun i _ _ => h0 n (r n) i)).trans (hR n (r n) (hr n)).le

/-- We choose a deterministic lower bound on the number of intervals in
each row. The estimate holds for all finer partitions in the specified
sequence and for every initial segment of each row. -/
theorem exists_grid_sum_integral_min {T : ℝ≥0} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : ∀ n u, Integrable (B n u) μ)
    (hc : ∀ n, ∀ᵐ ω ∂μ, Continuous (fun u => B n u ω))
    (hm : ∀ n, ∀ᵐ ω ∂μ, Monotone (fun u => B n u ω))
    (t : ℕ → ℕ → ℕ → ℝ≥0) (ht : ∀ n k, Monotone (t n k))
    (hT : ∀ n k, t n k k ≤ T)
    (hmesh : ∀ n, ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      ∀ i < k, dist (t n k (i+1)) (t n k i) < δ) :
    ∃ R : ℕ → ℕ, ∀ r : ℕ → ℕ, (∀ n, R n ≤ r n) →
      ∀ j : ℕ → ℕ, (∀ n, j n ≤ r n) →
        Tendsto (fun n => ∑ i ∈ Finset.range (j n),
          ∫ ω, (B n (t n (r n) (i+1)) ω - B n (t n (r n) i) ω) *
            min (B n (t n (r n) (i+1)) ω - B n (t n (r n) i) ω) 1 ∂μ)
            atTop (𝓝 0) :=
  exists_sum_prefix_tendsto_zero
    (f := fun n k i => ∫ ω, (B n (t n k (i+1)) ω - B n (t n k i) ω) *
      min (B n (t n k (i+1)) ω - B n (t n k i) ω) 1 ∂μ)
    (fun n k i => integral_nonneg_of_ae (by
      filter_upwards [hm n] with ω hmono
      have h0 := sub_nonneg.mpr (hmono (ht n k i.le_succ))
      exact mul_nonneg h0 (le_min h0 zero_le_one)))
    (fun n => tendsto_grid_sum_integral_min (hB n) (hc n) (hm n) (t n) (ht n) (hT n) (hmesh n))

/-- The equally spaced grid with `k` steps on `[0,T]`. -/
noncomputable def regularGrid (T : ℝ≥0) (k i : ℕ) : ℝ≥0 := (i : ℝ≥0) * T / k

lemma regularGrid_mono (T : ℝ≥0) (k : ℕ) : Monotone (regularGrid T k) := by
  intro i j hij
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) bot_le) bot_le

@[simp] lemma regularGrid_zero (T : ℝ≥0) (k : ℕ) : regularGrid T k 0 = 0 := by
  simp [regularGrid]

lemma regularGrid_end (T : ℝ≥0) {k : ℕ} (hk : 0 < k) : regularGrid T k k = T := by
  rw [regularGrid, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

lemma regularGrid_end_le (T : ℝ≥0) (k : ℕ) : regularGrid T k k ≤ T := by
  rcases k.eq_zero_or_pos with h|h
  · rw [h, regularGrid_zero]
    exact bot_le
  · exact (regularGrid_end T h).le

lemma regularGrid_mesh (T : ℝ≥0) : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
    ∀ i < k, dist (regularGrid T k (i+1)) (regularGrid T k i) < δ := by
  have h : Tendsto (fun k : ℕ => (T : ℝ) / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  intro δ hδ
  filter_upwards [h.eventually (gt_mem_nhds hδ)] with k hk
  intro i _
  change dist ((regularGrid T k (i+1) : ℝ≥0) : ℝ) ((regularGrid T k i : ℝ≥0) : ℝ) < δ
  simp only [Real.dist_eq, regularGrid, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
    Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_div, add_sub_cancel_left]
  rwa [abs_of_nonneg (by positivity)]

end OrientedLines.Whitt
