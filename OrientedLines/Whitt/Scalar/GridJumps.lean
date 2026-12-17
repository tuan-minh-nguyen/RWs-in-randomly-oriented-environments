-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/Scalar/GridJumps.lean.
module

public import OrientedLines.Whitt.Scalar.Lindeberg
public import OrientedLines.Whitt.Scalar.Sampling
public import OrientedLines.Whitt.Scalar.Maximal
public import Mathlib.Topology.Order.LeftRightLim

/-!
# Squared increments on fine deterministic grids

For a real càdlàg path with squared jumps bounded by `J`, we bound the
squared increments on sufficiently short intervals by `4 * J + ε`.
For a sequence of martingales we then choose a deterministic partition
in each row and verify the conditional Lindeberg condition.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace OrientedLines.Whitt.Scalar

/-- We compare the oscillation over short intervals with the jumps, including
a possible jump at the upper endpoint. -/
theorem exists_dist_sq_le_of_jump {T : ℝ≥0} {f : ℝ≥0 → ℝ} {J : ℝ}
    (hr : ∀ t, ContinuousWithinAt f (Ioi t) t)
    (hl : ∀ t, ∃ l, Tendsto f (𝓝[<] t) (𝓝 l))
    (hJ : 0 ≤ J) (hj : ∀ t ∈ Ioc 0 T, (f t - Function.leftLim f t) ^ 2 ≤ J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ≤ T, ∀ u, dist u s < δ → (f u - f s) ^ 2 < 4 * J + ε := by
  let U (s : ℝ≥0) := {u | (f s - f u) ^ 2 < J + ε / 4}
  have hU (s : ℝ≥0) (hs : s ∈ Icc 0 T) : U s ∈ 𝓝 s := by
    rw [← nhdsLT_sup_nhdsGE, mem_sup]
    constructor
    · have hb : (f s - Function.leftLim f s) ^ 2 ≤ J := by
        rcases hs.1.eq_or_lt with h | h
        · subst s
          rw [leftLim_eq_of_isBot (by exact fun _ => bot_le), sub_self, zero_pow (by decide : 2 ≠ 0)]
          exact hJ
        · exact hj s ⟨h, hs.2⟩
      exact (((tendsto_leftLim_of_tendsto (hl s)).const_sub (f s)).pow 2).eventually
        (gt_mem_nhds (by linarith))
    · have h := (continuousWithinAt_Ioi_iff_Ici.mp (hr s)).tendsto
      exact ((h.const_sub (f s)).pow 2).eventually (gt_mem_nhds (by
        rw [sub_self, zero_pow (by decide : 2 ≠ 0)]
        linarith))
  obtain ⟨δ, hδ, hnear⟩ :=
    Metric.uniformity_basis_dist.lebesgue_number_lemma_nhds isCompact_Icc hU
  refine ⟨δ, hδ, fun s hs u hu => ?_⟩
  obtain ⟨x, hx⟩ := hnear s ⟨bot_le, hs⟩
  have hxs : (f x - f s) ^ 2 < J + ε / 4 := hx (show dist s s < δ by simpa)
  have hxu : (f x - f u) ^ 2 < J + ε / 4 := hx (show dist s u < δ by rwa [dist_comm])
  nlinarith only [hxs, hxu, sq_nonneg (2 * f x - f u - f s)]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Maximum over the first `k` squared increments, with value zero if `k = 0`. -/
noncomputable def gridMaxSq (d : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  if h : (Finset.range k).Nonempty then
    (Finset.range k).sup' h (fun i ω => d i ω ^ 2)
  else 0

lemma le_gridMaxSq (d : ℕ → Ω → ℝ) {i k : ℕ} (hi : i < k) (ω : Ω) :
    d i ω ^ 2 ≤ gridMaxSq d k ω := by
  have h := Finset.mem_range.mpr hi
  rw [gridMaxSq, dif_pos (show (Finset.range k).Nonempty from ⟨i, h⟩), Finset.sup'_apply]
  exact Finset.le_sup' (fun i => d i ω ^ 2) h

lemma gridMaxSq_nonneg (d : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : 0 ≤ gridMaxSq d k ω := by
  by_cases h : 0 < k
  · exact (sq_nonneg _).trans (le_gridMaxSq d h ω)
  · simp [gridMaxSq, Nat.eq_zero_of_not_pos h]

lemma gridMaxSq_le {d : ℕ → Ω → ℝ} {k : ℕ} {ω : Ω} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i < k, d i ω ^ 2 ≤ C) : gridMaxSq d k ω ≤ C := by
  unfold gridMaxSq
  split
  · rw [Finset.sup'_apply]
    exact Finset.sup'_le _ _ fun i hi => h i (Finset.mem_range.mp hi)
  · exact hC

lemma measurable_gridMaxSq {d : ℕ → Ω → ℝ} (hd : ∀ i, Measurable (d i)) (k : ℕ) :
    Measurable (gridMaxSq d k) := by
  unfold gridMaxSq
  split
  · exact Finset.measurable_sup' _ fun i _ => (hd i).pow_const _
  · exact measurable_const

/-- We choose the number of intervals separately in each row. We need
no uniform moment bound across rows. -/
theorem exists_grid_lindeberg [IsProbabilityMeasure P] {T : ℝ≥0}
    {M : ℕ → ℝ≥0 → Ω → ℝ} {F : ℕ → Filtration ℝ≥0 mΩ}
    (hM : ∀ n, Martingale (M n) (F n) P) (h2 : ∀ n s, MemLp (M n s) 2 P)
    (hr : ∀ n, ∀ᵐ ω ∂P, ∀ s, ContinuousWithinAt (fun u => M n u ω) (Ioi s) s)
    (hl : ∀ n, ∀ᵐ ω ∂P, ∀ s, ∃ l, Tendsto (fun u => M n u ω) (𝓝[<] s) (𝓝 l))
    {J : ℕ → Ω → ℝ}
    (hJ : ∀ n, Integrable (J n) P) (hJ0 : ∀ n, 0 ≤ᵐ[P] J n)
    (hj : ∀ n, ∀ᵐ ω ∂P, ∀ s ∈ Ioc 0 T,
      (M n s ω - Function.leftLim (fun u => M n u ω) s) ^ 2 ≤ J n ω)
    (hlim : Tendsto (fun n => ∫ ω, J n ω ∂P) atTop (𝓝 0))
    (t : ℕ → ℕ → ℕ → ℝ≥0) (ht : ∀ n k, Monotone (t n k)) (hT : ∀ n k, t n k k ≤ T)
    (hmesh : ∀ n, ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ i < k,
      dist (t n k (i + 1)) (t n k i) < δ) :
    ∃ R : ℕ → ℕ, ∀ r : ℕ → ℕ, (∀ n, R n ≤ r n) →
      ∀ j : ℕ → ℕ, (∀ n, j n ≤ r n) → ∀ ε, 0 < ε →
        TendstoInMeasure P (fun n =>
          (MartDiffArray.ofGrid M F P hM h2 (fun m => t m (r m)) (fun m => ht m (r m)) j).lindeberg
            n ε) atTop 0 := by
  choose S hS hpath using fun n => exists_integrable_grid_bound (hM n) (h2 n) (t n) (ht n) (hT n)
  let D (n k i : ℕ) := M n (t n k (i + 1)) - M n (t n k i)
  let Y (n k : ℕ) := gridMaxSq (D n k) k
  let X (n k : ℕ) (ω : Ω) := max (Y n k ω - 4 * J n ω) 0
  have hYmeas (n k) : Measurable (Y n k) := by
    apply measurable_gridMaxSq
    intro i
    have hm (s) := ((hM n).stronglyMeasurable s).measurable.mono ((F n).le s) le_rfl
    exact (hm _).sub (hm _)
  have hYle (n k) : ∀ᵐ ω ∂P, Y n k ω ≤ 4 * S n ω := by
    filter_upwards [hpath n] with ω hω
    have hs : 0 ≤ S n ω := (sq_nonneg _).trans (hω k k le_rfl)
    apply gridMaxSq_le (by positivity)
    intro i hi
    have hu := hω k (i + 1) hi
    have hv := hω k i hi.le
    simp only [D, Pi.sub_apply]
    nlinarith only [hu, hv, sq_nonneg (M n (t n k (i + 1)) ω + M n (t n k i) ω)]
  have hYi (n k) : Integrable (Y n k) P := by
    refine Integrable.mono' ((hS n).const_mul 4) (hYmeas n k).aestronglyMeasurable ?_
    filter_upwards [hYle n k] with ω hω
    rwa [Real.norm_of_nonneg (gridMaxSq_nonneg _ _ _)]
  have hXi (n k) : Integrable (X n k) P :=
    ((hYi n k).sub ((hJ n).const_mul 4)).sup (integrable_const 0)
  have hXt (n) : Tendsto (fun k => ∫ ω, X n k ω ∂P) atTop (𝓝 0) := by
    have hXle (k) : ∀ᵐ ω ∂P, ‖X n k ω‖ ≤ 4 * S n ω := by
      filter_upwards [hYle n k, hJ0 n] with ω hω hjω
      change 0 ≤ J n ω at hjω
      rw [Real.norm_of_nonneg (show 0 ≤ X n k ω from le_max_right _ _)]
      exact (max_le (sub_le_self _ (by positivity)) (gridMaxSq_nonneg _ _ _)).trans hω
    have hXlim : ∀ᵐ ω ∂P, Tendsto (fun k => X n k ω) atTop (𝓝 0) := by
      filter_upwards [hr n, hl n, hj n, hJ0 n] with ω hrω hlω hjω hJω
      refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun k =>
        ha.trans_le (le_max_right _ _), fun ε hε => ?_⟩
      obtain ⟨δ, hδ, hu⟩ := exists_dist_sq_le_of_jump hrω hlω hJω hjω (half_pos hε)
      filter_upwards [hmesh n δ hδ] with k hk
      have hb : Y n k ω ≤ 4 * J n ω + ε / 2 := by
        change 0 ≤ J n ω at hJω
        refine gridMaxSq_le (by positivity) fun i hi => ?_
        exact (hu _ ((ht n k hi.le).trans (hT n k)) _ (hk i hi)).le
      exact max_lt (by linarith) hε
    have h := tendsto_integral_of_dominated_convergence (F := X n) (f := fun _ => 0)
      (fun ω => 4 * S n ω) (fun k => (hXi n k).aestronglyMeasurable) ((hS n).const_mul 4)
      hXle hXlim
    simpa using h
  have hchoice (n : ℕ) : ∃ r, ∀ k ≥ r, (∫ ω, X n k ω ∂P) < 1 / ((n : ℝ) + 1) :=
    eventually_atTop.mp ((hXt n).eventually (gt_mem_nhds (by positivity)))
  choose R hR using hchoice
  refine ⟨R, fun r hr' j hj' => ?_⟩
  let A := MartDiffArray.ofGrid M F P hM h2 (fun m => t m (r m)) (fun m => ht m (r m)) j
  apply A.lindeberg_of_maxSq (Y := fun n => Y n (r n)) (fun n => hYi n _)
    (fun n => ae_of_all _ fun ω => gridMaxSq_nonneg _ _ _)
    (fun n i hi => ae_of_all _ fun ω => le_gridMaxSq (D n (r n)) (hi.trans_le (hj' n)) ω)
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.add (hlim.const_mul 4)
  rw [mul_zero, add_zero] at h
  refine squeeze_zero (fun n => integral_nonneg fun ω => gridMaxSq_nonneg _ _ _) (fun n => ?_) h
  calc
    _ ≤ ∫ ω, X n (r n) ω + 4 * J n ω ∂P := by
      apply integral_mono (hYi n _) ((hXi n _).add ((hJ n).const_mul 4))
      intro ω
      exact sub_le_iff_le_add.mp (le_max_left _ _)
    _ ≤ _ := by
      rw [integral_add (hXi n _) ((hJ n).const_mul 4), integral_const_mul]
      exact add_le_add_left (hR n _ (hr' n)).le _

end OrientedLines.Whitt.Scalar
