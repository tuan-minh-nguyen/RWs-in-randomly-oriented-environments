-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/Scalar/Approximation.lean.
module

public import OrientedLines.Whitt.Scalar.GridJumps
public import OrientedLines.Whitt.GridConvergence
public import OrientedLines.Whitt.Polygon

/-! # Uniform approximation of a càdlàg martingale on a deterministic grid

We control the error by the largest jump on each sample path. We then choose
the mesh of each row so that the error tends to zero in probability for any
bounded measurable distance dominated by the uniform distance. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace OrientedLines.Whitt.Scalar

noncomputable section
variable {Ω : Type*}

/-- The interpolation of the sampled increments starts at zero. -/
def gridPolygon (M : ℝ≥0 → Ω → ℝ) (k : ℕ) :=
  arrayPolygon k (fun i => M (regularGrid 1 k (i + 1)) - M (regularGrid 1 k i))

theorem gridPolygon_error {M : ℝ≥0 → Ω → ℝ} {ω : Ω} {J : ℝ}
    (h0 : M 0 ω = 0)
    (hr : ∀ t, ContinuousWithinAt (fun s => M s ω) (Ioi t) t)
    (hl : ∀ t, ∃ l, Tendsto (fun s => M s ω) (𝓝[<] t) (𝓝 l))
    (hJ : 0 ≤ J) (hj : ∀ t ∈ Ioc (0 : ℝ≥0) 1,
      (M t ω - Function.leftLim (fun s => M s ω) t) ^ 2 ≤ J)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : Set.Icc (0 : ℝ) 1,
      |M ⟨t.val, t.property.1⟩ ω - gridPolygon M k ω t| ≤ 2 * √(4 * J + ε) := by
  obtain ⟨δ, hδ, hu⟩ := exists_dist_sq_le_of_jump hr hl hJ hj hε
  have hlim : Tendsto (fun k : ℕ => (1 : ℝ) / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [regularGrid_mesh 1 δ hδ, hlim.eventually (gt_mem_nhds hδ),
    eventually_gt_atTop 0] with k hmesh hk hk0
  intro t
  let i := ⌊(k : ℝ) * t.val⌋₊
  let s : ℝ≥0 := ⟨t.val, t.property.1⟩
  have hnear : dist (regularGrid 1 k i) s < δ := by
    change dist ((regularGrid 1 k i : ℝ≥0) : ℝ) t.val < δ
    have hf := regularGrid_floor_bounds hk0 t.property.1
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hf.2)]
    exact lt_trans (by linarith [hf.1]) hk
  have hstep := abs_sum_sub_arrayPolygon_le k
    (fun j => M (regularGrid 1 k (j + 1)) - M (regularGrid 1 k j)) ω
    (Real.sqrt_nonneg (4 * J + ε)) (fun j hj' => Real.le_sqrt_of_sq_le (by
      rw [sq_abs]
      exact (hu _ ((regularGrid_mono 1 k hj'.le).trans (regularGrid_end_le 1 k)) _
        (hmesh j hj')).le)) t
  simp only [Pi.sub_apply, Finset.sum_range_sub (fun j => M (regularGrid 1 k j) ω),
    regularGrid_zero, h0, sub_zero] at hstep
  rw [two_mul]
  refine (abs_sub_le _ (M (regularGrid 1 k i) ω) _).trans (add_le_add ?_ hstep)
  rw [abs_sub_comm]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact (hu s t.property.2 _ hnear).le)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- We choose a deterministic grid in each row from a pathwise
bound on the squared distance. The bound may hold only on sufficiently
fine grids, with the threshold depending on the sample point. -/
theorem exists_grid_distance {J : ℕ → Ω → ℝ}
    (hJ : ∀ n, Integrable (J n) P) (hJ0 : ∀ n, 0 ≤ᵐ[P] J n)
    (hlim : Tendsto (fun n => ∫ ω, J n ω ∂P) atTop (𝓝 0))
    (D : ℕ → ℕ → Ω → ℝ) (hDm : ∀ n k, Measurable (D n k))
    (hD : ∀ n k ω, D n k ω ∈ Icc (0 : ℝ) 1)
    (herr : ∀ n, ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, D n k ω ^ 2 < 16 * J n ω + ε) :
    ∃ R : ℕ → ℕ, ∀ r : ℕ → ℕ, (∀ n, R n ≤ r n) →
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.real {ω | ε ≤ D n (r n) ω}) atTop (𝓝 0) := by
  let X n k ω := max ((D n k ω) ^ 2 - 16 * J n ω) 0
  have hi (n k) : Integrable (fun ω => D n k ω ^ 2) P := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ((hDm n k).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hD n k ω).1 (hD n k ω).2
  have hXi n k : Integrable (X n k) P :=
    ((hi n k).sub ((hJ n).const_mul 16)).sup (integrable_const 0)
  have hXt (n) : Tendsto (fun k => ∫ ω, X n k ω ∂P) atTop (𝓝 0) := by
    have hb k : ∀ᵐ ω ∂P, ‖X n k ω‖ ≤ 1 := by
      filter_upwards [hJ0 n] with ω h
      rw [Real.norm_of_nonneg (show 0 ≤ X n k ω from le_max_right _ _)]
      exact max_le ((sub_le_self _ (mul_nonneg (by norm_num) h)).trans
        (pow_le_one₀ (hD n k ω).1 (hD n k ω).2)) zero_le_one
    have ht : ∀ᵐ ω ∂P, Tendsto (fun k => X n k ω) atTop (𝓝 0) := by
      filter_upwards [herr n] with ω hω
      refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun k =>
        ha.trans_le (le_max_right _ _), fun ε hε => ?_⟩
      filter_upwards [hω ε hε] with k hk
      exact max_lt (by linarith) hε
    simpa using tendsto_integral_of_dominated_convergence (F := X n) (f := fun _ => 0)
      (fun _ => 1) (fun k => (hXi n k).aestronglyMeasurable) (integrable_const _) hb ht
  have hchoice : ∀ n, ∃ R, ∀ k ≥ R, ∫ ω, X n k ω ∂P < 1 / ((n : ℝ) + 1) :=
    fun n => eventually_atTop.mp ((hXt n).eventually (gt_mem_nhds (by positivity)))
  choose R hR using hchoice
  refine ⟨R, fun r hr' ε hε => ?_⟩
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.add (hlim.const_mul 16)).div_const (ε ^ 2)
  rw [mul_zero, add_zero, zero_div] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h
  rw [le_div_iff₀ (by positivity), mul_comm]
  have hsub : {ω | ε ≤ D n (r n) ω} ⊆ {ω | ε ^ 2 ≤ D n (r n) ω ^ 2} :=
    fun _ hω => pow_le_pow_left₀ hε.le hω 2
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg ε)).trans ?_
  refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (hi n (r n)) _).trans ?_
  calc
    _ ≤ ∫ ω, X n (r n) ω + 16 * J n ω ∂P :=
      integral_mono (hi n _) ((hXi n _).add ((hJ n).const_mul 16))
        fun _ => sub_le_iff_le_add.mp (le_max_left _ _)
    _ ≤ _ := by
      rw [integral_add (hXi n _) ((hJ n).const_mul 16), integral_const_mul]
      exact add_le_add_left (hR n _ (hr' n)).le _

/-- The grid may be refined further to meet the variance and Lindeberg
conditions. We only require measurability for the distance at each fixed mesh. -/
theorem exists_grid_approximation {M : ℕ → ℝ≥0 → Ω → ℝ}
    (h0 : ∀ n, M n 0 =ᵐ[P] 0)
    (hr : ∀ n, ∀ᵐ ω ∂P, ∀ s, ContinuousWithinAt (fun u => M n u ω) (Ioi s) s)
    (hl : ∀ n, ∀ᵐ ω ∂P, ∀ s, ∃ l, Tendsto (fun u => M n u ω) (𝓝[<] s) (𝓝 l))
    {J : ℕ → Ω → ℝ}
    (hJ : ∀ n, Integrable (J n) P) (hJ0 : ∀ n, 0 ≤ᵐ[P] J n)
    (hj : ∀ n, ∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ≥0) 1,
      (M n s ω - Function.leftLim (fun u => M n u ω) s) ^ 2 ≤ J n ω)
    (hlim : Tendsto (fun n => ∫ ω, J n ω ∂P) atTop (𝓝 0))
    (D : ℕ → ℕ → Ω → ℝ) (hDm : ∀ n k, Measurable (D n k))
    (hD : ∀ n k ω, D n k ω ∈ Icc (0 : ℝ) 1)
    (hbound : ∀ n k ω c, 0 ≤ c → (∀ t : Set.Icc (0 : ℝ) 1,
      |M n ⟨t.val, t.property.1⟩ ω - gridPolygon (M n) k ω t| ≤ c) → D n k ω ≤ c) :
    ∃ R : ℕ → ℕ, ∀ r : ℕ → ℕ, (∀ n, R n ≤ r n) →
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.real {ω | ε ≤ D n (r n) ω}) atTop (𝓝 0) := by
  refine exists_grid_distance hJ hJ0 hlim D hDm hD fun n => ?_
  filter_upwards [h0 n, hr n, hl n, hJ0 n, hj n] with ω hzero hright hleft hpos hjump
  intro ε hε
  change 0 ≤ J n ω at hpos
  filter_upwards [gridPolygon_error (M := M n) (ω := ω) hzero hright hleft hpos hjump
    (show 0 < ε / 8 by positivity)] with k hk
  have hs := pow_le_pow_left₀ (hD n k ω).1 (hbound n k ω _ (by positivity) hk) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hs
  linarith

end
end OrientedLines.Whitt.Scalar
