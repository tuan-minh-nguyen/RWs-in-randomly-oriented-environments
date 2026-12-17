-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/GridConvergence.lean.
module

public import OrientedLines.Whitt.GridMesh
public import OrientedLines.Whitt.Scalar.Sampling
public import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Predictable quadratic variation of sampled martingales

Assume that the continuous brackets converge in probability to a linear function
at each fixed time. We choose sufficiently fine deterministic grids on
`[0,1]` so that the discrete predictable quadratic variations converge in
probability at each fixed time on the same interval.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory Set Topology
open scoped NNReal

namespace OrientedLines.Whitt

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

lemma regularGrid_floor_bounds {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    t - 1 / (k : ℝ) < (regularGrid 1 k ⌊(k : ℝ) * t⌋₊ : ℝ) ∧
      (regularGrid 1 k ⌊(k : ℝ) * t⌋₊ : ℝ) ≤ t := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [regularGrid, NNReal.coe_div, mul_one,
    NNReal.coe_natCast]
  constructor
  · rw [lt_div_iff₀ hk', sub_mul, div_mul_cancel₀ _ hk'.ne', mul_comm t]
    linarith [Nat.lt_floor_add_one ((k : ℝ) * t)]
  · rw [div_le_iff₀ hk', mul_comm t]
    exact Nat.floor_le (by positivity)

/-- For a nondecreasing bracket, we compare the value at the preceding
grid point with the values at two deterministic times. -/
theorem tendstoInMeasure_regularGrid_floor {P : Measure Ω}
    {B : ℕ → ℝ≥0 → Ω → ℝ} (hm : ∀ n, ∀ᵐ ω ∂P, Monotone (fun u => B n u ω))
    {v : ℝ} (hv : 0 < v)
    (hV : ∀ t : ℝ≥0, t ≤ 1 → TendstoInMeasure P (fun n => B n t) atTop (fun _ => v * (t : ℝ)))
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TendstoInMeasure P (fun n => B n (regularGrid 1 (r n) ⌊(r n : ℝ) * t⌋₊))
      atTop (fun _ => v * t) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let u : ℝ≥0 := ⟨t, ht.1⟩
  let δ := ε / 2 / v
  have hδ : 0 < δ := by unfold δ; positivity
  have hvδ : v * δ = ε / 2 := mul_div_cancel₀ _ hv.ne'
  let l := (t - δ).toNNReal
  have hu : u ≤ 1 := NNReal.coe_le_coe.mp ht.2
  have hl : l ≤ 1 := le_trans (Real.toNNReal_le_iff_le_coe.mpr
    (show t - δ ≤ (u : ℝ) from sub_le_self t hδ.le)) hu
  have hl' : v * (t - δ) ≤ v * (l : ℝ) := mul_le_mul_of_nonneg_left (Real.le_coe_toNNReal _) hv.le
  have hlim := (tendstoInMeasure_iff_dist.mp (hV l hl) _ (half_pos hε)).add
    (tendstoInMeasure_iff_dist.mp (hV u hu) _ (half_pos hε))
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  have hmesh : Tendsto (fun n => 1 / (r n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hr
  filter_upwards [hr.eventually (eventually_gt_atTop 0),
    hmesh.eventually (gt_mem_nhds hδ)] with n hn hn'
  let a := regularGrid 1 (r n) ⌊(r n : ℝ) * t⌋₊
  obtain ⟨ha, hb⟩ := regularGrid_floor_bounds hn ht.1
  have hla : l ≤ a :=
    Real.toNNReal_le_iff_le_coe.mpr ((sub_le_sub_left hn'.le t).trans ha.le)
  have hau : a ≤ u := NNReal.coe_le_coe.mp hb
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hm n] with ω hmono
  intro hω
  change ε ≤ dist (B n a ω) (v * t) at hω
  change ε / 2 ≤ dist (B n l ω) (v * (l : ℝ)) ∨ ε / 2 ≤ dist (B n u ω) (v * t)
  by_contra! h
  rw [Real.dist_eq, le_abs] at hω
  simp only [Real.dist_eq, abs_lt] at h
  rcases hω with hω | hω <;> linarith [hmono hla, hmono hau]

open Scalar.MartDiffArray

/-- We may choose the row lengths large enough simultaneously for all
fixed observation times in the predictable quadratic variation hypothesis
of the functional central limit theorem. -/
theorem exists_regularGrid_condVar_linear (M : ℕ → ℝ≥0 → Ω → ℝ) (F : ℕ → Filtration ℝ≥0 mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hM : ∀ n, Martingale (M n) (F n) P) (h2 : ∀ n s, MemLp (M n s) 2 P)
    {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : ∀ n, Martingale (fun s ω => M n s ω ^ 2 - B n s ω) (F n) P)
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun u => B n u ω))
    (hm : ∀ n, ∀ᵐ ω ∂P, Monotone (fun u => B n u ω))
    (h0 : ∀ n, B n 0 =ᵐ[P] 0)
    {v : ℝ} (hv : 0 < v)
    (hV : ∀ t : ℝ≥0, t ≤ 1 → TendstoInMeasure P (fun n => B n t) atTop (fun _ => v * (t : ℝ))) :
    ∃ R : ℕ → ℕ, ∀ r : ℕ → ℕ, (∀ n, R n ≤ r n) → Tendsto r atTop atTop →
      let A := ofGrid M F P hM h2 (fun n => regularGrid 1 (r n))
        (fun n => regularGrid_mono 1 (r n)) r
      ∀ t ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure P
        (fun n ω => ∑ j ∈ Finset.range ⌊(r n : ℝ) * t⌋₊, A.condVar n j ω)
        atTop (fun _ => v * t) := by
  have hi (n) := integrable_compensator (h2 n) (hB n)
  obtain ⟨R, hR⟩ := exists_grid_sum_integral_min hi hc hm (fun _ => regularGrid 1)
    (fun _ => regularGrid_mono 1) (fun _ => regularGrid_end_le 1) (fun _ => regularGrid_mesh 1)
  refine ⟨R, fun r hr hlim t ht => ?_⟩
  let k (n : ℕ) := ⌊(r n : ℝ) * t⌋₊
  have hk (n) : k n ≤ r n := Nat.floor_le_of_le <|
    (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg (r n))).trans_eq (mul_one _)
  refine tendstoInMeasure_predVar_ofGrid M F P hM h2 (fun n => regularGrid 1 (r n))
    (fun n => regularGrid_mono 1 (r n)) k hB hm (hR r hr k hk) ?_
  refine TendstoInMeasure.congr ?_ EventuallyEq.rfl (tendstoInMeasure_regularGrid_floor hm hv hV hlim ht)
  intro n
  filter_upwards [h0 n] with ω hω
  rw [Pi.sub_apply, regularGrid_zero, hω, Pi.zero_apply, sub_zero]

/-- Unit limiting variance per unit of time. -/
theorem exists_regularGrid_condVar (M : ℕ → ℝ≥0 → Ω → ℝ) (F : ℕ → Filtration ℝ≥0 mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hM : ∀ n, Martingale (M n) (F n) P) (h2 : ∀ n s, MemLp (M n s) 2 P)
    {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : ∀ n, Martingale (fun s ω => M n s ω ^ 2 - B n s ω) (F n) P)
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun u => B n u ω))
    (hm : ∀ n, ∀ᵐ ω ∂P, Monotone (fun u => B n u ω))
    (h0 : ∀ n, B n 0 =ᵐ[P] 0)
    (hV : ∀ t : ℝ≥0, t ≤ 1 → TendstoInMeasure P (fun n => B n t) atTop (fun _ => (t : ℝ))) :
    ∃ R : ℕ → ℕ, ∀ r : ℕ → ℕ, (∀ n, R n ≤ r n) → Tendsto r atTop atTop →
      let A := ofGrid M F P hM h2 (fun n => regularGrid 1 (r n))
        (fun n => regularGrid_mono 1 (r n)) r
      ∀ t ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure P
        (fun n ω => ∑ j ∈ Finset.range ⌊(r n : ℝ) * t⌋₊, A.condVar n j ω)
        atTop (fun _ => t) := by
  simpa only [one_mul] using exists_regularGrid_condVar_linear M F P hM h2 hB hc hm h0
    zero_lt_one (by simpa only [one_mul] using hV)

end OrientedLines.Whitt
