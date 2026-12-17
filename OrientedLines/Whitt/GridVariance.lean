-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/GridVariance.lean.
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.Filtration

/-!
# Predictable quadratic variation on a deterministic partition

Let `ξ i` be a martingale increment and `Y i` the increment of its continuous
predictable quadratic variation over the same time interval. We compare
the sum of the conditional second moments of `ξ i` with the sum of `Y i`.
We assume equality of their conditional means after squaring `ξ i`.
We require only integrability and nonnegativity of the bracket increments.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace OrientedLines.Whitt

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

private lemma integral_step_sq_le {m' : MeasurableSpace Ω} (hm : m' ≤ m)
    {S P Y : Ω → ℝ} (hS : StronglyMeasurable[m'] S) (hP : StronglyMeasurable[m'] P)
    (hS2 : MemLp S 2 μ) (hP2 : MemLp P 2 μ) (hY2 : MemLp Y 2 μ)
    (hPY : P =ᵐ[μ] μ[Y | m']) :
    (∫ ω, (S ω + P ω - Y ω) ^ 2 ∂μ) ≤ (∫ ω, S ω ^ 2 ∂μ) + ∫ ω, Y ω ^ 2 ∂μ := by
  have hmul : Integrable ((S + P) * (P - Y)) μ :=
    (hS2.add hP2).integrable_mul (hP2.sub hY2)
  have hzero : μ[P - Y | m'] =ᵐ[μ] 0 := by
    refine (condExp_sub (hP2.integrable one_le_two) (hY2.integrable one_le_two) m').trans ?_
    rw [condExp_of_stronglyMeasurable hm hP (hP2.integrable one_le_two)]
    filter_upwards [hPY] with ω hω
    simp [hω]
  have horth : (∫ ω, ((S + P) * (P - Y)) ω ∂μ) = 0 := by
    rw [← integral_condExp hm]
    refine (integral_congr_ae ((condExp_mul_of_stronglyMeasurable_left (hS.add hP)
      hmul ((hP2.sub hY2).integrable one_le_two)).trans ?_)).trans (integral_zero _ _)
    filter_upwards [hzero] with ω hω
    simp [hω]
  calc
    _ ≤ ∫ ω, S ω ^ 2 + Y ω ^ 2 + 2 * ((S + P) * (P - Y)) ω ∂μ := by
      apply integral_mono ((hS2.add hP2).sub hY2).integrable_sq
        ((hS2.integrable_sq.add hY2.integrable_sq).add (hmul.const_mul 2))
      intro ω
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      nlinarith only [sq_nonneg (P ω)]
    _ = _ := by
      have hi : Integrable (fun ω => S ω ^ 2 + Y ω ^ 2) μ :=
        hS2.integrable_sq.add hY2.integrable_sq
      rw [integral_add hi (hmul.const_mul 2),
        integral_add hS2.integrable_sq hY2.integrable_sq, integral_const_mul, horth,
        mul_zero, add_zero]

/-- For each finite partition we bound the mean square of the difference
by the sum of the second moments of the increments of the bracket. -/
theorem integral_sq_gridVariance_sub_le (F : Filtration ℕ m) (Y : ℕ → Ω → ℝ)
    (hY : ∀ i, StronglyMeasurable[F (i + 1)] (Y i)) (hY2 : ∀ i, MemLp (Y i) 2 μ)
    (k : ℕ) :
    (∫ ω, ((∑ i ∈ Finset.range k, (μ[Y i | F i]) ω) -
      ∑ i ∈ Finset.range k, Y i ω) ^ 2 ∂μ) ≤
      ∑ i ∈ Finset.range k, ∫ ω, Y i ω ^ 2 ∂μ := by
  let P (i : ℕ) := μ[Y i | F i]
  have hP : ∀ i, StronglyMeasurable[F i] (P i) := fun _ => stronglyMeasurable_condExp
  have hP2 : ∀ i, MemLp (P i) 2 μ :=
    fun i => (hY2 i).condExp one_le_two
  induction k with
  | zero => simp
  | succ k ih =>
    let S (ω : Ω) := (∑ i ∈ Finset.range k, P i ω) - ∑ i ∈ Finset.range k, Y i ω
    have hS : StronglyMeasurable[F k] S := by
      apply StronglyMeasurable.sub
      · exact Finset.stronglyMeasurable_fun_sum _ fun i hi =>
          (hP i).mono (F.mono (Finset.mem_range.mp hi).le)
      · exact Finset.stronglyMeasurable_fun_sum _ fun i hi =>
          (hY i).mono (F.mono (Finset.mem_range.mp hi))
    have hS2 : MemLp S 2 μ :=
      (memLp_finsetSum _ fun i _ => hP2 i).sub (memLp_finsetSum _ fun i _ => hY2 i)
    have h := integral_step_sq_le (F.le k) hS (hP k) hS2 (hP2 k) (hY2 k) EventuallyEq.rfl
    simp only [Finset.sum_range_succ]
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_))) <|
      h.trans (add_le_add_left ih _)
    simp only [S, P]
    ring

/-- We transfer convergence in probability of the sum of bracket increments
to the predictable quadratic variation of the sampled martingale. -/
private lemma tendstoInMeasure_gridVariance_sq (𝓕 : ℕ → Filtration ℕ m) (Y : ℕ → ℕ → Ω → ℝ)
    (r : ℕ → ℕ) (hY : ∀ n i, StronglyMeasurable[𝓕 n (i + 1)] (Y n i))
    (hY2 : ∀ n i, MemLp (Y n i) 2 μ)
    (hsmall : Tendsto (fun n => ∑ i ∈ Finset.range (r n), ∫ ω, Y n i ω ^ 2 ∂μ) atTop (𝓝 0))
    {Z : Ω → ℝ} (hZ : TendstoInMeasure μ
      (fun n ω => ∑ i ∈ Finset.range (r n), Y n i ω) atTop Z) :
    TendstoInMeasure μ (fun n ω => ∑ i ∈ Finset.range (r n),
      (μ[Y n i | 𝓕 n i]) ω) atTop Z := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hZ ⊢
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hlim := (hsmall.div_const (δ ^ 2)).add (hZ δ hδ)
  rw [zero_div, zero_add] at hlim
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hlim
  let P (i : ℕ) := μ[Y n i | 𝓕 n i]
  let A (ω : Ω) := ∑ i ∈ Finset.range (r n), P i ω
  let B (ω : Ω) := ∑ i ∈ Finset.range (r n), Y n i ω
  have hA : MemLp A 2 μ := memLp_finsetSum _ fun i _ =>
    (hY2 n i).condExp one_le_two
  have hB : MemLp B 2 μ := memLp_finsetSum _ fun i _ => hY2 n i
  have hsub : {ω | ε ≤ dist (A ω) (Z ω)} ⊆
      {ω | δ ^ 2 ≤ (A ω - B ω) ^ 2} ∪ {ω | δ ≤ dist (B ω) (Z ω)} := by
    intro ω hω
    refine or_iff_not_imp_right.mpr fun h => ?_
    change ε ≤ dist (A ω) (Z ω) at hω
    change ¬ δ ≤ dist (B ω) (Z ω) at h
    have h' : δ ≤ dist (A ω) (B ω) := by
      unfold δ at *
      linarith [dist_triangle (A ω) (B ω) (Z ω)]
    rw [Real.dist_eq] at h'
    change δ ^ 2 ≤ (A ω - B ω) ^ 2
    rw [← sq_abs (A ω - B ω)]
    exact pow_le_pow_left₀ hδ.le h' 2
  refine (measureReal_mono hsub).trans <| (measureReal_union_le _ _).trans <|
    add_le_add ?_ le_rfl
  rw [le_div_iff₀ (sq_pos_of_pos hδ), mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg (A ω - B ω))
    (hA.sub hB).integrable_sq (δ ^ 2)).trans
      (integral_sq_gridVariance_sub_le (𝓕 n) (Y n) (hY n) (hY2 n) (r n))


private lemma tendstoInMeasure_sum_of_integral_norm_le
    {P Q : ℕ → ℕ → Ω → ℝ} {r : ℕ → ℕ} {Z : Ω → ℝ}
    (hPQ : ∀ n i, Integrable (P n i - Q n i) μ)
    {b : ℕ → ℕ → ℝ} (hbound : ∀ n i, (∫ ω, ‖P n i ω - Q n i ω‖ ∂μ) ≤ b n i)
    (hlim : Tendsto (fun n => ∑ i ∈ Finset.range (r n), b n i) atTop (𝓝 0))
    (hZ : TendstoInMeasure μ (fun n ω => ∑ i ∈ Finset.range (r n), Q n i ω) atTop Z) :
    TendstoInMeasure μ (fun n ω => ∑ i ∈ Finset.range (r n), P n i ω) atTop Z := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hZ ⊢
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have h := (hlim.div_const δ).add (hZ δ hδ)
  rw [zero_div, zero_add] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h
  let A (ω : Ω) := ∑ i ∈ Finset.range (r n), P n i ω
  let B (ω : Ω) := ∑ i ∈ Finset.range (r n), Q n i ω
  let D (ω : Ω) := ∑ i ∈ Finset.range (r n), ‖P n i ω - Q n i ω‖
  have hsub : {ω | ε ≤ dist (A ω) (Z ω)} ⊆ {ω | δ ≤ D ω} ∪ {ω | δ ≤ dist (B ω) (Z ω)} := by
    intro ω hω
    refine or_iff_not_imp_right.mpr fun h' => ?_
    change ε ≤ dist (A ω) (Z ω) at hω
    change ¬ δ ≤ dist (B ω) (Z ω) at h'
    have h'' : δ ≤ dist (A ω) (B ω) := by
      unfold δ at *
      linarith [dist_triangle (A ω) (B ω) (Z ω)]
    rw [dist_eq_norm, show A ω - B ω =
        ∑ i ∈ Finset.range (r n), (P n i ω - Q n i ω) from (Finset.sum_sub_distrib ..).symm] at h''
    exact h''.trans (norm_sum_le _ _)
  refine (measureReal_mono hsub).trans <| (measureReal_union_le _ _).trans <|
    add_le_add ?_ le_rfl
  rw [le_div_iff₀ hδ, mul_comm]
  have hD : Integrable D μ := integrable_finsetSum _ fun i _ => (hPQ n i).norm
  refine (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun ω => Finset.sum_nonneg fun _ _ => norm_nonneg _) hD δ).trans ?_
  have hint (i) : Integrable (fun ω => ‖P n i ω - Q n i ω‖) μ := (hPQ n i).norm
  rw [integral_finsetSum _ (fun i _ => hint i)]
  exact Finset.sum_le_sum fun i _ => hbound n i

/-- We truncate each nonnegative bracket increment at one. For an
increment `x`, the sum of the squared truncated increment and the
discarded part is `x * min x 1`. We control the truncated part in
mean square and the discarded part in mean. -/
theorem tendstoInMeasure_gridVariance (𝓕 : ℕ → Filtration ℕ m) (ξ Y : ℕ → ℕ → Ω → ℝ)
    (r : ℕ → ℕ) (hY : ∀ n i, StronglyMeasurable[𝓕 n (i + 1)] (Y n i))
    (hY1 : ∀ n i, Integrable (Y n i) μ) (hnonneg : ∀ n i, 0 ≤ᵐ[μ] Y n i)
    (hvar : ∀ n i, μ[fun ω => ξ n i ω ^ 2 | 𝓕 n i] =ᵐ[μ] μ[Y n i | 𝓕 n i])
    (hsmall : Tendsto (fun n => ∑ i ∈ Finset.range (r n),
      ∫ ω, Y n i ω * min (Y n i ω) 1 ∂μ) atTop (𝓝 0))
    {Z : Ω → ℝ} (hZ : TendstoInMeasure μ
      (fun n ω => ∑ i ∈ Finset.range (r n), Y n i ω) atTop Z) :
    TendstoInMeasure μ (fun n ω => ∑ i ∈ Finset.range (r n),
      (μ[fun z => ξ n i z ^ 2 | 𝓕 n i]) ω) atTop Z := by
  let C (n i : ℕ) (ω : Ω) := min (Y n i ω) 1
  let b (n i : ℕ) := ∫ ω, Y n i ω * min (Y n i ω) 1 ∂μ
  have hC (n i) : StronglyMeasurable[𝓕 n (i + 1)] (C n i) := by
    let : MeasurableSpace Ω := 𝓕 n (i+1)
    exact (hY n i).inf (g := fun _ => (1 : ℝ)) stronglyMeasurable_const
  have hC2 (n i) : MemLp (C n i) 2 μ := by
    refine (memLp_const (1 : ℝ)).mono'
      ((hC n i).mono ((𝓕 n).le _)).aestronglyMeasurable ?_
    filter_upwards [hnonneg n i] with ω hω
    have h0 : 0 ≤ C n i ω := le_min hω zero_le_one
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact min_le_right _ _
  have hC1 (n i) := (hC2 n i).integrable one_le_two
  have hb (n i) : b n i = (∫ ω, C n i ω ^ 2 ∂μ) + ∫ ω, ‖C n i ω - Y n i ω‖ ∂μ := by
    have hi : Integrable (fun ω => ‖C n i ω - Y n i ω‖) μ := ((hC1 n i).sub (hY1 n i)).norm
    rw [← integral_add (hC2 n i).integrable_sq hi]
    apply integral_congr_ae
    refine ae_of_all μ fun ω => ?_
    simp only [Real.norm_eq_abs, C]
    rw [abs_of_nonpos (sub_nonpos.mpr (min_le_left _ _))]
    rcases le_total (Y n i ω) 1 with h|h
    · rw [min_eq_left h]
      ring
    · rw [min_eq_right h]
      ring
  have hres (n i) : (∫ ω, ‖C n i ω - Y n i ω‖ ∂μ) ≤ b n i := by
    rw [hb]
    exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  have htr : TendstoInMeasure μ (fun n ω => ∑ i ∈ Finset.range (r n), C n i ω) atTop Z :=
    tendstoInMeasure_sum_of_integral_norm_le (P := C) (Q := Y) (b := b)
      (fun n i => (hC1 n i).sub (hY1 n i)) hres hsmall hZ
  have hsmall' : Tendsto (fun n => ∑ i ∈ Finset.range (r n), ∫ ω, C n i ω ^ 2 ∂μ)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => Finset.sum_nonneg fun i _ =>
      integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hsmall
    refine Finset.sum_le_sum fun i _ => ?_
    change (∫ ω, C n i ω ^ 2 ∂μ) ≤ b n i
    rw [hb]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _)
  let P (n i : ℕ) := μ[fun z => ξ n i z ^ 2 | 𝓕 n i]
  let Q (n i : ℕ) := μ[C n i | 𝓕 n i]
  refine tendstoInMeasure_sum_of_integral_norm_le (P := P) (Q := Q) (b := b)
    (fun _ _ => integrable_condExp.sub integrable_condExp) ?_ hsmall
    (tendstoInMeasure_gridVariance_sq 𝓕 C r hC hC2 hsmall' htr)
  intro n i
  refine le_trans (le_of_eq (integral_congr_ae ?_)) <|
    (integral_norm_condExp_le (μ := μ) (m := 𝓕 n i) (C n i - Y n i)).trans (hres n i)
  filter_upwards [hvar n i, condExp_sub (hC1 n i) (hY1 n i) (𝓕 n i)] with ω hp hq
  rw [hq, Pi.sub_apply]
  unfold P Q
  rw [hp, norm_sub_rev]

end OrientedLines.Whitt
