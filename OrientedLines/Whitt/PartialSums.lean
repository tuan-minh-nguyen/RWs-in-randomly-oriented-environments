-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/PartialSums.lean.
module

public import OrientedLines.Whitt.Joint
public import OrientedLines.Whitt.Scalar.MartingaleCLT

/-!
# Joint convergence of partial sums of martingale differences

For a finite family of times we write each linear combination of the partial
sums as one martingale sum with deterministic coefficients. In its predictable
variance, each pair of times contributes the predictable variance up to the
earlier time. We then apply the scalar martingale central limit theorem and
the Cramér–Wold criterion.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace OrientedLines.Whitt

open Scalar

variable {Ω Ω' I : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω']
  {μ : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure μ] [Fintype I]

lemma tendstoInMeasure_scale {f : ℕ → Ω → ℝ} {x : ℝ}
    (h : TendstoInMeasure μ f atTop (fun _ ↦ x)) (c : ℝ) :
    TendstoInMeasure μ (fun n ω ↦ c * f n ω) atTop (fun _ ↦ c * x) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at h ⊢
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
    (h (ε / (|c| + 1)) (by positivity))
  intro ω hω
  rw [Set.mem_ofPred_eq, Real.dist_eq, ← mul_sub, abs_mul] at hω
  rw [Set.mem_ofPred_eq, Real.dist_eq, div_le_iff₀' hc]
  exact hω.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

lemma tendstoInMeasure_add_const {f g : ℕ → Ω → ℝ} {x y : ℝ}
    (hf : TendstoInMeasure μ f atTop (fun _ ↦ x)) (hg : TendstoInMeasure μ g atTop (fun _ ↦ y)) :
    TendstoInMeasure μ (fun n ω ↦ f n ω + g n ω) atTop (fun _ ↦ x + y) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hf hg ⊢
  intro ε hε
  have h' := (hf (ε / 2) (by positivity)).add (hg (ε / 2) (by positivity))
  rw [zero_add] at h'
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦
    le_trans (measureReal_mono ?_) (measureReal_union_le _ _)) h'
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra! hbad
  exact hω.not_gt ((dist_add_add_le _ _ _ _).trans_lt (by linarith [hbad.1, hbad.2]))

lemma tendstoInMeasure_finiteSum {f : I → ℕ → Ω → ℝ} {x : I → ℝ}
    (h : ∀ i, TendstoInMeasure μ (f i) atTop (fun _ ↦ x i)) :
    TendstoInMeasure μ (fun n ω ↦ ∑ i, f i n ω) atTop (fun _ ↦ ∑ i, x i) := by
  classical
  suffices ∀ s : Finset I, TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ s, f i n ω)
      atTop (fun _ ↦ ∑ i ∈ s, x i) from this .univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε hε
    simp [hε.not_ge]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact tendstoInMeasure_add_const (h i) ih

/-- The coefficient of the increment at index `j` in a linear combination of partial sums. -/
noncomputable def weight (t : I → Set.Icc (0 : ℝ) 1) (c : I → ℝ) (k j : ℕ) : ℝ :=
  ∑ i, if j < ⌊(k : ℝ) * (t i).1⌋₊ then c i else 0

private lemma sum_weight (t : I → Set.Icc (0 : ℝ) 1) (c : I → ℝ) (k m : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range m, weight t c k j * f j =
      ∑ i, c i * ∑ j ∈ Finset.range (min m ⌊(k : ℝ) * (t i).1⌋₊), f j := by
  simp only [weight, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hh : (Finset.range m).filter (fun j ↦ j < ⌊(k : ℝ) * (t i).1⌋₊) =
      Finset.range (min m ⌊(k : ℝ) * (t i).1⌋₊) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
  simp only [ite_mul, zero_mul, ← Finset.sum_filter, hh, Finset.mul_sum]

lemma sum_weight_full (t : I → Set.Icc (0 : ℝ) 1) (c : I → ℝ) (k : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range k, weight t c k j * f j =
      ∑ i, c i * ∑ j ∈ Finset.range ⌊(k : ℝ) * (t i).1⌋₊, f j := by
  rw [sum_weight]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hk : ⌊(k : ℝ) * (t i).1⌋₊ ≤ k := by
    calc ⌊(k : ℝ) * (t i).1⌋₊ ≤ ⌊(k : ℝ) * 1⌋₊ :=
            Nat.floor_mono (mul_le_mul_of_nonneg_left (t i).2.2 (by positivity))
      _ = k := by simp
  rw [min_eq_right hk]

lemma sum_weight_mul (t : I → Set.Icc (0 : ℝ) 1) (c d : I → ℝ) (k : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range k, weight t c k j * weight t d k j * f j =
      ∑ i, ∑ l, c i * d l *
        ∑ j ∈ Finset.range ⌊(k : ℝ) * min (t i).1 (t l).1⌋₊, f j := by
  simp only [mul_assoc]
  rw [sum_weight_full t c k (fun j ↦ weight t d k j * f j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_weight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_min_of_nonneg _ _ (by positivity), Nat.floor_mono.map_min]

/-- Predictable scaling by deterministic coefficients. -/
noncomputable def scaleArray (A : MartDiffArray μ) (a : ℕ → ℕ → ℝ) :
    MartDiffArray μ where
  𝓕 := A.𝓕
  k := A.k
  d n j ω := a n j * A.d n j ω
  memLp n j := (A.memLp n j).const_mul _
  adapted n j := (A.adapted n j).const_mul _
  mgdiff n j := by
    refine (condExp_const_mul (a n j) (A.d n j)).trans ?_
    filter_upwards [A.mgdiff n j] with ω hω
    rw [hω, Pi.zero_apply, mul_zero]

lemma scaleArray_lindeberg (A : MartDiffArray μ) (a : ℕ → ℕ → ℝ)
    {K : ℝ} (hK : 0 < K) (ha : ∀ n j, |a n j| ≤ K)
    (hL : ∀ ε, 0 < ε → TendstoInMeasure μ (fun n ↦ A.lindeberg n ε) atTop 0) :
    ∀ ε, 0 < ε → TendstoInMeasure μ (fun n ↦ (scaleArray A a).lindeberg n ε) atTop 0 := by
  intro ε hε
  have hT := tendstoInMeasure_scale (x := 0) (hL (ε / K) (by positivity)) (K ^ 2)
  rw [mul_zero] at hT
  refine tendstoInMeasure_zero_of_le (fun n ↦ (scaleArray A a).lindeberg_nonneg n ε)
    (fun n ↦ ?_) hT
  let B := scaleArray A a
  let D (j : ℕ) := {ω | ε / K < |A.d n j ω|}.indicator (fun ω ↦ A.d n j ω ^ 2)
  let E (j : ℕ) := {ω | ε < |B.d n j ω|}.indicator (fun ω ↦ B.d n j ω ^ 2)
  have hcomp (j) : μ[E j | A.𝓕 n j] ≤ᵐ[μ] fun ω ↦ K ^ 2 * (μ[D j | A.𝓕 n j]) ω := by
    have hd : Integrable (D j) μ := (A.integrable_sq n j).indicator
      (measurableSet_lt measurable_const (A.measurable_d n j).abs)
    have he : Integrable (E j) μ := (B.integrable_sq n j).indicator
      (measurableSet_lt measurable_const (B.measurable_d n j).abs)
    refine EventuallyLE.trans (condExp_mono he (hd.const_mul (K ^ 2)) ?_)
      (condExp_const_mul _ _).le
    refine ae_of_all _ fun ω ↦ ?_
    change E j ω ≤ K ^ 2 * D j ω
    by_cases hb : ω ∈ {x | ε < |B.d n j x|}
    · have hb' : ε < |a n j * A.d n j ω| := hb
      have hh : ω ∈ {x | ε / K < |A.d n j x|} := by
        change ε / K < |A.d n j ω|
        rw [div_lt_iff₀' hK]
        rw [abs_mul] at hb'
        exact hb'.trans_le (mul_le_mul_of_nonneg_right (ha n j) (abs_nonneg _))
      rw [show E j ω = B.d n j ω ^ 2 from Set.indicator_of_mem hb _,
        show D j ω = A.d n j ω ^ 2 from Set.indicator_of_mem hh _]
      change (a n j * A.d n j ω) ^ 2 ≤ _
      rw [mul_pow, ← sq_abs (a n j)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha n j) _)
        (sq_nonneg _)
    · rw [show E j ω = 0 from Set.indicator_of_notMem hb _]
      exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω)
  filter_upwards [ae_all_iff.mpr hcomp] with ω hω
  rw [MartDiffArray.lindeberg, MartDiffArray.lindeberg, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ hω j

lemma tendstoInMeasure_weighted_variance (A : MartDiffArray μ)
    (t : I → Set.Icc (0 : ℝ) 1) (c : I → ℝ)
    (hQV : ∀ x ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure μ
      (fun n ↦ A.partialVar n ⌊(A.k n : ℝ) * x⌋₊) atTop (fun _ ↦ x)) :
    TendstoInMeasure μ (scaleArray A (fun n ↦ weight t c (A.k n))).predVar
      atTop (fun _ ↦ ∑ i, ∑ l, c i * c l * min (t i).1 (t l).1) := by
  have hpair (i l : I) := tendstoInMeasure_scale (hQV (min (t i).1 (t l).1)
    ⟨le_min (t i).2.1 (t l).2.1, (min_le_left _ _).trans (t i).2.2⟩) (c i * c l)
  have h := tendstoInMeasure_finiteSum fun i ↦ tendstoInMeasure_finiteSum (hpair i)
  refine h.congr_left fun n ↦ ?_
  let B := scaleArray A (fun n ↦ weight t c (A.k n))
  have he (j : ℕ) : B.condVar n j =ᵐ[μ] fun ω ↦
      weight t c (A.k n) j ^ 2 * A.condVar n j ω := by
    simp only [B, MartDiffArray.condVar, scaleArray, mul_pow]
    exact condExp_const_mul _ _
  filter_upwards [ae_all_iff.mpr he] with ω hω
  change (∑ i, ∑ l, c i * c l *
    A.partialVar n ⌊(A.k n : ℝ) * min (t i).1 (t l).1⌋₊ ω) = B.predVar n ω
  simp only [sq] at hω
  exact (sum_weight_mul t c c (A.k n) (fun j ↦ A.condVar n j ω)).symm.trans
    (Finset.sum_congr rfl fun j _ ↦ (hω j).symm)

lemma scaleArray_weight_lindeberg (A : MartDiffArray μ)
    (t : I → Set.Icc (0 : ℝ) 1) (c : I → ℝ)
    (hL : ∀ ε, 0 < ε → TendstoInMeasure μ (fun n ↦ A.lindeberg n ε) atTop 0) :
    ∀ ε, 0 < ε → TendstoInMeasure μ
      (fun n ↦ (scaleArray A (fun m ↦ weight t c (A.k m))).lindeberg n ε) atTop 0 := by
  let a (n : ℕ) := weight t c (A.k n)
  let K := (∑ i, |c i|) + 1
  have hK : 0 < K := by unfold K; positivity
  refine scaleArray_lindeberg A a hK (fun n j ↦ ?_) hL
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (le_add_of_nonneg_right zero_le_one))
  split_ifs <;> simp

/-- We prove joint convergence of the partial sums at finitely many times in the
unit interval. We assume convergence in probability of the predictable quadratic
variation at each time and the conditional Lindeberg condition on each row. -/
theorem tendstoInDistribution_partialSums [IsProbabilityMeasure Q]
    (A : MartDiffArray μ) (t : I → Set.Icc (0 : ℝ) 1)
    (hQV : ∀ x ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure μ
      (fun n ω ↦ ∑ j ∈ Finset.range ⌊(A.k n : ℝ) * x⌋₊,
        (μ[fun ω ↦ A.d n j ω ^ 2 | A.𝓕 n j]) ω) atTop (fun _ ↦ x))
    (hL : ∀ ε, 0 < ε → TendstoInMeasure μ (fun n ↦ A.lindeberg n ε) atTop 0)
    {Y : I → Ω' → ℝ} (hG : IsGaussianProcess Y Q) (h0 : ∀ i, Q[Y i] = 0)
    (hcov : ∀ i j, cov[Y i, Y j; Q] = min (t i).1 (t j).1) :
    TendstoInDistribution
      (fun n ω i ↦ ∑ j ∈ Finset.range ⌊(A.k n : ℝ) * (t i).1⌋₊, A.d n j ω)
      atTop (fun ω i ↦ Y i ω) (fun _ ↦ μ) Q := by
  refine tendstoInDistribution_of_gaussian_linear_combinations hG h0 fun c ↦ ?_
  let a (n : ℕ) := weight t c (A.k n)
  let B := scaleArray A a
  have hB : (fun n ω ↦ ∑ i, c i *
      ∑ j ∈ Finset.range ⌊(A.k n : ℝ) * (t i).1⌋₊, A.d n j ω) = B.rowSum := by
    funext n ω
    exact (sum_weight_full t c (A.k n) (fun j ↦ A.d n j ω)).symm
  rw [hB]
  have hv := (gaussian_linear_combination hG h0 c).1
  simp_rw [hcov] at hv ⊢
  refine B.mart_clt hv ⟨measurable_id.aemeasurable, Measure.map_id⟩
    (tendstoInMeasure_weighted_variance A t c hQV) ?_
  exact scaleArray_weight_lindeberg A t c hL

end OrientedLines.Whitt
