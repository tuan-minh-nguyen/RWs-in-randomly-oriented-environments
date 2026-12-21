module

public import OrientedLines.Model.TrialOscillationMoments
public import OrientedLines.Model.RectangleReplacement

/-! # Moment estimates for the weights in the projection term of Lemma 4.5 -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Analysis Discrete

/-- Restoring the mean in the rectangle concentration estimate. The weights
may depend on the responses. -/
theorem lpNorm_average_mul_le {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) (X W : J → Ω → ℝ)
    (hw : ∀ j, MemLp (W j) p μ) (hc : MemLp (dependentCenteredAverage X W μ) p μ) :
    let F := fun ω => (Fintype.card J : ℝ)⁻¹ * ∑ j, X j ω * W j ω
    MemLp F p μ ∧ lpNorm F p μ ≤ lpNorm (dependentCenteredAverage X W μ) p μ +
      (Fintype.card J : ℝ)⁻¹ * ∑ j, |∫ ω, X j ω ∂μ| * lpNorm (W j) p μ := by
  let A := fun j => (∫ ω, X j ω ∂μ) • W j
  let c := (Fintype.card J : ℝ)⁻¹
  have ha (j : J) : MemLp (A j) p μ := (hw j).const_smul _
  have hsum : MemLp (∑ j, A j) p μ := memLp_finsetSum' _ fun j _ => ha j
  have he : (fun ω => c * ∑ j, X j ω * W j ω) =
      dependentCenteredAverage X W μ + c • (∑ j, A j) := by
    funext ω
    simp only [A, dependentCenteredAverage, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, sub_mul, sum_sub_distrib, c]
    ring
  dsimp only
  rw [he]
  refine ⟨hc.add (hsum.const_smul _), (lpNorm_add_le hc hp).trans ?_⟩
  apply add_le_add_right
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (by unfold c; positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [A, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs] using
    (lpNorm_sum_le (s:=univ) (f:=A) (fun j _ => ha j) hp)

variable {dfix : ℕ}

/-- The weight for a single Fourier term after Cauchy–Schwarz in the six
basis potentials. No independence between the added bands is required. -/
theorem lpNorm_projection_weight_le (a : lp (fun _ : LineIndex dfix => ℝ) 2)
    (ha : ‖a‖^2 ≤ 1) (H : Environment dfix → Axis → ℝ)
    (hH : ∀ j, IsLineForm (fun ω => H ω j)) {k : ℕ} (hk : 1 ≤ k) :
    let μ := environmentLaw dfix
    let W := fun ω => (lineField dfix a ω)^2 * (1 + ∑ i, (H ω i)^2)
    let V := ∫ ω, ∑ i, (H ω i)^2 ∂μ
    let D := 4 * (Real.exp 2)^2 * k
    MemLp W k μ ∧ lpNorm W k μ ≤ D * (1 + D * V) := by
  let μ := environmentLaw dfix
  let Z := fun ω => (lineField dfix a ω)^2
  let Y := fun ω => ∑ i, (H ω i)^2
  let r : ℝ≥0∞ := ↑(2*k : ℕ)
  let D := 4 * (Real.exp 2)^2 * k
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (show 1 ≤ 2*k by omega)
  have hz : IsLineForm (lineField dfix a) := ⟨a, EventuallyEq.rfl⟩
  have hz' := hz.lpNorm_sq_le (k:=2*k) (by omega)
  have hy := IsLineForm.lpNorm_weighted_sq_sum_le univ (fun i ω => H ω i)
    (fun _ => 1) (fun _ _ => zero_le_one) (fun i _ => hH i) (k:=2*k) (by omega)
  simp only [one_mul] at hy
  have h₁ : MemLp (fun _ : Environment dfix => (1:ℝ)) r μ := memLp_const _
  have h := lpNorm_product_le_of_double (show 0 < k by omega) hz'.1 (h₁.add hy.1)
  have hZ : lpNorm Z r μ ≤ D := by
    refine hz'.2.trans ?_
    rw [integral_lineField_sq_eq]
    refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*(Real.exp 2)^2*((2*k:ℕ):ℝ))).trans_eq ?_
    dsimp [D]
    push_cast
    ring
  have hY : lpNorm (fun ω => 1 + Y ω) r μ ≤ 1 + D * (∫ ω, Y ω ∂μ) := by
    refine (lpNorm_add_le (g:=Y) h₁ hr).trans ?_
    rw [lpNorm_const (zero_lt_one.trans_le hr).ne' (IsProbabilityMeasure.ne_zero μ),
      norm_one, probReal_univ, Real.one_rpow, one_mul]
    refine add_le_add_right (hy.2.trans_eq ?_) _
    dsimp [Y, D, μ]
    push_cast
    ring
  exact ⟨h.1, h.2.trans (mul_le_mul hZ hY lpNorm_nonneg (by positivity))⟩

end OrientedLines
