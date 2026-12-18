module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Probability.Moments.SubGaussian
public import OrientedLines.Analysis.ReplacementStep
public import OrientedLines.Analysis.SubgaussianMoments
public import OrientedLines.Model.LineVariables

/-!
# Sub-Gaussian bounds for the line sums

The moment estimates `(signmom)` of Section 3 rest on the exponential bound

`𝐄 e^{t ∑_b a_b ξ_b} ≤ e^{t² ∑_b a_b² / 2}`

for the line variables `ξ_b`, which are independent and take the values `±1` with equal
probability. This module proves it for a finite array, from Hoeffding's lemma and the
independence of the line variables, extends it by Fatou's lemma to an almost sure limit of
finite line sums, and identifies the fields of §2.4 as such limits, so that the bound and the
moments it gives hold for them.

## Main results

* `OrientedLines.hasSubgaussianMGF_lineSum`: the exponential bound.
* `OrientedLines.measureReal_lineSum_ge_le`: the Gaussian tail bound it gives.
* `OrientedLines.hasSubgaussianMGF_of_ae_tendsto`: the bound passes to an almost sure limit
  of finite line sums, by Fatou's lemma, which is how the manuscript reaches the
  square-summable arrays.
* `OrientedLines.hasSubgaussianMGF_of_ae_tendsto_lp`: the same for a square-summable array,
  with the constant its squared `ℓ²` norm.
* `OrientedLines.hasSubgaussianMGF_lineField`: hence the random field of a square-summable
  array is sub-Gaussian, which is the exponential bound of `(signmom)` as the manuscript
  uses it.
* `OrientedLines.integral_abs_lineField_pow_le`: hence the moment bounds of `(signmom)`.
* `OrientedLines.abs_integral_lineVar_mul_sub_le`: the estimate `(ibp)` of Proposition 3.1
  for a line variable, whose second and fourth moments are one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace OrientedLines

variable {dfix : ℕ}

/-- a multiple of one line variable is sub-Gaussian with the square of the coefficient -/
theorem hasSubgaussianMGF_smul_lineVar (a : ℝ) (k : LineIndex dfix) :
    HasSubgaussianMGF (fun ω => a * lineVar k ω) (‖a‖₊ ^ 2) (environmentLaw dfix) := by
  have hmem : ∀ᵐ ω ∂(environmentLaw dfix),
      a * lineVar k ω ∈ Set.Icc (-|a|) |a| := by
    refine Filter.Eventually.of_forall fun ω => ?_
    have habs : |a * lineVar k ω| ≤ |a| := by
      rw [abs_mul]
      calc |a| * |lineVar k ω| ≤ |a| * 1 :=
            mul_le_mul_of_nonneg_left (abs_lineVar_le k ω) (abs_nonneg a)
        _ = |a| := mul_one _
    exact abs_le.1 habs
  have hint : (environmentLaw dfix)[fun ω => a * lineVar k ω] = 0 := by
    rw [integral_const_mul, integral_lineVar, mul_zero]
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    ((measurable_const.mul (measurable_lineVar k)).aemeasurable) hmem hint
  have hconst : (‖|a| - -|a|‖₊ / 2) ^ 2 = ‖a‖₊ ^ 2 := by
    have : |a| - -|a| = 2 * |a| := by ring
    rw [this]
    have h2 : ‖(2 : ℝ) * |a|‖₊ = 2 * ‖a‖₊ := by
      rw [nnnorm_mul]
      congr 1
      · simp
      · simp [nnnorm]
    rw [h2]
    congr 1
    field_simp
  rwa [hconst] at h

/-- **the exponential bound of `(signmom)`** for a finite array of coefficients. -/
theorem hasSubgaussianMGF_lineSum (a : LineIndex dfix → ℝ) (s : Finset (LineIndex dfix)) :
    HasSubgaussianMGF (fun ω => ∑ k ∈ s, a k * lineVar k ω)
      (∑ k ∈ s, ‖a k‖₊ ^ 2) (environmentLaw dfix) := by
  refine HasSubgaussianMGF.sum_of_iIndepFun ?_ fun k _ => hasSubgaussianMGF_smul_lineVar (a k) k
  exact (iIndepFun_lineVar dfix).comp (fun k => fun x => a k * x)
    fun k => measurable_const.mul measurable_id

/-- **the Gaussian tail bound** for a finite line sum, by Chernoff's inequality. -/
theorem measureReal_lineSum_ge_le (a : LineIndex dfix → ℝ) (s : Finset (LineIndex dfix))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (environmentLaw dfix).real {ω | ε ≤ ∑ k ∈ s, a k * lineVar k ω}
      ≤ Real.exp (-ε ^ 2 / (2 * ∑ k ∈ s, ‖a k‖₊ ^ 2)) :=
  (hasSubgaussianMGF_lineSum a s).measure_ge_le hε

/-! ### Passage to a limit of finite sums -/

/-- **the exponential bound passes to an almost sure limit of finite line sums**, by Fatou's
lemma: this is the step by which the manuscript reaches square-summable arrays. -/
theorem hasSubgaussianMGF_of_ae_tendsto {X : Environment dfix → ℝ} {c : ℝ≥0}
    {s : ℕ → Finset (LineIndex dfix)} {a : LineIndex dfix → ℝ}
    (hX : AEStronglyMeasurable X (environmentLaw dfix))
    (hbd : ∀ n, ∑ k ∈ s n, ‖a k‖₊ ^ 2 ≤ c)
    (hae : ∀ᵐ ω ∂(environmentLaw dfix),
      Filter.Tendsto (fun n => ∑ k ∈ s n, a k * lineVar k ω) Filter.atTop (nhds (X ω))) :
    HasSubgaussianMGF X c (environmentLaw dfix) := by
  set μ := environmentLaw dfix with hμ
  set Xn : ℕ → Environment dfix → ℝ := fun n ω => ∑ k ∈ s n, a k * lineVar k ω with hXn
  have hmeasn : ∀ (t : ℝ) (n : ℕ),
      Measurable fun ω => ENNReal.ofReal (Real.exp (t * Xn n ω)) := by
    intro t n
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    exact measurable_const.mul
      (Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_lineVar k))
  have hfin : ∀ (t : ℝ) (n : ℕ), ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Xn n ω)) ∂μ
      ≤ ENNReal.ofReal (Real.exp (c * t ^ 2 / 2)) := by
    intro t n
    have hsub := hasSubgaussianMGF_lineSum a (s n)
    have hint := hsub.integrable_exp_mul t
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal (le_trans (hsub.mgf_le t) (Real.exp_le_exp.2 ?_))
    have hle : ((∑ k ∈ s n, ‖a k‖₊ ^ 2 : ℝ≥0) : ℝ) ≤ (c : ℝ) := by
      exact_mod_cast hbd n
    nlinarith [sq_nonneg t, hle]
  have hkey : ∀ t : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ
      ≤ ENNReal.ofReal (Real.exp (c * t ^ 2 / 2)) := by
    intro t
    have hcongr : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ
        = ∫⁻ ω, Filter.liminf
            (fun n => ENNReal.ofReal (Real.exp (t * Xn n ω))) Filter.atTop ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with ω hω
      have hcont : Filter.Tendsto
          (fun n => ENNReal.ofReal (Real.exp (t * Xn n ω))) Filter.atTop
          (nhds (ENNReal.ofReal (Real.exp (t * X ω)))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        exact (Real.continuous_exp.continuousAt.tendsto).comp
          (hω.const_mul t)
      exact hcont.liminf_eq.symm
    rw [hcongr]
    refine le_trans (lintegral_liminf_le fun n => hmeasn t n) ?_
    exact Filter.liminf_le_of_frequently_le'
      (Filter.Frequently.of_forall fun n => hfin t n)
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
      hX, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt (hkey t) ENNReal.ofReal_lt_top)
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    show ‖Real.exp (t * X ω)‖ₑ = ENNReal.ofReal (Real.exp (t * X ω))
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · have hint : Integrable (fun ω => Real.exp (t * X ω)) μ := by
      refine ⟨(Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hX, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt (hkey t) ENNReal.ofReal_lt_top)
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      show ‖Real.exp (t * X ω)‖ₑ = ENNReal.ofReal (Real.exp (t * X ω))
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hmgf : ENNReal.ofReal (mgf X μ t)
        = ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)
    have hle : ENNReal.ofReal (mgf X μ t) ≤ ENNReal.ofReal (Real.exp (c * t ^ 2 / 2)) := by
      rw [hmgf]
      exact hkey t
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 hle

theorem sum_nnnorm_sq_le (c : lp (fun _ : LineIndex dfix => ℝ) 2)
    (s : Finset (LineIndex dfix)) : ∑ k ∈ s, ‖c k‖₊ ^ 2 ≤ ‖c‖₊ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) c s
  have htwo : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
  rw [htwo] at h
  have hcast : ((∑ k ∈ s, ‖c k‖₊ ^ 2 : ℝ≥0) : ℝ) ≤ ((‖c‖₊ ^ 2 : ℝ≥0) : ℝ) := by
    push_cast
    refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
    · exact Finset.sum_congr rfl fun k _ => by
        rw [← Real.rpow_natCast ‖c k‖ 2]
        norm_num
    · rw [← Real.rpow_natCast ‖c‖ 2]
      norm_num
  exact_mod_cast hcast

/-- **the exponential bound for a square-summable array**, at an almost sure limit of its
partial sums: the form `(signmom)` takes in the manuscript. -/
theorem hasSubgaussianMGF_of_ae_tendsto_lp {X : Environment dfix → ℝ}
    {s : ℕ → Finset (LineIndex dfix)} (c : lp (fun _ : LineIndex dfix => ℝ) 2)
    (hX : AEStronglyMeasurable X (environmentLaw dfix))
    (hae : ∀ᵐ ω ∂(environmentLaw dfix),
      Filter.Tendsto (fun n => ∑ k ∈ s n, c k * lineVar k ω) Filter.atTop (nhds (X ω))) :
    HasSubgaussianMGF X (‖c‖₊ ^ 2) (environmentLaw dfix) :=
  hasSubgaussianMGF_of_ae_tendsto hX (fun n => sum_nnnorm_sq_le c (s n)) hae

/-! ### The field of a square-summable array -/

theorem coeFn_sum_smul_lineLp (c : LineIndex dfix → ℝ) (s : Finset (LineIndex dfix)) :
    ↑(∑ k ∈ s, c k • lineLp k)
      =ᵐ[environmentLaw dfix] fun ω => ∑ k ∈ s, c k * lineVar k ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 (environmentLaw dfix)
  | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      filter_upwards [Lp.coeFn_add (c k • lineLp k) (∑ l ∈ s, c l • lineLp l),
        Lp.coeFn_smul (c k) (lineLp (dfix := dfix) k),
        (memLp_lineVar k 2).coeFn_toLp, ih] with ω h1 h2 h3 h4
      have h3' : (⇑(lineLp (dfix := dfix) k)) ω = lineVar k ω := h3
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3', h4, Finset.sum_insert hk, smul_eq_mul]

/-- **the field of a square-summable array is an almost sure limit of its partial sums**,
along a sequence of finite sets. -/
theorem exists_seq_ae_tendsto_lineField (c : lp (fun _ : LineIndex dfix => ℝ) 2) :
    ∃ s : ℕ → Finset (LineIndex dfix),
      ∀ᵐ ω ∂(environmentLaw dfix),
        Filter.Tendsto (fun n => ∑ k ∈ s n, c k * lineVar k ω) Filter.atTop
          (nhds ((lineField dfix c : Environment dfix → ℝ) ω)) := by
  classical
  have hsum : HasSum (fun k : LineIndex dfix => c k • lineLp k) (lineField dfix c) := by
    have h := (orthonormal_lineLp (dfix := dfix)).orthogonalFamily.hasSum_linearIsometry c
    simpa only [lineField, LinearIsometry.toSpanSingleton_apply] using h
  have htend : Filter.Tendsto
      (fun s : Finset (LineIndex dfix) => ∑ k ∈ s, c k • lineLp k) Filter.atTop
      (nhds (lineField dfix c)) := hsum
  have heL : Filter.Tendsto
      (fun s : Finset (LineIndex dfix) =>
        eLpNorm (⇑(∑ k ∈ s, c k • lineLp k) - ⇑(lineField dfix c)) 2 (environmentLaw dfix))
      Filter.atTop (nhds 0) :=
    (MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 htend
  have hmeas : TendstoInMeasure (environmentLaw dfix)
      (fun s : Finset (LineIndex dfix) => ⇑(∑ k ∈ s, c k • lineLp k)) Filter.atTop
      (⇑(lineField dfix c)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (fun _ => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) heL
  obtain ⟨ns, _, hns⟩ := hmeas.exists_seq_tendsto_ae'
  refine ⟨ns, ?_⟩
  have hall : ∀ᵐ ω ∂(environmentLaw dfix), ∀ n : ℕ,
      (⇑(∑ k ∈ ns n, c k • lineLp k)) ω = ∑ k ∈ ns n, c k * lineVar k ω :=
    MeasureTheory.ae_all_iff.2 fun n => coeFn_sum_smul_lineLp c (ns n)
  filter_upwards [hns, hall] with ω hω hωall
  simpa only [hωall] using hω

/-- **the field of a square-summable array is sub-Gaussian** with its squared `ℓ²` norm: the
exponential bound of `(signmom)` for the fields of §2.4. -/
theorem hasSubgaussianMGF_lineField (c : lp (fun _ : LineIndex dfix => ℝ) 2) :
    HasSubgaussianMGF ((lineField dfix c : Environment dfix → ℝ)) (‖c‖₊ ^ 2)
      (environmentLaw dfix) := by
  obtain ⟨s, hs⟩ := exists_seq_ae_tendsto_lineField c
  exact hasSubgaussianMGF_of_ae_tendsto_lp c (Lp.aestronglyMeasurable _) hs

/-- **the moment bounds of `(signmom)`** for the fields of §2.4: the `k`-th absolute moment
of the field of a square-summable array is at most a constant depending on `k` alone times
the `k`-th power of the array's `ℓ²` norm. -/
theorem integral_abs_lineField_pow_le {c : lp (fun _ : LineIndex dfix => ℝ) 2} (hc : c ≠ 0)
    (k : ℕ) :
    ∫ ω, |(lineField dfix c : Environment dfix → ℝ) ω| ^ k ∂(environmentLaw dfix)
      ≤ 2 * Real.exp (1 / 2) * (k ! : ℝ) * ‖c‖ ^ k := by
  have hpos : (0 : NNReal) < ‖c‖₊ ^ 2 := by
    have : ‖c‖₊ ≠ 0 := by simpa [nnnorm_eq_zero] using hc
    positivity
  have h := integral_abs_pow_le_sqrt (hasSubgaussianMGF_lineField c) hpos k
  have hsq : Real.sqrt ((‖c‖₊ ^ 2 : NNReal) : ℝ) = ‖c‖ := by
    rw [show ((‖c‖₊ ^ 2 : NNReal) : ℝ) = ‖c‖ ^ 2 by push_cast; ring]
    exact Real.sqrt_sq (norm_nonneg _)
  rwa [hsq] at h

/-! ### The replacement estimate for a line variable -/

/-- the third moment of a line variable vanishes, its square being one. -/
theorem integral_lineVar_pow_three (k : LineIndex dfix) :
    ∫ ω, lineVar k ω ^ 3 ∂(environmentLaw dfix) = 0 := by
  have hpt : ∀ ω, lineVar k ω ^ 3 = lineVar k ω := by
    intro ω
    have h : lineVar k ω ^ 2 = 1 := by rw [pow_two]; exact lineVar_sq k ω
    calc lineVar k ω ^ 3 = lineVar k ω ^ 2 * lineVar k ω := by ring
      _ = lineVar k ω := by rw [h, one_mul]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  exact integral_lineVar k

/-- the fourth moment of a line variable is one. -/
theorem integral_lineVar_pow_four (k : LineIndex dfix) :
    ∫ ω, lineVar k ω ^ 4 ∂(environmentLaw dfix) = 1 := by
  have hpt : ∀ ω, lineVar k ω ^ 4 = (1 : ℝ) := by
    intro ω
    have h : lineVar k ω ^ 2 = 1 := by rw [pow_two]; exact lineVar_sq k ω
    calc lineVar k ω ^ 4 = (lineVar k ω ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h, one_pow]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  simp

/-- the second moment of a line variable is one. -/
theorem integral_lineVar_sq (k : LineIndex dfix) :
    ∫ ω, lineVar k ω ^ 2 ∂(environmentLaw dfix) = 1 := by
  have hpt : ∀ ω, lineVar k ω ^ 2 = (1 : ℝ) := fun ω => by
    rw [pow_two]; exact lineVar_sq k ω
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  simp

/-- **the estimate `(ibp)` for a line variable**: a line variable takes the values `±1`, so
its second and fourth moments are one and the estimate of Proposition 3.1 reads
`|𝐄[ξ a(ξ)] - 𝐄[a'(ξ)]| ≤ (2/3) ‖a'''‖_∞`. -/
theorem abs_integral_lineVar_mul_sub_le (k : LineIndex dfix) {a a₁ a₂ a₃ : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ x ∈ Set.Icc (-1:ℝ) 1, HasDerivAt a (a₁ x) x)
    (h2 : ∀ x ∈ Set.Icc (-1:ℝ) 1, HasDerivAt a₁ (a₂ x) x)
    (h3 : ∀ x ∈ Set.Icc (-1:ℝ) 1, HasDerivAt a₂ (a₃ x) x)
    (hM : ∀ x ∈ Set.Icc (-1:ℝ) 1, |a₃ x| ≤ M) :
    |(∫ ω, lineVar k ω * a (lineVar k ω) ∂(environmentLaw dfix))
        - ∫ ω, a₁ (lineVar k ω) ∂(environmentLaw dfix)| ≤ 2 / 3 * M := by
  have h := abs_integral_mul_sub_le (μ := environmentLaw dfix) (ξ := lineVar k)
    (measurable_lineVar k) (abs_lineVar_le k) (integral_lineVar k)
    (integral_lineVar_pow_three k) h1 h2 h3 hM
  rw [integral_lineVar_sq k, integral_lineVar_pow_four k, one_mul] at h
  simpa using h

end OrientedLines
