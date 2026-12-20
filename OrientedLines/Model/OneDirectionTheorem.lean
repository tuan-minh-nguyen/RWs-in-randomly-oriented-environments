module

public import OrientedLines.Model.OneDirectionPhysicalLimit
public import OrientedLines.Model.OneDirectionCovariance
import OrientedLines.Model.PathMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The one-direction instance of Theorem 1.1 -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology BoundedContinuousFunction
namespace OrientedLines

private theorem annealed_of_quenched
    {Ω Γ Λ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Λ]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (K : Kernel Ω Γ) [IsMarkovKernel K]
    (Q : Measure Λ) [IsProbabilityMeasure Q] (X : ℝ≥0 → Γ → E) (Z : Λ → E)
    (hX : ∀ T, Measurable (X T))
    (h : ∀ᵐ ω ∂P, TendstoInDistribution X atTop Z (fun _ => K ω) Q) :
    TendstoInDistribution (fun T (p : Ω × Γ) => X T p.2) atTop Z (fun _ => P ⊗ₘ K) Q := by
  obtain ⟨ω,hω⟩ := h.exists
  have hZ := hω.aemeasurable_limit
  have hm (T : ℝ≥0) : AEMeasurable (fun p : Ω × Γ => X T p.2) (P ⊗ₘ K) :=
    ((hX T).comp measurable_snd).aemeasurable
  let μs (T : ℝ≥0) : ProbabilityMeasure E :=
    ⟨(P ⊗ₘ K).map (fun p => X T p.2), Measure.isProbabilityMeasure_map (hm T)⟩
  let μ : ProbabilityMeasure E := ⟨Q.map Z, Measure.isProbabilityMeasure_map hZ⟩
  refine ⟨hm,hZ,?_⟩
  change Tendsto μs atTop (𝓝 μ)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro F
  let A T (ω : Ω) := ∫ p, F (X T p) ∂K ω
  let L := ∫ w, F (Z w) ∂Q
  have hI (T : ℝ≥0) : Integrable (fun p : Ω × Γ => F (X T p.2)) (P ⊗ₘ K) :=
    Integrable.of_bound (F.continuous.measurable.comp_aemeasurable (hm T)).aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun p => F.norm_coe_le_norm _)
  have hIA (T : ℝ≥0) : Integrable (A T) P := (hI T).integral_compProd
  have hEq (T : ℝ≥0) : (∫ z, F z ∂(μs T : Measure E)) = ∫ ω, A T ω ∂P := by
    change (∫ z, F z ∂(P ⊗ₘ K).map (fun p => X T p.2)) = _
    rw [integral_map (hm T) F.continuous.measurable.aestronglyMeasurable,
      Measure.integral_compProd (hI T)]
  have hLim : (∫ z, F z ∂(μ : Measure E)) = L :=
    integral_map hZ F.continuous.measurable.aestronglyMeasurable
  simp_rw [hEq,hLim]
  have hPoint : ∀ᵐ ω ∂P, Tendsto (fun T => A T ω) atTop (𝓝 L) := by
    filter_upwards [h] with ω hω
    let μ' (T : ℝ≥0) : ProbabilityMeasure E := ⟨(K ω).map (X T),
      Measure.isProbabilityMeasure_map (hX T).aemeasurable⟩
    have hh : Tendsto μ' atTop (𝓝 μ) := hω.tendsto
    have hf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hh F
    have he (T : ℝ≥0) : (∫ z, F z ∂(μ' T : Measure E)) = A T ω :=
      integral_map (hX T).aemeasurable F.continuous.measurable.aestronglyMeasurable
    simp_rw [he,hLim] at hf
    exact hf
  have hbound (T : ℝ≥0) (ω : Ω) : ‖A T ω‖ ≤ ‖F‖ := by
    have hi : Integrable (fun p => |F (X T p)|) (K ω) :=
      Integrable.of_bound (F.continuous.measurable.comp (hX T)).abs.aestronglyMeasurable ‖F‖
        (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs,abs_abs] using F.norm_coe_le_norm (X T p))
    calc
      _ ≤ ∫ p, |F (X T p)| ∂K ω := by
        rw [Real.norm_eq_abs]
        exact abs_integral_le_integral_abs
      _ ≤ ∫ _ : Γ, ‖F‖ ∂K ω :=
        integral_mono hi (integrable_const _) fun p => F.norm_coe_le_norm (X T p)
      _ = ‖F‖ := by rw [integral_const, probReal_univ,one_smul]
  have hg := tendsto_integral_filter_of_dominated_convergence (fun _ : Ω => ‖F‖)
    (Eventually.of_forall fun T => (hIA T).aestronglyMeasurable)
    (Eventually.of_forall fun T => Eventually.of_forall (hbound T))
    (integrable_const _) hPoint
  simpa only [integral_const,probReal_univ,one_smul] using hg

/-- Quenched convergence implies annealed convergence by dominated
convergence against each bounded continuous path test. -/
theorem annealed_oneDirection_physical (M : StandardBrownianModel) :
    TendstoInDistribution
      (fun (T : ℝ≥0) (p : Environment 1 × WalkSpace) =>
        scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T p.2)
      atTop (M.scaledPath LineModel.one.limitCoeff) (fun _ => annealedLaw 1 0) M.P := by
  exact annealed_of_quenched (environmentLaw 1) (quenchedKernel 1 0) M.P
    (fun T => scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T)
    (M.scaledPath LineModel.one.limitCoeff) (fun _ => measurable_scaledPath _ _)
    (by simpa only [quenchedKernel_apply] using ae_quenched_oneDirection_physical M)

/-- Every clause of Theorem 1.1 in the one-direction regime, including the
limit of the annealed covariance matrix at time one. The two- and
three-direction instances are separate obligations. -/
theorem invariance_principle_one (M : StandardBrownianModel) :
    (∀ᵐ ω ∂environmentLaw 1,
      TendstoInDistribution
        (fun (T : ℝ≥0) (z : WalkSpace) =>
          scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T z)
        atTop (M.scaledPath LineModel.one.limitCoeff) (fun _ => quenchedLaw ω 0) M.P) ∧
    TendstoInDistribution
      (fun (T : ℝ≥0) (q : Environment 1 × WalkSpace) =>
        scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T q.2)
      atTop (M.scaledPath LineModel.one.limitCoeff) (fun _ => annealedLaw 1 0) M.P ∧
    (∀ (T : ℝ≥0) (i : Axis),
      MemLp
        (fun q : Environment 1 × WalkSpace =>
          scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T q.2 1 i)
        2 (annealedLaw 1 0)) ∧
    ∀ i j : Axis, Tendsto
      (fun T : ℝ≥0 =>
        cov[fun q : Environment 1 × WalkSpace =>
              scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T q.2 1 i,
            fun q : Environment 1 × WalkSpace =>
              scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T q.2 1 j;
            annealedLaw 1 0])
      atTop
      (𝓝 (cov[fun w => M.scaledPath LineModel.one.limitCoeff w 1 i,
              fun w => M.scaledPath LineModel.one.limitCoeff w 1 j; M.P])) :=
  ⟨ae_quenched_oneDirection_physical M, annealed_oneDirection_physical M,
    memLp_two_scaledPath_statement LineModel.one, oneDirection_annealed_scaled_covariance_tendsto M⟩

end OrientedLines
