module
public import OrientedLines.Model.PhysicalTimeLimit
public import OrientedLines.Model.OneDirectionTheorem
public import OrientedLines.Model.AnnealedCovarianceTransfer

/-! # Generic passage from the dyadic approximation to the conclusions of Lemma 6.1

The hypotheses here concern the continuous approximants obtained after applying
the martingale FCLT and the corrector stopping estimate. The independent
mean square displacement implication is proved in `GenericCorrectorApproximation`.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
namespace OrientedLines

theorem quenched_annealed_physical_of_dyadic {dfix : ℕ} {γ : ℝ}
    (B : StandardBrownianModel) (σ : Axis→ℝ)
    (h : ∀ᵐ ω ∂environmentLaw dfix,
      ∃ Y : ℕ→WalkSpace→C(ℝ≥0,PathEuclidean),
        (∀ n,Measurable (Y n)) ∧
        TendstoInDistribution Y atTop (scaledBrownianContinuous B σ)
          (fun _=>quenchedLaw ω 0) B.P ∧
        IsTightMeasureSet (Set.range fun n=>(quenchedLaw ω 0).map (Y n)) ∧
        ∀ H : ℕ,∀ δ>0,Tendsto (fun n=>(quenchedLaw ω 0)
          {z | ∃ t≤(H:ℝ≥0),δ<dist (dyadicScaledWalk dfix γ n z t) (Y n z t)}) atTop (𝓝 0)) :
    (∀ᵐ ω ∂environmentLaw dfix,TendstoInDistribution
      (fun T : ℝ≥0=>scaledPath (spatialScale dfix γ T) T) atTop
      (B.scaledPath σ) (fun _=>quenchedLaw ω 0) B.P) ∧
    TendstoInDistribution
      (fun T : ℝ≥0=>fun p : Environment dfix×WalkSpace=>scaledPath (spatialScale dfix γ T) T p.2)
      atTop (B.scaledPath σ) (fun _=>annealedLaw dfix 0) B.P := by
  have hQ : ∀ᵐ ω ∂environmentLaw dfix,TendstoInDistribution
      (fun T : ℝ≥0=>scaledPath (spatialScale dfix γ T) T) atTop
      (B.scaledPath σ) (fun _=>quenchedLaw ω 0) B.P := by
    filter_upwards [h] with ω hω
    obtain ⟨Y,hYm,hY,ht,hnear⟩ := hω
    exact physical_limit_of_dyadic (quenchedLaw ω 0) B σ Y hYm hY ht hnear
  exact ⟨hQ,annealed_of_quenched (environmentLaw dfix) (quenchedKernel dfix 0) B.P
    (fun T=>scaledPath (spatialScale dfix γ T) T) (B.scaledPath σ)
    (fun _=>measurable_scaledPath _ _) (by simpa only [quenchedKernel_apply] using hQ)⟩

end OrientedLines
