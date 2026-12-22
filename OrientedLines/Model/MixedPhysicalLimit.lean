module
public import OrientedLines.Model.MixedQuenchedLimit
public import OrientedLines.Model.PhysicalTimeLimit

/-! # Quenched convergence at all physical times for two and three oriented axes -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped ENNReal NNReal Topology OrientedLines
namespace OrientedLines
open Analysis
variable {dfix : ℕ}

theorem ae_quenched_mixed_physical (W : ContinuousTimeWhitt) (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (B : StandardBrownianModel) :
    ∀ᵐ ω ∂environmentLaw dfix,TendstoInDistribution
      (fun T : ℝ≥0=>scaledPath (spatialScale dfix (1/iterationPower dfix) T) T) atTop
      (B.scaledPath (mixedLimitDeviation dfix)) (fun _=>quenchedLaw ω 0) B.P := by
  filter_upwards [ae_dyadic_mixed_smooth_and_walk W hd A hA B] with ω hω
  obtain ⟨θ,hY,ht,hnear⟩ := hω
  exact physical_limit_of_dyadic (dfix:=dfix) (γ:=1/iterationPower dfix)
    (quenchedLaw ω 0) B (mixedLimitDeviation dfix) (fun n=>dyadicSmoothMartingale hd A n ω θ)
    (fun n=>measurable_dyadicSmoothMartingale hd A n ω θ) hY ht hnear

end OrientedLines
