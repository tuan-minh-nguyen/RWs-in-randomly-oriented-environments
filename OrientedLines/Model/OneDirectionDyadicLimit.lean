module

public import OrientedLines.Model.OneDirectionOriginalDyadic
public import OrientedLines.Model.PathSpaceMeasurability
public import OrientedLines.Path.SkorokhodApproximation

/-! # Quenched functional convergence of the original walk along dyadic times -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal OrientedLines.Whitt
namespace OrientedLines

/-- The joint functional limit of the original walk under the quenched law
on the full half-line along dyadic times, with the standardising divisors
used in the martingale proof. -/
theorem ae_quenched_originalDyadic_limit (M : StandardBrownianModel) :
    ∀ᵐ ω ∂environmentLaw 1,
      TendstoInDistribution originalDyadicPath atTop
        (fun w => SkorokhodSpace.ofContinuous (brownianHalfLine M w) (brownianHalfLine M w).continuous)
        (fun _ => quenchedLaw ω 0) M.P := by
  filter_upwards [ae_originalDyadic_uniform_coupling, ae_quenched_halfLineVectorPolygon_under_walk M,
    ae_quenched_halfLineVectorPolygon_tight] with ω hnear hY htight
  have hYm (n : ℕ) : Measurable (fun p : WalkSpace => halfLineVectorPolygon ω n p.2) :=
    (measurable_halfLineVectorPolygon ω n).comp measurable_snd
  have ht' : IsTightMeasureSet (Set.range fun n =>
      (quenchedLaw ω 0).map (fun p : WalkSpace => halfLineVectorPolygon ω n p.2)) := by
    apply htight.subset
    rintro _ ⟨n,rfl⟩
    refine ⟨n,?_⟩
    have hmp := measurePreserving_snd (μ := gapLaw) (ν := skeletonLaw ω 0)
    change (skeletonLaw ω 0).map (halfLineVectorPolygon ω n) =
      (gapLaw.prod (skeletonLaw ω 0)).map (halfLineVectorPolygon ω n ∘ Prod.snd)
    rw [← Measure.map_map (measurable_halfLineVectorPolygon ω n) measurable_snd,hmp.map_eq]
  refine tendstoInDistribution_skorokhod_of_uniform_approx hY hYm ht' ?_ fun H δ hδ =>
    ⟨fun n => measurableSet_original_dyadic_coupling ω H n δ,hnear H δ hδ⟩
  intro n
  exact (measurable_skorokhod_walk
    (fun x a => (vectorArrayScale 1 a n)⁻¹ * (x a:ℝ)) ((2:ℝ≥0)^n)).aemeasurable

end OrientedLines
