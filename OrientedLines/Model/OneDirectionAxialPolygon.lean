module

public import OrientedLines.Model.OneDirectionAxialArrayQV
public import OrientedLines.Model.Brownian
public import OrientedLines.Whitt.FunctionalCLT

/-!
# A quenched functional limit for the axial skeleton polygon

The polygon uses the actual corrected increments on the quenched
skeleton, not a surrogate. Its time interval is scaled to one.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal OrientedLines.Whitt
namespace OrientedLines

/-- Brownian motion on the unit interval, viewed as a continuous path. -/
noncomputable def brownianUnitPath (M : StandardBrownianModel) (j : Axis) (p : M.Ω) :
    C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t => M.B j ⟨t.1,t.2.1⟩ p,
    (M.isStandard.cont p j).comp (continuous_subtype_val.subtype_mk fun t => t.property.1)⟩

theorem aemeasurable_brownianUnitPath (M : StandardBrownianModel) (j : Axis) :
    AEMeasurable (brownianUnitPath M j) M.P := by
  apply Whitt.aemeasurable_continuousPath
  intro t
  exact ((M.isStandard.isBrownianReal j).toIsPreBrownianReal).aemeasurable _

theorem tendsto_axialArrayLength {H : ℕ} (hH : 0 < H) :
    Tendsto (axialArrayLength H) atTop atTop := by
  have h₁ : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine tendsto_atTop_mono (fun n => ?_) h₁
  unfold axialArrayLength
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem ae_quenched_axialMartingale_polygon (M : StandardBrownianModel) {H : ℕ} (hH : 0 < H) :
    ∀ᵐ ω ∂environmentLaw 1,
      TendstoInDistribution
        (fun n => Whitt.arrayPolygon (axialArrayLength H n) ((axialMartingaleArray ω H).d n))
        atTop (brownianUnitPath M 0) (fun _ => skeletonLaw ω 0) M.P := by
  filter_upwards [ae_quenched_axialMartingaleArray_qv hH, ae_quenched_axialMartingaleArray_lindeberg hH]
    with ω hQ hL
  let A := axialMartingaleArray ω H
  refine Whitt.tendstoInDistribution_arrayPolygon A (tendsto_axialArrayLength hH) hQ
    (A.smallSteps_of_lindeberg hL) (aemeasurable_brownianUnitPath M 0) ?_
  intro I
  let t : I → ℝ≥0 := fun s => ⟨s.val.val,s.val.property.1⟩
  have hB := (M.isStandard.isBrownianReal 0).toIsPreBrownianReal
  exact Whitt.tendstoInDistribution_partialSums A (fun s : I => s.val) hQ hL
    (hB.isGaussianProcess.comp_right t) (fun i => hB.integral_eval (t i))
    (fun i j => hB.covariance_eval (t i) (t j))

end OrientedLines
