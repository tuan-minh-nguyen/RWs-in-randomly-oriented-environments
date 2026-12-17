module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import OrientedLines.Model.Environment
public import OrientedLines.Path.Skorokhod

/-!
# Standard Brownian motion in `ℝ³`

A standard Brownian motion `B = (B_1, B_2, B_3)` in `ℝ³` is a centred Gaussian process
indexed by the axis and the time, with covariance `E[B_i(s) B_j(t)] = δ_{ij} min(s,t)`
and continuous paths. Its three coordinates are then independent standard real Brownian
motions.

The limits in Theorem 1.1 are the paths `t ↦ (σ_i B_i(t))_{i = 1,2,3}` with a constant
`σ_i` for each coordinate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OrientedLines

noncomputable section

/-- `B` is a standard Brownian motion in `ℝ³` under `P`, with every path continuous. -/
structure IsStandardBrownian {Ω : Type*} [MeasurableSpace Ω]
    (B : Axis → ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  gaussian : IsGaussianProcess (fun p : Axis × ℝ≥0 => B p.1 p.2) P
  mean : ∀ i t, P[B i t] = 0
  covariance : ∀ i j s t,
    cov[B i s, B j t; P] = if i = j then ((min s t : ℝ≥0) : ℝ) else 0
  cont : ∀ ω i, Continuous (B i · ω)

/-- A probability space carrying a standard Brownian motion in `ℝ³`. -/
structure StandardBrownianModel where
  /-- The sample space. -/
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  /-- The probability measure. -/
  P : Measure Ω
  [hP : IsProbabilityMeasure P]
  /-- The Brownian motion: `B i t` is the coordinate `i` at time `t`. -/
  B : Axis → ℝ≥0 → Ω → ℝ
  isStandard : IsStandardBrownian B P

attribute [instance] StandardBrownianModel.mΩ StandardBrownianModel.hP

/-- The path `t ↦ (σ_i B_i(t))_{i = 1,2,3}` as a point of the Skorokhod space
`D([0,∞), ℝ³)`. -/
def StandardBrownianModel.scaledPath (M : StandardBrownianModel) (σ : Axis → ℝ) (w : M.Ω) :
    SkorokhodSpace (EuclideanSpace ℝ (Fin 3)) :=
  SkorokhodSpace.ofContinuous (fun t => WithLp.toLp 2 (fun i => σ i * M.B i t w))
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => continuous_const.mul (M.isStandard.cont w i)))

@[simp] theorem StandardBrownianModel.scaledPath_apply (M : StandardBrownianModel)
    (σ : Axis → ℝ) (w : M.Ω) (t : ℝ≥0) (i : Axis) :
    M.scaledPath σ w t i = σ i * M.B i t w := rfl

/-- Each coordinate of a standard Brownian motion in `ℝ³` is a real Brownian motion. -/
theorem IsStandardBrownian.isBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    {B : Axis → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsStandardBrownian B P) (i : Axis) : IsBrownianReal (B i) P where
  toIsPreBrownianReal := by
    apply IsGaussianProcess.isPreBrownianReal_of_covariance
      (hB.gaussian.comp_right (fun t => (i, t))) (hB.mean i)
    intro s t hst
    simpa [min_eq_left hst] using hB.covariance i i s t
  cont := Filter.Eventually.of_forall (fun ω => hB.cont ω i)

end

end OrientedLines
