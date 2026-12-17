module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Moments.Covariance
public import OrientedLines.Model.Brownian
public import OrientedLines.Model.LineModel
public import OrientedLines.Model.ScaledPath
public import Frozen.Providers.InvariancePrinciple

/-!
# Theorem 1.1: superdiffusive invariance principles

Let `B` be a standard Brownian motion in `ℝ³`. For one, two or three oriented axes, the
rescaled walk converges to `(σ_i B_i)_{i = 1,2,3}` in distribution in the Skorokhod space
`D([0,∞), ℝ³)` with the `J₁` topology, as the time scale `T` tends to infinity:

* for almost every environment, under the quenched law;
* under the annealed law.

The coordinates along the oriented axes are normalised by `√(T (log T)^γ)` and their limit
has standard deviation `σ`, with `(γ, σ)` equal to `(1, π^(-1/2))`, `(2/3, (3/(2π))^(1/3))`
and `(1/2, (2/π)^(1/4))` for one, two and three oriented axes. The coordinates along the
free axes are normalised by `√T` and their limit has standard deviation `1`.

Moreover, the rescaled position at time one is square integrable under the annealed law,
and its covariance matrix converges to that of the limit.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace OrientedLines

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Theorem 1.1.** Quenched and annealed invariance principles for the walk in a line
environment with one, two or three oriented axes, and convergence of the annealed
covariance matrix. -/
theorem invariance_principle (M : StandardBrownianModel) (m : LineModel) :
    (∀ᵐ ω ∂environmentLaw m.dfix,
      TendstoInDistribution
        (fun (T : ℝ≥0) (z : WalkSpace) =>
          scaledPath (spatialScale m.dfix m.logExponent T) T z)
        atTop (M.scaledPath m.limitCoeff) (fun _ => quenchedLaw ω 0) M.P) ∧
    TendstoInDistribution
      (fun (T : ℝ≥0) (q : Environment m.dfix × WalkSpace) =>
        scaledPath (spatialScale m.dfix m.logExponent T) T q.2)
      atTop (M.scaledPath m.limitCoeff) (fun _ => annealedLaw m.dfix 0) M.P ∧
    (∀ (T : ℝ≥0) (i : Axis),
      MemLp
        (fun q : Environment m.dfix × WalkSpace =>
          scaledPath (spatialScale m.dfix m.logExponent T) T q.2 1 i)
        2 (annealedLaw m.dfix 0)) ∧
    ∀ i j : Axis, Tendsto
      (fun T : ℝ≥0 =>
        cov[fun q : Environment m.dfix × WalkSpace =>
              scaledPath (spatialScale m.dfix m.logExponent T) T q.2 1 i,
            fun q : Environment m.dfix × WalkSpace =>
              scaledPath (spatialScale m.dfix m.logExponent T) T q.2 1 j;
            annealedLaw m.dfix 0])
      atTop
      (𝓝 (cov[fun w => M.scaledPath m.limitCoeff w 1 i,
              fun w => M.scaledPath m.limitCoeff w 1 j; M.P])) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end OrientedLines
-- FROZEN_ANCHOR_SUFFIX_END
