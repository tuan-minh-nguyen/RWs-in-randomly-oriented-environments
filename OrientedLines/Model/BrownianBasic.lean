module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import OrientedLines.Model.Brownian

/-!
# Basic properties of a standard Brownian motion in `ℝ³`

The coordinates are independent, start at zero and have the laws `N(0,t)`. These lemmas
were written and checked by the independent audit of the statement of Theorem 1.1
(17 December 2026).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory OrientedLines
open scoped ENNReal NNReal

namespace OrientedLines

variable {Ω : Type*} [MeasurableSpace Ω] {B : Axis → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- the three coordinates of a `IsStandardBrownian` process are independent processes -/
theorem iIndep_coordinates (hB : IsStandardBrownian B P) :
    iIndepFun (fun (i : Axis) (ω : Ω) (s : ℝ≥0) => B i s ω) P := by
  have hG : IsGaussianProcess (fun (p : (_ : Axis) × ℝ≥0) ω => B p.1 p.2 ω) P :=
    hB.gaussian.comp_right (fun p : (_ : Axis) × ℝ≥0 => (p.1, p.2))
  refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero (S := fun _ : Axis => ℝ≥0)
    (X := fun i s => B i s) hG (fun i s => hB.gaussian.aemeasurable (i, s)) ?_
  intro i j hij s t
  simpa [hij] using hB.covariance i j s t

/-- each coordinate is a real Brownian motion in the sense of Mathlib (project lemma) -/
example (hB : IsStandardBrownian B P) (i : Axis) : IsBrownianReal (B i) P := hB.isBrownianReal i

/-- it starts at zero almost surely -/
theorem start_zero (hB : IsStandardBrownian B P) (i : Axis) : ∀ᵐ ω ∂P, B i 0 ω = 0 :=
  (hB.isBrownianReal i).toIsPreBrownianReal.eval_zero_ae_eq_zero

/-- the marginal at time `t` is `N(0,t)` -/
theorem marginal (hB : IsStandardBrownian B P) (i : Axis) (t : ℝ≥0) :
    HasLaw (B i t) (gaussianReal 0 t) P :=
  (hB.isBrownianReal i).toIsPreBrownianReal.hasLaw_eval t

end OrientedLines
