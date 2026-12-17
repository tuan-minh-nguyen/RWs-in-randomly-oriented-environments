module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OrientedLines.Model.Walk
public import OrientedLines.Path.Skorokhod

/-!
# The rescaled walk as a random element of the Skorokhod space

For a time scale `T` and a normalisation `a_i` of each coordinate, the rescaled walk is
the path `t ↦ (X_i(T t) / a_i)_{i = 1,2,3}` in `D([0,∞), ℝ³)`. In Theorem 1.1 the
oriented coordinates are normalised by `√(T (log T)^γ)` and the free coordinates by `√T`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace OrientedLines

noncomputable section

/-- The point `(x_i / a_i)_{i = 1,2,3}` of `ℝ³`. -/
def rescale (a : Axis → ℝ) (x : Lattice) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => (a i)⁻¹ * (x i : ℝ))

@[simp] theorem rescale_apply (a : Axis → ℝ) (x : Lattice) (i : Axis) :
    rescale a x i = (a i)⁻¹ * (x i : ℝ) := rfl

/-- The image of a càdlàg path in a discrete space is càdlàg. -/
theorem JumpClock.IsCadlagPath.map_of_discrete {D E : Type*} [TopologicalSpace D]
    [DiscreteTopology D] [TopologicalSpace E] (f : D → E) {X : ℝ → D}
    (hX : JumpClock.IsCadlagPath X) : JumpClock.IsCadlagPath (fun t => f (X t)) := by
  have hf : Continuous f := continuous_of_discreteTopology
  constructor
  · intro t
    exact hf.continuousAt.comp_continuousWithinAt (hX.1 t)
  · intro t
    obtain ⟨l, hl⟩ := hX.2 t
    exact ⟨f l, hf.continuousAt.tendsto.comp hl⟩

/-- The rescaled walk `t ↦ (X_i(T t) / a_i)_{i = 1,2,3}` started at the origin, as a point
of the Skorokhod space `D([0,∞), ℝ³)`. -/
def scaledPath (a : Axis → ℝ) (T : ℝ≥0) (z : WalkSpace) :
    SkorokhodSpace (EuclideanSpace ℝ (Fin 3)) :=
  SkorokhodSpace.ofCadlag (fun s => rescale a (continuousPath 0 z s))
    ((isCadlagPath_continuousPath 0 z).map_of_discrete (rescale a)) T

@[simp] theorem scaledPath_apply (a : Axis → ℝ) (T : ℝ≥0) (z : WalkSpace) (t : ℝ≥0)
    (i : Axis) :
    scaledPath a T z t i = (a i)⁻¹ * (continuousPath 0 z ((T : ℝ) * (t : ℝ)) i : ℝ) := rfl

/-- The normalisation of Theorem 1.1 at time `T`: `√(T (log T)^γ)` for the coordinates
along the oriented axes and `√T` for the coordinates along the free axes. -/
def spatialScale (dfix : ℕ) (γ : ℝ) (T : ℝ) (i : Axis) : ℝ :=
  if (i : ℕ) < dfix then Real.sqrt (T * Real.log T ^ γ) else Real.sqrt T

end

end OrientedLines
