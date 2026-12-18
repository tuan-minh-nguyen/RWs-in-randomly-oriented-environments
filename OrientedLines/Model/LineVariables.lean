module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import OrientedLines.Model.DriftCovariance

/-!
# The line variables as an orthonormal family

Section 2.4 of the manuscript builds random fields as square-integrable linear combinations
of the line variables, "computing their covariances from the inner products of the
corresponding coefficient sequences". That computation is the statement that the line
variables are an orthonormal family in `L²(ℙ)`, which is proved here: they are bounded, they
have mean zero, their squares are one, and distinct ones are independent — distinct axes by
the independence of the families, and distinct lines of one axis by the independence of the
coordinates within a family.

## Main results

* `OrientedLines.integral_lineVar_mul`: the covariance of two line variables.
* `OrientedLines.orthonormal_lineLp`: they form an orthonormal family in `L²(ℙ)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OrientedLines

variable {dfix : ℕ}

/-- a line of the environment: an oriented axis and a line of that axis -/
abbrev LineIndex (dfix : ℕ) := Σ i : OrientedAxis dfix, TransversePlane i.1

/-- the line variable `ω(z, i)`, as a real random variable -/
def lineVar (k : LineIndex dfix) : Environment dfix → ℝ := fun ω => (sgn (ω k.1 k.2) : ℝ)

theorem measurable_lineVar (k : LineIndex dfix) : Measurable (lineVar k) :=
  measurable_sgn_real.comp ((measurable_pi_apply k.2).comp (measurable_pi_apply k.1))

@[simp] theorem lineVar_sq (k : LineIndex dfix) (ω : Environment dfix) :
    lineVar k ω * lineVar k ω = 1 := by
  unfold lineVar sgn
  by_cases h : ω k.1 k.2 <;> simp [h]

theorem abs_lineVar_le (k : LineIndex dfix) (ω : Environment dfix) : |lineVar k ω| ≤ 1 := by
  unfold lineVar sgn
  by_cases h : ω k.1 k.2 <;> simp [h]

theorem memLp_lineVar (k : LineIndex dfix) (p : ℝ≥0∞) :
    MemLp (lineVar k) p (environmentLaw dfix) := by
  refine memLp_top_of_bound (measurable_lineVar k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => ?_) |>.mono_exponent le_top
  simpa using abs_lineVar_le k ω

theorem integral_lineVar (k : LineIndex dfix) :
    ∫ ω, lineVar k ω ∂environmentLaw dfix = 0 := integral_sgn_eval k.1 k.2

/-- **the covariance of two line variables.** -/
theorem integral_lineVar_mul (k l : LineIndex dfix) :
    ∫ ω, lineVar k ω * lineVar l ω ∂environmentLaw dfix = if k = l then 1 else 0 := by
  classical
  obtain ⟨i, u⟩ := k
  obtain ⟨j, v⟩ := l
  by_cases hkl : (⟨i, u⟩ : LineIndex dfix) = ⟨j, v⟩
  · rw [if_pos hkl, ← hkl]
    simp only [lineVar_sq]
    simp
  rw [if_neg hkl]
  have hindep : IndepFun (fun ω : Environment dfix => ω i u)
      (fun ω : Environment dfix => ω j v) (environmentLaw dfix) := by
    by_cases haxis : i = j
    · subst haxis
      exact indepFun_coord_of_ne_line i fun h => hkl (by rw [h])
    · exact indepFun_coord_of_ne_axis haxis u v
  have hindepR : IndepFun (lineVar (⟨i, u⟩ : LineIndex dfix))
      (lineVar (⟨j, v⟩ : LineIndex dfix)) (environmentLaw dfix) :=
    hindep.comp measurable_sgn_real measurable_sgn_real
  have hmul := hindepR.integral_mul_eq_mul_integral
    (measurable_lineVar (⟨i, u⟩ : LineIndex dfix)).aestronglyMeasurable
    (measurable_lineVar (⟨j, v⟩ : LineIndex dfix)).aestronglyMeasurable
  have hgoal : ∫ ω, lineVar (⟨i, u⟩ : LineIndex dfix) ω
        * lineVar (⟨j, v⟩ : LineIndex dfix) ω ∂environmentLaw dfix
      = ∫ ω, (lineVar (⟨i, u⟩ : LineIndex dfix)
        * lineVar (⟨j, v⟩ : LineIndex dfix)) ω ∂environmentLaw dfix := rfl
  rw [hgoal, hmul, integral_lineVar, zero_mul]

/-- the line variable as an element of `L²(ℙ)` -/
noncomputable def lineLp (k : LineIndex dfix) : Lp ℝ 2 (environmentLaw dfix) :=
  (memLp_lineVar k 2).toLp _

theorem inner_lineLp (k l : LineIndex dfix) :
    inner ℝ (lineLp k) (lineLp l) = if k = l then (1 : ℝ) else 0 := by
  rw [L2.inner_def]
  rw [← integral_lineVar_mul k l]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_lineVar k 2).coeFn_toLp, (memLp_lineVar l 2).coeFn_toLp]
    with ω h1 h2
  simp only [lineLp, RCLike.inner_apply, conj_trivial]
  rw [h1, h2]
  ring

/-- **the line variables are orthonormal in `L²(ℙ)`.** -/
theorem orthonormal_lineLp : Orthonormal ℝ (lineLp (dfix := dfix)) := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  rw [inner_lineLp]

/-! ### The random field of a coefficient sequence -/

/-- **the random field of a square-summable family of coefficients**: the manuscript's
`∑_z c(z) ω(z, i)`, which converges in `L²(ℙ)`. It is an isometry, so the covariance of two
such fields is the inner product of their coefficient sequences. -/
noncomputable def lineField (dfix : ℕ) :
    lp (fun _ : LineIndex dfix => ℝ) 2 →ₗᵢ[ℝ] Lp ℝ 2 (environmentLaw dfix) :=
  (orthonormal_lineLp (dfix := dfix)).orthogonalFamily.linearIsometry

/-- **the covariance of two such fields is the inner product of their coefficients.** -/
theorem inner_lineField (c c' : lp (fun _ : LineIndex dfix => ℝ) 2) :
    inner ℝ (lineField dfix c) (lineField dfix c') = inner ℝ c c' :=
  (lineField dfix).inner_map_map c c'

/-- the field of a single coefficient is the line variable -/
theorem lineField_single [DecidableEq (LineIndex dfix)] (k : LineIndex dfix) :
    lineField dfix (lp.single 2 k 1) = lineLp k := by
  rw [lineField, OrthogonalFamily.linearIsometry_apply_single]
  simp [LinearIsometry.toSpanSingleton_apply]

/-- **the line variables are independent**: the environment is a product measure over the
lines, so its coordinates are independent, and the line variables are functions of one
coordinate each. -/
theorem iIndepFun_lineVar (dfix : ℕ) :
    ProbabilityTheory.iIndepFun (lineVar (dfix := dfix)) (environmentLaw dfix) :=
  ProbabilityTheory.iIndepFun_uncurry_infinitePi
    (ι := OrientedAxis dfix) (κ := fun i => TransversePlane i.1)
    (Ω := fun _ _ => Bool) (𝓧 := fun _ _ => ℝ)
    (X := fun _ _ b => (sgn b : ℝ))
    (fun _ _ => fairOrientation) (fun _ _ => measurable_sgn_real)

end OrientedLines
