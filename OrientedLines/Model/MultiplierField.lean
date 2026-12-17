module

public import OrientedLines.Analysis.TorusFourier
public import OrientedLines.Model.LineVariables

/-!
# The random field of a multiplier

Section 2.4 of the manuscript writes its fields as `∑_z c(z) ω(z, i)` with `c` the Fourier
coefficients of a multiplier on the transverse torus of the axis `i`. This module assembles
that map from the two halves already proved: the line variables of one axis are an
orthonormal family in `L²(ℙ)`, and the Fourier coefficients of a square-integrable
multiplier are square summable.

The transverse plane `U_i = {x : x_i = 0}` is identified with the functions on the axes other
than `i`, which is the lattice dual to the torus indexing the characters, so the coefficients
of a multiplier index the lines of the axis `i` directly.

## Main results

* `OrientedLines.transverseEquiv`: the transverse plane as a lattice of rank `d - 1`.
* `OrientedLines.multiplierField`: the random field of a multiplier.
* `OrientedLines.norm_multiplierField_le`: its `L²` norm is at most that of the multiplier,
  which is Bessel's inequality and is the direction the variance bounds need.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory OrientedLines.Analysis
open scoped ENNReal

namespace OrientedLines

variable {dfix : ℕ}

/-! ### The transverse plane as the dual lattice -/

/-- the lattice dual to the transverse torus of an axis: the coordinates other than `i` -/
abbrev TorusIndex (i : Axis) := {j : Axis // j ≠ i} → ℤ

/-- **the transverse plane `U_i` is the lattice of the coordinates other than `i`.** -/
def transverseEquiv (i : Axis) : TransversePlane i ≃ TorusIndex i where
  toFun x j := x.1 j.1
  invFun y := ⟨fun j => if h : j = i then 0 else y ⟨j, h⟩, by simp⟩
  left_inv x := by
    refine Subtype.ext (funext fun j => ?_)
    by_cases h : j = i
    · subst h
      simpa using x.2.symm
    · simp [h]
  right_inv y := by
    refine funext fun j => ?_
    simp [j.2]

/-! ### The line variables in the complex `L²` -/

/-- a line variable as a complex random variable -/
noncomputable def lineVarC (k : LineIndex dfix) : Environment dfix → ℂ :=
  fun ω => (lineVar k ω : ℂ)

theorem memLp_lineVarC (k : LineIndex dfix) (p : ℝ≥0∞) :
    MemLp (lineVarC k) p (environmentLaw dfix) := by
  refine memLp_top_of_bound ?_ 1 (Filter.Eventually.of_forall fun ω => ?_) |>.mono_exponent le_top
  · exact (Complex.measurable_ofReal.comp (measurable_lineVar k)).aestronglyMeasurable
  · rw [lineVarC, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lineVar_le k ω

/-- a line variable as an element of the complex `L²` -/
noncomputable def lineLpC (k : LineIndex dfix) : Lp ℂ 2 (environmentLaw dfix) :=
  (memLp_lineVarC k 2).toLp _

theorem inner_lineLpC (k l : LineIndex dfix) :
    inner ℂ (lineLpC k) (lineLpC l) = if k = l then (1 : ℂ) else 0 := by
  classical
  rw [L2.inner_def]
  have hcongr : ∫ ω, (inner ℂ ((↑(lineLpC (dfix := dfix) k) : Environment dfix → ℂ) ω)
        ((↑(lineLpC (dfix := dfix) l) : Environment dfix → ℂ) ω)) ∂(environmentLaw dfix)
      = ∫ ω, ((lineVar k ω * lineVar l ω : ℝ) : ℂ) ∂(environmentLaw dfix) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_lineVarC (dfix := dfix) k 2).coeFn_toLp,
      (memLp_lineVarC (dfix := dfix) l 2).coeFn_toLp] with ω h1 h2
    simp only [lineLpC, RCLike.inner_apply] at h1 h2 ⊢
    rw [h1, h2, lineVarC, lineVarC]
    simp [mul_comm]
  rw [hcongr, integral_complex_ofReal, integral_lineVar_mul]
  by_cases h : k = l
  · rw [if_pos h, if_pos h]
    norm_num
  · rw [if_neg h, if_neg h]
    norm_num

/-- **the complex line variables are orthonormal.** -/
theorem orthonormal_lineLpC : Orthonormal ℂ (lineLpC (dfix := dfix)) := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  rw [inner_lineLpC]

/-! ### The field of a multiplier -/

/-- the line of the axis `i` through a point of the dual lattice -/
def sliceIndex (i : OrientedAxis dfix) (k : TorusIndex i.1) : LineIndex dfix :=
  ⟨i, (transverseEquiv i.1).symm k⟩

theorem injective_sliceIndex (i : OrientedAxis dfix) :
    Function.Injective (sliceIndex (dfix := dfix) i) := by
  intro k k' h
  simp only [sliceIndex, Sigma.mk.injEq, heq_eq_eq, true_and] at h
  exact (transverseEquiv i.1).symm.injective h

theorem orthonormal_sliceLpC (i : OrientedAxis dfix) :
    Orthonormal ℂ (fun k : TorusIndex i.1 => lineLpC (sliceIndex i k)) :=
  orthonormal_lineLpC.comp (sliceIndex i) (injective_sliceIndex i)

/-- the random field of a square-summable family of coefficients on the lines of one axis -/
noncomputable def sliceField (i : OrientedAxis dfix) :
    lp (fun _ : TorusIndex i.1 => ℂ) 2 →ₗᵢ[ℂ] Lp ℂ 2 (environmentLaw dfix) :=
  (orthonormal_sliceLpC i).orthogonalFamily.linearIsometry

/-- **the random field of a multiplier**: the manuscript's `∑_z c(z) ω(z, i)` with `c` the
Fourier coefficients of `m` on the transverse torus of the axis `i`. -/
noncomputable def multiplierField (i : OrientedAxis dfix) {T : ℝ} [Fact (0 < T)]
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) : Lp ℂ 2 (environmentLaw dfix) :=
  sliceField i (torusCoeff m)

variable {i : OrientedAxis dfix} {T : ℝ} [Fact (0 < T)]

theorem multiplierField_add (m m' : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    multiplierField i (m + m') = multiplierField i m + multiplierField i m' := by
  rw [multiplierField, multiplierField, multiplierField, torusCoeff_add, map_add]

theorem multiplierField_smul (c : ℂ) (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    multiplierField i (c • m) = c • multiplierField i m := by
  rw [multiplierField, multiplierField, torusCoeff_smul, map_smul]

/-- **the covariance of two multiplier fields is the inner product of their coefficients.** -/
theorem inner_multiplierField (m m' : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    inner ℂ (multiplierField i m) (multiplierField i m')
      = inner ℂ (torusCoeff m) (torusCoeff m') :=
  (sliceField i).inner_map_map _ _

/-- **the field of a multiplier has at most its `L²` norm**, by Bessel's inequality. -/
theorem norm_multiplierField_le (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    ‖multiplierField i m‖ ≤ ‖m‖ := by
  rw [multiplierField, (sliceField i).norm_map]
  exact norm_torusCoeff_le m

end OrientedLines
