module

public import OrientedLines.Analysis.CutoffMultiplier
public import OrientedLines.Analysis.TorusFourier
public import OrientedLines.Model.LineVariables
public import OrientedLines.Model.Translation
public import OrientedLines.Model.LaplacianL2
public import OrientedLines.Model.SubGaussian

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
* `OrientedLines.translateLpC_multiplierField`: translating the environment multiplies the
  multiplier by the character of the translation, which is how the manuscript turns the
  discrete derivatives of its fields into factors `e^{iθ_j} - 1`.
* `OrientedLines.fieldGrad_self_multiplierField`: the manuscript's `∇_i U_{i,j} = 0`, the
  field of a multiplier of the axis `i` is invariant along `i`.
* `OrientedLines.sum_fieldGradStar_cutLp`: the first identity of `(rep)` for the cut-off
  multipliers of `(fourier)`, in the manuscript's own form `-(φ_i - v_i)`.
* `OrientedLines.inner_lineDrift_translate`: the covariance `𝐄[φ_i (φ_j ∘ τ_x)]` of §2.4.
* `OrientedLines.sum_fieldGradStar_streamEntry`: the divergence of a column of the stream
  coefficients `κ_{R,ij} = 2(U_{j,i} - U_{i,j})`, the plaquette calculation of §2.4.
* `OrientedLines.sum_fieldGradStar_self_multiplierField`: the same for a free column, where
  it vanishes — the manuscript's `∇*κ_R e_j = 0` for `j > d_fix`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory OrientedLines.Analysis
open scoped ENNReal Nat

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

/-! ### Translation of the environment -/

/-- the transverse part of a translation, as a point of the lattice dual to the torus -/
def transversePart (i : Axis) (x : Lattice) : TorusIndex i := fun j => x j.1

theorem planeShift_transverseEquiv_symm (i : Axis) (x : Lattice) (k : TorusIndex i) :
    planeShift i x ((transverseEquiv i).symm k)
      = (transverseEquiv i).symm (k + transversePart i x) := by
  refine Subtype.ext (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj
    simp [planeShift, transverse, transverseEquiv]
  · simp only [planeShift, transverse, transverseEquiv, transversePart, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk, Function.update_of_ne hj, Pi.add_apply, dif_neg hj]
    ring

theorem sliceIndex_add (i : OrientedAxis dfix) (x : Lattice) (k : TorusIndex i.1) :
    (⟨i, planeShift i.1 x ((transverseEquiv i.1).symm k)⟩ : LineIndex dfix)
      = sliceIndex i (k + transversePart i.1 x) := by
  rw [sliceIndex, planeShift_transverseEquiv_symm]

/-- the translation of the environment, as an isometry of the complex `L²(ℙ)` -/
noncomputable def translateLpC (x : Lattice) :
    Lp ℂ 2 (environmentLaw dfix) →ₗᵢ[ℂ] Lp ℂ 2 (environmentLaw dfix) :=
  Lp.compMeasurePreservingₗᵢ ℂ (translate x) (measurePreserving_translate x)

theorem translateLpC_lineLpC (x : Lattice) (i : OrientedAxis dfix) (u : TransversePlane i.1) :
    translateLpC x (lineLpC (⟨i, u⟩ : LineIndex dfix))
      = lineLpC (⟨i, planeShift i.1 x u⟩ : LineIndex dfix) := by
  show Lp.compMeasurePreserving (translate x) (measurePreserving_translate x)
      (lineLpC (⟨i, u⟩ : LineIndex dfix)) = _
  rw [lineLpC, lineLpC, Lp.toLp_compMeasurePreserving]
  rfl

theorem hasSum_sliceField (c : lp (fun _ : TorusIndex i.1 => ℂ) 2) :
    HasSum (fun k : TorusIndex i.1 => c k • lineLpC (sliceIndex i k)) (sliceField i c) := by
  have h := (orthonormal_sliceLpC i).orthogonalFamily.hasSum_linearIsometry c
  simpa only [sliceField, LinearIsometry.toSpanSingleton_apply] using h

theorem hasSum_multiplierField (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    HasSum (fun k : TorusIndex i.1 => torusCoeff m k • lineLpC (sliceIndex i k))
      (multiplierField i m) :=
  hasSum_sliceField (torusCoeff m)

/-- the translate of one term of the expansion -/
theorem translateLpC_smul_lineLpC (x : Lattice) (k : TorusIndex i.1)
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    translateLpC x (torusCoeff m k • lineLpC (sliceIndex i k))
      = torusCoeff (charMul (transversePart i.1 x) m) (k + transversePart i.1 x)
          • lineLpC (sliceIndex i (k + transversePart i.1 x)) := by
  rw [map_smul, sliceIndex, translateLpC_lineLpC, sliceIndex_add, torusCoeff_charMul,
    add_sub_cancel_right]

/-- **translating the environment multiplies the multiplier by a character.** -/
theorem translateLpC_multiplierField (x : Lattice)
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    translateLpC x (multiplierField i m)
      = multiplierField i (charMul (transversePart i.1 x) m) := by
  have hL := (translateLpC (dfix := dfix) x).toContinuousLinearMap.hasSum
    (hasSum_multiplierField (i := i) (T := T) m)
  simp only [LinearIsometry.coe_toContinuousLinearMap] at hL
  rw [funext fun k => translateLpC_smul_lineLpC (i := i) x k m] at hL
  have hR : HasSum (fun k : TorusIndex i.1 =>
      torusCoeff (charMul (transversePart i.1 x) m) k • lineLpC (sliceIndex i k))
      (translateLpC x (multiplierField i m)) :=
    (Equiv.hasSum_iff (Equiv.addRight (transversePart i.1 x))).1 hL
  exact hR.unique (hasSum_multiplierField (charMul (transversePart i.1 x) m))

theorem multiplierField_sub (m m' : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    multiplierField i (m - m') = multiplierField i m - multiplierField i m' := by
  rw [sub_eq_add_neg, multiplierField_add, show -m' = (-1 : ℂ) • m' by simp,
    multiplierField_smul]
  simp [sub_eq_add_neg]

/-! ### The discrete derivative of a field -/

/-- the discrete derivative of a field along an axis: `∇_j F(ω) = F(τ_{e_j} ω) - F(ω)` -/
noncomputable def fieldGrad (j : Axis) (f : Lp ℂ 2 (environmentLaw dfix)) :
    Lp ℂ 2 (environmentLaw dfix) :=
  translateLpC (unitVec j) f - f

theorem transversePart_unitVec_self (i : Axis) : transversePart i (unitVec i) = 0 := by
  refine funext fun j => ?_
  rw [transversePart, unitVec, Pi.single_apply, if_neg j.2, Pi.zero_apply]

theorem transversePart_unitVec_of_ne {i j : Axis} (h : j ≠ i) :
    transversePart i (unitVec j) = Pi.single (⟨j, h⟩ : {l : Axis // l ≠ i}) 1 := by
  classical
  refine funext fun l => ?_
  rw [transversePart, unitVec, Pi.single_apply, Pi.single_apply]
  by_cases hl : (l : Axis) = j
  · rw [if_pos hl, if_pos (Subtype.ext hl : l = ⟨j, h⟩)]
  · rw [if_neg hl, if_neg fun hc => hl (by rw [hc])]

/-- **the discrete derivative of the field of a multiplier** is the field of the multiplier
times `e^{iθ_j} - 1`, written here with the character of the unit vector. -/
theorem fieldGrad_multiplierField (j : Axis)
    (m : Lp ℂ 2 (torusMeasure {l : Axis // l ≠ i.1} T)) :
    fieldGrad j (multiplierField i m)
      = multiplierField i (charMul (transversePart i.1 (unitVec j)) m - m) := by
  rw [fieldGrad, translateLpC_multiplierField, multiplierField_sub]

/-- **the field of a multiplier of the axis `i` does not change along `i`**: the manuscript's
`∇_i U_{i,j} = 0`. -/
theorem fieldGrad_self_multiplierField
    (m : Lp ℂ 2 (torusMeasure {l : Axis // l ≠ i.1} T)) :
    fieldGrad i.1 (multiplierField i m) = 0 := by
  rw [fieldGrad_multiplierField, transversePart_unitVec_self, charMul_zero, sub_self,
    multiplierField, torusCoeff_zero, map_zero]

/-- the field of a multiplier, as a linear map -/
noncomputable def multiplierFieldHom (i : OrientedAxis dfix) (T : ℝ) [Fact (0 < T)] :
    Lp ℂ 2 (torusMeasure {l : Axis // l ≠ i.1} T) →ₗ[ℂ] Lp ℂ 2 (environmentLaw dfix) where
  toFun := multiplierField i
  map_add' := multiplierField_add
  map_smul' c m := by simpa using multiplierField_smul c m

@[simp] theorem multiplierFieldHom_apply (m : Lp ℂ 2 (torusMeasure {l : Axis // l ≠ i.1} T)) :
    multiplierFieldHom i T m = multiplierField i m :=
  rfl

theorem multiplierField_sum {κ : Type*} (s : Finset κ)
    (u : κ → Lp ℂ 2 (torusMeasure {l : Axis // l ≠ i.1} T)) :
    multiplierField i (∑ k ∈ s, u k) = ∑ k ∈ s, multiplierField i (u k) := by
  exact map_sum (multiplierFieldHom i T) u s

/-- the adjoint discrete derivative: `∇*_j F(ω) = F(τ_{-e_j} ω) - F(ω)` -/
noncomputable def fieldGradStar (j : Axis) (f : Lp ℂ 2 (environmentLaw dfix)) :
    Lp ℂ 2 (environmentLaw dfix) :=
  translateLpC (-unitVec j) f - f

theorem transversePart_neg (i : Axis) (x : Lattice) :
    transversePart i (-x) = -transversePart i x :=
  funext fun _ => rfl

theorem fieldGradStar_multiplierField {j : Axis} (h : j ≠ i.1)
    (m : Lp ℂ 2 (torusMeasure {l : Axis // l ≠ i.1} T)) :
    fieldGradStar j (multiplierField i m)
      = multiplierField i (charMul (-(Pi.single (⟨j, h⟩ : {l : Axis // l ≠ i.1}) 1)) m - m) := by
  classical
  rw [fieldGradStar, translateLpC_multiplierField, multiplierField_sub, transversePart_neg,
    transversePart_unitVec_of_ne h]

/-- **a multiplier identity transfers to the fields**: this is the step of §2.4 that reads off
the identities `(rep)` by multiplying the Fourier multipliers. The hypothesis is the identity
`∑_{j≠i} (e^{-iθ_j} - 1) u_j = -m` between the multipliers themselves. -/
theorem sum_fieldGradStar_multiplierField
    (u : {l : Axis // l ≠ i.1} → Lp ℂ 2 (torusMeasure {l : Axis // l ≠ i.1} T))
    (m : Lp ℂ 2 (torusMeasure {l : Axis // l ≠ i.1} T))
    (hu : ∑ j : {l : Axis // l ≠ i.1}, (charMul (-(Pi.single j 1)) (u j) - u j) = -m) :
    ∑ j : {l : Axis // l ≠ i.1}, fieldGradStar j.1 (multiplierField i (u j))
      = -multiplierField i m := by
  classical
  have hterm : ∀ j : {l : Axis // l ≠ i.1},
      fieldGradStar j.1 (multiplierField i (u j))
        = multiplierField i (charMul (-(Pi.single j 1)) (u j) - u j) := by
    intro j
    rw [fieldGradStar_multiplierField j.2]
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← multiplierField_sum, hu,
    show -m = (-1 : ℂ) • m by simp, multiplierField_smul]
  simp

/-- **the first identity of `(rep)`**: for the multipliers of `(fourier)` cut off to a set
where the symbol of the homogenised Laplacian is bounded below, the sum of the adjoint
discrete derivatives of their fields is minus the field of the cut-off, which is the
manuscript's `φ_i - v_i`. -/
theorem sum_fieldGradStar_cutLp (σ : {l : Axis // l ≠ i.1} → ℝ) (K : Cutoff σ T) :
    ∑ j : {l : Axis // l ≠ i.1}, fieldGradStar j.1 (multiplierField i (cutLp K j))
      = -multiplierField i (indicatorLp K) :=
  sum_fieldGradStar_multiplierField _ _ (sum_charMul_cutLp K)

/-- the origin of the transverse plane -/
def transverseZero (i : Axis) : TransversePlane i := ⟨0, rfl⟩

theorem transverseEquiv_symm_zero (i : Axis) :
    (transverseEquiv i).symm 0 = transverseZero i := by
  refine Subtype.ext (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj
    simp [transverseEquiv, transverseZero]
  · simp [transverseEquiv, transverseZero]

theorem sliceField_single [DecidableEq (TorusIndex i.1)] (k : TorusIndex i.1) :
    sliceField i (lp.single 2 k 1) = lineLpC (sliceIndex i k) := by
  rw [sliceField, OrthogonalFamily.linearIsometry_apply_single]
  simp [LinearIsometry.toSpanSingleton_apply]

/-- **the field of the constant multiplier is the line variable through the origin**: the
manuscript's `φ_i`. -/
theorem multiplierField_torusCharLp_zero :
    multiplierField i (torusCharLp (T := T) (0 : TorusIndex i.1))
      = lineLpC (⟨i, transverseZero i.1⟩ : LineIndex dfix) := by
  classical
  rw [multiplierField, torusCoeff_torusCharLp, sliceField_single, sliceIndex,
    transverseEquiv_symm_zero]

/-- the drift of a line family: the manuscript's `φ_i`, the field of the constant multiplier -/
noncomputable def lineDrift (i : OrientedAxis dfix) : Lp ℂ 2 (environmentLaw dfix) :=
  lineLpC (⟨i, transverseZero i.1⟩ : LineIndex dfix)

/-- the low-frequency drift `v_i = P_R φ_i`: the field of the multiplier of the ball -/
noncomputable def lowFreqDrift (i : OrientedAxis dfix) {σ : {l : Axis // l ≠ i.1} → ℝ}
    (K : Cutoff σ T) : Lp ℂ 2 (environmentLaw dfix) :=
  multiplierField i (torusCharLp (T := T) (0 : TorusIndex i.1) - indicatorLp K)

/-- **the first identity of `(rep)` in the manuscript's form**: the sum of the adjoint
derivatives of the `U_{i,j}` is `-(φ_i - v_i)`. -/
theorem sum_fieldGradStar_cutLp_sub (σ : {l : Axis // l ≠ i.1} → ℝ) (K : Cutoff σ T) :
    ∑ j : {l : Axis // l ≠ i.1}, fieldGradStar j.1 (multiplierField i (cutLp K j))
      = -(lineDrift i - lowFreqDrift i K) := by
  rw [sum_fieldGradStar_cutLp, lineDrift, lowFreqDrift,
    ← multiplierField_torusCharLp_zero (T := T) (i := i), ← multiplierField_sub]
  congr 2
  abel

theorem planeShift_transverseZero (i : Axis) (x : Lattice) :
    planeShift i x (transverseZero i) = transverse i x := by
  refine Subtype.ext (funext fun j => ?_)
  simp [planeShift, transverseZero, transverse]

/-- **the covariance of the drifts under a translation**: the computation
`𝐄[φ_i (φ_j ∘ τ_x)] = 1_{i = j, x - x_i e_i = 0}` of §2.4. -/
theorem inner_lineDrift_translate (i j : OrientedAxis dfix) (x : Lattice) :
    inner ℂ (lineDrift i) (translateLpC x (lineDrift j))
      = if (⟨i, transverseZero i.1⟩ : LineIndex dfix)
          = ⟨j, transverse j.1 x⟩ then (1 : ℂ) else 0 := by
  classical
  rw [lineDrift, lineDrift, translateLpC_lineLpC, planeShift_transverseZero, inner_lineLpC]

/-- **the field of a multiplier of the axis `i` does not change along `i`**, for the adjoint
derivative. -/
theorem fieldGradStar_self_multiplierField
    (m : Lp ℂ 2 (torusMeasure {l : Axis // l ≠ i.1} T)) :
    fieldGradStar i.1 (multiplierField i m) = 0 := by
  rw [fieldGradStar, translateLpC_multiplierField, transversePart_neg,
    transversePart_unitVec_self, neg_zero, charMul_zero, sub_self]

/-- **the free directions of `(rep)`**: a free axis carries no lines, so the column of the
stream coefficients `κ_{R,ij} = 2(U_{j,i} - U_{i,j})` in a free direction `j` has no
transposed entry and reduces to `-2 U_{i,j}`. Every entry is then a field of its own axis
`i`, so the divergence of the column vanishes: the manuscript's `∇*κ_R e_j = 0` for
`j > d_fix`, the remaining input to the free-direction computation of Proposition 2.2. -/
theorem sum_fieldGradStar_self_multiplierField
    (m : ∀ k : OrientedAxis dfix, Lp ℂ 2 (torusMeasure {l : Axis // l ≠ k.1} T)) :
    ∑ k : OrientedAxis dfix, fieldGradStar k.1 (multiplierField k (m k)) = 0 := by
  rw [Finset.sum_congr rfl fun k _ => fieldGradStar_self_multiplierField (i := k) (m k)]
  simp

theorem fieldGradStar_sub (j : Axis) (f g : Lp ℂ 2 (environmentLaw dfix)) :
    fieldGradStar j (f - g) = fieldGradStar j f - fieldGradStar j g := by
  rw [fieldGradStar, fieldGradStar, fieldGradStar, map_sub]
  abel

theorem fieldGradStar_smul (j : Axis) (c : ℂ) (f : Lp ℂ 2 (environmentLaw dfix)) :
    fieldGradStar j (c • f) = c • fieldGradStar j f := by
  rw [fieldGradStar, fieldGradStar, map_smul, smul_sub]

/-- the entries of the stream coefficient `κ_{R,ij} = 2(U_{j,i} - U_{i,j})`, with the
transposed entries supplied as a family: they are fields of the axis `j`, so they are killed
by `∇*_j`. -/
noncomputable def streamEntry (i : OrientedAxis dfix)
    {σ : {l : Axis // l ≠ i.1} → ℝ} (K : Cutoff σ T)
    (U' : {l : Axis // l ≠ i.1} → Lp ℂ 2 (environmentLaw dfix))
    (j : {l : Axis // l ≠ i.1}) : Lp ℂ 2 (environmentLaw dfix) :=
  (2 : ℂ) • (U' j - multiplierField i (cutLp K j))

/-- **the plaquette calculation of §2.4**: the divergence of the `i`-th column of the stream
coefficients is `2(φ_i - v_i)`, the manuscript's `∇*κ_R e_i = -2(φ_i - v_i)` in the sign
convention `∇*_j g = g ∘ τ_{-e_j} - g`. The transposed entries contribute nothing because each
is a field of its own axis. -/
theorem sum_fieldGradStar_streamEntry (σ : {l : Axis // l ≠ i.1} → ℝ) (K : Cutoff σ T)
    (U' : {l : Axis // l ≠ i.1} → Lp ℂ 2 (environmentLaw dfix))
    (hU' : ∀ j, fieldGradStar j.1 (U' j) = 0) :
    ∑ j : {l : Axis // l ≠ i.1}, fieldGradStar j.1 (streamEntry i K U' j)
      = (2 : ℂ) • (lineDrift i - lowFreqDrift i K) := by
  have hterm : ∀ j : {l : Axis // l ≠ i.1},
      fieldGradStar j.1 (streamEntry i K U' j)
        = (2 : ℂ) • (-fieldGradStar j.1 (multiplierField i (cutLp K j))) := by
    intro j
    rw [streamEntry, fieldGradStar_smul, fieldGradStar_sub, hU' j, zero_sub]
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.smul_sum,
    show (∑ j : {l : Axis // l ≠ i.1}, -fieldGradStar j.1 (multiplierField i (cutLp K j)))
      = -∑ j : {l : Axis // l ≠ i.1},
          fieldGradStar j.1 (multiplierField i (cutLp K j)) from by simp,
    sum_fieldGradStar_cutLp_sub, neg_neg]

/-! ### Parseval and the corrector for one oriented direction -/

/-- Parseval's identity for the random field of a Fourier multiplier. -/
theorem norm_multiplierField_eq (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    ‖multiplierField i m‖ = ‖m‖ := by
  rw [multiplierField, (sliceField i).norm_map, norm_torusCoeff_eq]

/-- The Fourier corrector of Section 6.3, constructed in complex `L²`. -/
noncomputable def fourierCorrector (i : OrientedAxis dfix)
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T) :
    Lp ℂ 2 (environmentLaw dfix) :=
  multiplierField i (inverseCutLp K)

theorem fieldGrad_fourierCorrector
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T)
    {j : Axis} (hj : j ≠ i.1) :
    fieldGrad j (fourierCorrector i K) = (-2 : ℂ) • multiplierField i (cutLp K ⟨j, hj⟩) := by
  classical
  rw [fourierCorrector, fieldGrad_multiplierField, transversePart_unitVec_of_ne hj,
    charMul_sub_inverseCutLp, multiplierField_smul]

theorem fieldGrad_self_fourierCorrector
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T) :
    fieldGrad i.1 (fourierCorrector i K) = 0 :=
  fieldGrad_self_multiplierField _

/-- The `L²` norm of the corrector is exactly that of its inverse multiplier. -/
theorem norm_fourierCorrector
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T) :
    ‖fourierCorrector i K‖ = ‖inverseCutLp K‖ :=
  norm_multiplierField_eq _

/-- The gradient norm is twice that of the associated stream multiplier. -/
theorem norm_fieldGrad_fourierCorrector
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T)
    {j : Axis} (hj : j ≠ i.1) :
    ‖fieldGrad j (fourierCorrector i K)‖ = 2 * ‖cutLp K ⟨j, hj⟩‖ := by
  rw [fieldGrad_fourierCorrector K hj, norm_smul, norm_multiplierField_eq]
  norm_num

/-- The transverse Poisson equation `½ ∑_{j≠i} ∇*_j ∇_j u = φ_i - v_i`
as an identity in complex `L²`, with the corrector constructed by the inverse multiplier. -/
theorem fourierCorrector_poisson
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T) :
    (1 / 2 : ℂ) • (∑ j : {l : Axis // l ≠ i.1},
        fieldGradStar j.1 (fieldGrad j.1 (fourierCorrector i K))) =
      lineDrift i - lowFreqDrift i K := by
  classical
  have h : ∀ j : {l : Axis // l ≠ i.1},
      fieldGradStar j.1 (fieldGrad j.1 (fourierCorrector i K)) =
        (-2 : ℂ) • fieldGradStar j.1 (multiplierField i (cutLp K j)) := by
    intro j
    rw [fieldGrad_fourierCorrector K j.2, fieldGradStar_smul]
  rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.smul_sum,
    sum_fieldGradStar_cutLp_sub, smul_smul]
  norm_num

private theorem norm_sq_torusLp (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    ‖m‖ ^ 2 = ∫ θ, ‖m θ‖ ^ 2 ∂torusMeasure {j : Axis // j ≠ i.1} T := by
  apply Complex.ofReal_injective
  calc
    ((‖m‖ ^ 2 : ℝ) : ℂ) = inner ℂ m m := by
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) m).symm
    _ = _ := by
      rw [L2.inner_def, ← integral_complex_ofReal]
      exact integral_congr_ae (Filter.Eventually.of_forall fun θ => by
        change inner ℂ (m θ) (m θ) = ((‖m θ‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.ofReal_pow]
        exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (m θ))

/-- Exact second moment of the complex Fourier corrector, before estimating the
integral of the inverse symbol. -/
theorem norm_sq_fourierCorrector_integral
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T) :
    ‖fourierCorrector i K‖ ^ 2 =
      ∫ θ, ‖inverseCutMul K θ‖ ^ 2 ∂torusMeasure {j : Axis // j ≠ i.1} T := by
  rw [norm_fourierCorrector, norm_sq_torusLp]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_inverseCutMul K).coeFn_toLp] with θ hθ
  rw [inverseCutLp, hθ]

/-- The exact transverse gradient energy in (onevar), expressed as the integral of
twice the reciprocal symbol over the cut-off set. -/
theorem sum_norm_sq_fieldGrad_fourierCorrector
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T) :
    (∑ j : {j : Axis // j ≠ i.1}, ‖fieldGrad j.1 (fourierCorrector i K)‖ ^ 2) =
      ∫ θ, K.set.indicator (fun θ => 2 / denom (fun _ => (1 / 2 : ℝ)) θ) θ
        ∂torusMeasure {j : Axis // j ≠ i.1} T := by
  classical
  have hterm : ∀ j : {j : Axis // j ≠ i.1},
      ‖fieldGrad j.1 (fourierCorrector i K)‖ ^ 2 =
        ∫ θ, 4 * ‖cutMul (fun _ => (1 / 2 : ℝ)) K.set j θ‖ ^ 2
          ∂torusMeasure {j : Axis // j ≠ i.1} T := by
    intro j
    have heq : (∫ θ, ‖cutLp K j θ‖ ^ 2 ∂torusMeasure {j : Axis // j ≠ i.1} T) =
        ∫ θ, ‖cutMul (fun _ => (1 / 2 : ℝ)) K.set j θ‖ ^ 2
          ∂torusMeasure {j : Axis // j ≠ i.1} T := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_cutMul _ K.measurableSet' K.bound_pos K.le_denom j 2).coeFn_toLp]
        with θ hθ
      rw [cutLp, hθ]
    rw [norm_fieldGrad_fourierCorrector K j.2, mul_pow, norm_sq_torusLp, heq, integral_const_mul]
    norm_num
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← integral_finsetSum]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    by_cases hθ : θ ∈ K.set
    · have hp := lt_of_lt_of_le K.bound_pos (K.le_denom θ hθ)
      rw [Set.indicator_of_mem hθ]
      have h : ∀ j : {j : Axis // j ≠ i.1},
          4 * ‖cutMul (fun _ => (1 / 2 : ℝ)) K.set j θ‖ ^ 2 =
            2 * ((1 / 2 : ℝ) * ‖1 - fourier (T := T) 1 (θ j)‖ ^ 2) /
              (denom (fun _ => (1 / 2 : ℝ)) θ) ^ 2 := by
        intro j
        rw [cutMul, Set.indicator_of_mem hθ, norm_div, norm_mul]
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
        norm_num
        ring
      change (∑ j : {j : Axis // j ≠ i.1}, 4 * ‖cutMul (fun _ => (1 / 2 : ℝ)) K.set j θ‖ ^ 2) =
        2 / denom (fun _ => (1 / 2 : ℝ)) θ
      rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.sum_div, ← Finset.mul_sum, ← denom]
      field_simp
    · simp [cutMul, Set.indicator_of_notMem hθ]
  · intro j _
    exact ((memLp_cutMul _ K.measurableSet' K.bound_pos K.le_denom j 2).integrable_norm_pow
      (by norm_num : (2 : ℕ) ≠ 0)).const_mul 4

/-! ### The real corrector and the generator -/

/-- Real Fourier coefficients correspond to a real-valued field, almost everywhere. -/
theorem ae_im_sliceField_eq_zero (c : lp (fun _ : TorusIndex i.1 => ℂ) 2)
    (hc : ∀ k, (c k).im = 0) :
    ∀ᵐ ω ∂environmentLaw dfix, (sliceField i c ω).im = 0 := by
  let P := Complex.imCLM.compLpL 2 (environmentLaw dfix)
  have hterm : ∀ k : TorusIndex i.1, P (c k • lineLpC (sliceIndex i k)) = 0 := by
    intro k
    apply Lp.ext
    filter_upwards [Complex.imCLM.coeFn_compLpL (c k • lineLpC (sliceIndex i k)),
      Lp.coeFn_smul (c k) (lineLpC (sliceIndex i k)),
      (memLp_lineVarC (sliceIndex i k) 2).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (environmentLaw dfix)] with ω h₁ h₂ h₃ h₄
    change (P (c k • lineLpC (sliceIndex i k))) ω = _
    rw [h₁, h₂, h₄]
    change (c k * lineLpC (sliceIndex i k) ω).im = 0
    rw [lineLpC, h₃]
    simp [lineVarC, Complex.mul_im, hc k]
  have h := P.hasSum (hasSum_sliceField c)
  simp only [hterm] at h
  have hP : P (sliceField i c) = 0 := h.unique hasSum_zero
  filter_upwards [Complex.imCLM.coeFn_compLpL (sliceField i c),
    Lp.coeFn_zero ℝ 2 (environmentLaw dfix)] with ω h₁ h₂
  change P (sliceField i c) ω = _ at h₁
  rw [hP, h₂] at h₁
  exact h₁.symm

/-- For a symmetric cut-off the Fourier corrector is real. -/
theorem ae_im_fourierCorrector_eq_zero
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T)
    (hK : ∀ θ, -θ ∈ K.set ↔ θ ∈ K.set) :
    ∀ᵐ ω ∂environmentLaw dfix, (fourierCorrector i K ω).im = 0 :=
  ae_im_sliceField_eq_zero _ (inverseCutLp_coeff_im_eq_zero K hK)

/-- The low-frequency drift is real for the same symmetric cut-off. -/
theorem ae_im_lowFreqDrift_eq_zero
    {σ : {j : Axis // j ≠ i.1} → ℝ} (K : Cutoff σ T)
    (hK : ∀ θ, -θ ∈ K.set ↔ θ ∈ K.set) :
    ∀ᵐ ω ∂environmentLaw dfix, (lowFreqDrift i K ω).im = 0 := by
  rw [lowFreqDrift, multiplierField_sub, multiplierField_torusCharLp_zero]
  have h := ae_im_sliceField_eq_zero (i := i) _ (indicatorLp_coeff_im_eq_zero K hK)
  change ∀ᵐ ω ∂environmentLaw dfix, (multiplierField i (indicatorLp K) ω).im = 0 at h
  filter_upwards [Lp.coeFn_sub (lineLpC ⟨i, transverseZero i.1⟩)
      (multiplierField i (indicatorLp K)), (memLp_lineVarC ⟨i, transverseZero i.1⟩ 2).coeFn_toLp,
    h] with ω h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, Complex.sub_im, lineLpC, h₂]
  simp [lineVarC, h₃]

/-- The real part map on the space of square-integrable functions of the environment. -/
noncomputable def realPartLp : Lp ℂ 2 (environmentLaw dfix) →L[ℝ] EnvL2 dfix :=
  Complex.reCLM.compLpL 2 (environmentLaw dfix)

theorem coeFn_realPartLp (f : Lp ℂ 2 (environmentLaw dfix)) :
    realPartLp f =ᵐ[environmentLaw dfix] fun ω => (f ω).re :=
  Complex.reCLM.coeFn_compLpL f

theorem norm_realPartLp_eq (f : Lp ℂ 2 (environmentLaw dfix))
    (hf : ∀ᵐ ω ∂environmentLaw dfix, (f ω).im = 0) : ‖realPartLp f‖ = ‖f‖ := by
  have heq : ∀ᵐ ω ∂environmentLaw dfix, ‖realPartLp f ω‖ = ‖f ω‖ := by
    filter_upwards [coeFn_realPartLp f, hf] with ω h₁ h₂
    rw [h₁]
    have h : ((f ω).re : ℂ) = f ω := by
      apply Complex.ext <;> simp [h₂]
    rw [← Complex.norm_real, h]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (heq.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (heq.mono fun _ h => h.ge))

theorem realPartLp_translate (x : Lattice) (f : Lp ℂ 2 (environmentLaw dfix)) :
    realPartLp (translateLpC x f) = transLp x (realPartLp f) := by
  apply Lp.ext
  filter_upwards [coeFn_realPartLp (translateLpC x f),
    Lp.coeFn_compMeasurePreserving f (measurePreserving_translate x),
    coeFn_transLp x (realPartLp f),
    (measurePreserving_translate x).quasiMeasurePreserving.ae (coeFn_realPartLp f)]
    with ω h₁ h₂ h₃ h₄
  rw [h₁, h₃]
  rw [show translateLpC x f ω = f (translate x ω) from h₂]
  exact h₄.symm

theorem realPartLp_fieldGrad (j : Axis) (f : Lp ℂ 2 (environmentLaw dfix)) :
    realPartLp (fieldGrad j f) = transLp (unitVec j) (realPartLp f) - realPartLp f := by
  rw [fieldGrad, map_sub, realPartLp_translate]

theorem realPartLp_fieldGradStar (j : Axis) (f : Lp ℂ 2 (environmentLaw dfix)) :
    realPartLp (fieldGradStar j f) = transLp (-unitVec j) (realPartLp f) - realPartLp f := by
  rw [fieldGradStar, map_sub, realPartLp_translate]

/-- The real corrector in Section 6.3. -/
noncomputable def realFourierCorrector (i : OrientedAxis dfix)
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T) : EnvL2 dfix :=
  realPartLp (fourierCorrector i K)

theorem transLp_self_realFourierCorrector
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T) :
    transLp (unitVec i.1) (realFourierCorrector i K) = realFourierCorrector i K := by
  have h := congrArg (realPartLp (dfix := dfix)) (fieldGrad_self_fourierCorrector (i := i) K)
  rw [realPartLp_fieldGrad, map_zero, sub_eq_zero] at h
  exact h

theorem norm_sq_realFourierCorrector_integral
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T)
    (hK : ∀ θ, -θ ∈ K.set ↔ θ ∈ K.set) :
    ‖realFourierCorrector i K‖ ^ 2 =
      ∫ θ, ‖inverseCutMul K θ‖ ^ 2 ∂torusMeasure {j : Axis // j ≠ i.1} T := by
  rw [realFourierCorrector, norm_realPartLp_eq _ (ae_im_fourierCorrector_eq_zero K hK),
    norm_sq_fourierCorrector_integral]

/-- Parseval identifies the energy of the real low-frequency drift with the
probability Haar mass of the discarded frequencies. -/
theorem norm_sq_realLowFreqDrift
    {σ : {j : Axis // j ≠ i.1} → ℝ} (K : Cutoff σ T)
    (hK : ∀ θ, -θ ∈ K.set ↔ θ ∈ K.set) :
    ‖realPartLp (lowFreqDrift i K)‖ ^ 2 =
      (torusMeasure {j : Axis // j ≠ i.1} T).real K.setᶜ := by
  rw [norm_realPartLp_eq _ (ae_im_lowFreqDrift_eq_zero K hK), lowFreqDrift,
    norm_multiplierField_eq, norm_sq_torusLp]
  have heq : (fun θ => ‖(torusCharLp (T := T) (0 : TorusIndex i.1) - indicatorLp K) θ‖ ^ 2) =ᵐ[
      torusMeasure {j : Axis // j ≠ i.1} T] K.setᶜ.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [Lp.coeFn_sub (torusCharLp (T := T) (0 : TorusIndex i.1)) (indicatorLp K),
      (memLp_torusChar (T := T) (0 : TorusIndex i.1) 2).coeFn_toLp,
      (memLp_indicator_cutoff K).coeFn_toLp] with θ h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, torusCharLp] at *
    rw [h₂, indicatorLp, h₃, torusChar_zero]
    by_cases hθ : θ ∈ K.set <;> simp [hθ]
  rw [integral_congr_ae heq]
  exact integral_indicator_one K.measurableSet'.compl

theorem transLp_neg_self_realFourierCorrector
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T) :
    transLp (-unitVec i.1) (realFourierCorrector i K) = realFourierCorrector i K := by
  have h := congrArg (transLp (-unitVec i.1)) (transLp_self_realFourierCorrector K)
  rw [transLp_transLp, add_neg_cancel, transLp_zero] at h
  exact h.symm

theorem ae_im_fieldGrad_eq_zero (j : Axis) (f : Lp ℂ 2 (environmentLaw dfix))
    (hf : ∀ᵐ ω ∂environmentLaw dfix, (f ω).im = 0) :
    ∀ᵐ ω ∂environmentLaw dfix, (fieldGrad j f ω).im = 0 := by
  filter_upwards [Lp.coeFn_sub (translateLpC (unitVec j) f) f,
    Lp.coeFn_compMeasurePreserving f (measurePreserving_translate (unitVec j)),
    (measurePreserving_translate (unitVec j)).quasiMeasurePreserving.ae hf, hf]
    with ω h₁ h₂ h₃ h₄
  rw [fieldGrad, h₁, Pi.sub_apply, Complex.sub_im,
    show translateLpC (unitVec j) f ω = f (translate (unitVec j) ω) from h₂, h₃, h₄, sub_zero]

/-- The gradient energy of the real corrector is exactly the Fourier integral. -/
theorem sum_norm_sq_realFourierCorrector_grad
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T)
    (hK : ∀ θ, -θ ∈ K.set ↔ θ ∈ K.set) :
    (∑ j : {j : Axis // j ≠ i.1},
      ‖transLp (unitVec j.1) (realFourierCorrector i K) - realFourierCorrector i K‖ ^ 2) =
      ∫ θ, K.set.indicator (fun θ => 2 / denom (fun _ => (1 / 2 : ℝ)) θ) θ
        ∂torusMeasure {j : Axis // j ≠ i.1} T := by
  simp only [realFourierCorrector, ← realPartLp_fieldGrad,
    norm_realPartLp_eq _ (ae_im_fieldGrad_eq_zero _ _ (ae_im_fourierCorrector_eq_zero K hK))]
  exact sum_norm_sq_fieldGrad_fourierCorrector K

private theorem realPartLp_fieldGradStar_fieldGrad (j : Axis)
    (f : Lp ℂ 2 (environmentLaw dfix)) :
    realPartLp (fieldGradStar j (fieldGrad j f)) =
      (2 : ℝ) • realPartLp f - transLp (unitVec j) (realPartLp f) -
        transLp (-unitVec j) (realPartLp f) := by
  rw [realPartLp_fieldGradStar, realPartLp_fieldGrad, map_sub, transLp_transLp,
    add_neg_cancel, transLp_zero, two_smul]
  abel

/-- The real Fourier corrector solves the cut-off Poisson equation for the
symmetric part of the environment generator. -/
theorem laplacianLp_realFourierCorrector
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T) :
    laplacianLp (realFourierCorrector i K) =
      realPartLp (lineDrift i) - realPartLp (lowFreqDrift i K) := by
  classical
  have h := congrArg (realPartLp (dfix := dfix)) (fourierCorrector_poisson (i := i) K)
  rw [← show (1 / 2 : ℝ) •
      (∑ j : {j : Axis // j ≠ i.1}, fieldGradStar j.1 (fieldGrad j.1 (fourierCorrector i K))) =
      (1 / 2 : ℂ) • _ from by rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]; norm_num] at h
  simp only [map_smul, map_sum, realPartLp_fieldGradStar_fieldGrad, map_sub] at h
  rw [laplacianLp_apply, ← h, ← one_div]
  congr 1
  let F : Axis → EnvL2 dfix := fun j =>
    (2 : ℝ) • realFourierCorrector i K - transLp (unitVec j) (realFourierCorrector i K) -
      transLp (-unitVec j) (realFourierCorrector i K)
  change (∑ j : Axis, F j) = ∑ j : {j : Axis // j ≠ i.1}, F j.1
  rw [← Finset.sum_subtype (Finset.univ.erase i.1) (by simp) F]
  symm
  apply Finset.sum_subset (Finset.erase_subset _ _)
  intro j _ hj
  have : j = i.1 := by simpa using hj
  subst j
  simp [F, transLp_self_realFourierCorrector K, transLp_neg_self_realFourierCorrector K,
    two_smul]

/-- The field of the constant multiplier is the drift at the origin. -/
theorem ae_realPartLp_lineDrift (i : OrientedAxis dfix) :
    ∀ᵐ ω ∂environmentLaw dfix, realPartLp (lineDrift i) ω = (drift ω 0 i.1 : ℝ) := by
  filter_upwards [coeFn_realPartLp (lineDrift i),
    (memLp_lineVarC (⟨i, transverseZero i.1⟩ : LineIndex dfix) 2).coeFn_toLp] with ω h₁ h₂
  rw [h₁, lineDrift, lineLpC, h₂]
  have hz : transverse i.1 0 = transverseZero i.1 := by
    apply Subtype.ext
    funext j
    simp [transverse, transverseZero]
  simp [lineVarC, lineVar, drift, i.2, hz]

/-- In the case of one oriented axis, the antisymmetric part of the environment
generator vanishes on the real corrector. Thus this is the Poisson identity for
the full generator, not only its symmetric part. -/
theorem ae_envGenerator_realFourierCorrector
    (i : OrientedAxis 1)
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T) :
    ∀ᵐ ω ∂environmentLaw 1,
      envGenerator (realFourierCorrector i K) ω =
        -(drift ω 0 i.1 : ℝ) + realPartLp (lowFreqDrift i K) ω := by
  let u := realFourierCorrector i K
  have hp := coeFn_transLp (unitVec i.1) u
  have hm := coeFn_transLp (-unitVec i.1) u
  rw [show transLp (unitVec i.1) u = u from transLp_self_realFourierCorrector K] at hp
  rw [show transLp (-unitVec i.1) u = u from transLp_neg_self_realFourierCorrector K] at hm
  have hh := coeFn_laplacianLp u
  rw [show laplacianLp u = realPartLp (lineDrift i) - realPartLp (lowFreqDrift i K)
    from laplacianLp_realFourierCorrector K] at hh
  filter_upwards [hp, hm, hh, Lp.coeFn_sub (realPartLp (lineDrift i)) (realPartLp (lowFreqDrift i K)),
    ae_realPartLp_lineDrift i] with ω h₁ h₂ h₃ h₄ h₅
  rw [envGenerator_eq, ← h₃, h₄, Pi.sub_apply, h₅]
  have hz : ∀ j : Axis, (drift ω 0 j : ℝ) * u (translate (unitVec j) ω) -
      (drift ω 0 j : ℝ) * u (translate (-unitVec j) ω) = 0 := by
    intro j
    by_cases hj : j = i.1
    · subst j
      rw [← h₁, ← h₂, sub_self]
    · have hfree : ¬ (j : ℕ) < 1 := by
        intro h
        apply hj
        apply Fin.ext
        have hi := i.2
        omega
      simp [drift, hfree]
  change -((drift ω 0 i.1 : ℝ) - realPartLp (lowFreqDrift i K) ω) +
      (∑ j : Axis, ((drift ω 0 j : ℝ) * u (translate (unitVec j) ω) -
        (drift ω 0 j : ℝ) * u (translate (-unitVec j) ω))) / 2 = _
  simp only [hz, Finset.sum_const_zero, zero_div, add_zero]
  ring

/-! ### Moment bounds for the real fields -/

private theorem realPartLp_smul_lineLpC (z : ℂ) (k : LineIndex dfix) :
    realPartLp (z • lineLpC k) = z.re • lineLp k := by
  apply Lp.ext
  filter_upwards [coeFn_realPartLp (z • lineLpC k), Lp.coeFn_smul z (lineLpC k),
    Lp.coeFn_smul z.re (lineLp k), (memLp_lineVarC k 2).coeFn_toLp,
    (memLp_lineVar k 2).coeFn_toLp] with ω h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, Pi.smul_apply, Pi.smul_apply, lineLpC, h₄, lineLp, h₅]
  simp [lineVarC, Complex.mul_re]

/-- The real part of a slice field is the real line field with the real parts of
its coefficients on that slice, and with zero coefficients on other lines. -/
theorem realPartLp_sliceField_eq_lineField (c : lp (fun _ : TorusIndex i.1 => ℂ) 2) :
    ∃ a : lp (fun _ : LineIndex dfix => ℝ) 2,
      realPartLp (sliceField i c) = lineField dfix a := by
  classical
  let a : LineIndex dfix → ℝ := Function.extend (sliceIndex i) (fun k => (c k).re) 0
  have hmem : ∀ k : TorusIndex i.1, a (sliceIndex i k) = (c k).re :=
    (injective_sliceIndex i).extend_apply _ _
  have hout : ∀ k ∉ Set.range (sliceIndex i), a k = 0 := by
    intro k hk
    exact Function.extend_apply' _ _ _ hk
  have ha : Memℓp a 2 := by
    apply memℓp_gen
    apply ((injective_sliceIndex i).summable_iff
      (f := fun k => ‖a k‖ ^ (2 : ℝ≥0∞).toReal) (fun k hk => by
        rw [hout k hk]; norm_num)).1
    change Summable (fun k : TorusIndex i.1 => ‖a (sliceIndex i k)‖ ^ (2 : ℝ≥0∞).toReal)
    simp only [hmem]
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ ((lp.memℓp c).summable (by norm_num))
    intro k
    have hnorm : ‖(c k).re‖ ≤ ‖c k‖ := by
      simpa only [Real.norm_eq_abs] using (Complex.abs_re_le_norm (c k))
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm (by positivity)
  let b : lp (fun _ : LineIndex dfix => ℝ) 2 := ⟨a, ha⟩
  refine ⟨b, ?_⟩
  have h := realPartLp.hasSum (hasSum_sliceField c)
  simp only [realPartLp_smul_lineLpC] at h
  have hs : HasSum (fun k : LineIndex dfix => b k • lineLp k) (realPartLp (sliceField i c)) := by
    apply ((injective_sliceIndex i).hasSum_iff (fun k hk => by
      change a k • lineLp k = 0
      rw [hout k hk, zero_smul])).1
    change HasSum (fun k : TorusIndex i.1 => a (sliceIndex i k) • lineLp (sliceIndex i k)) _
    simpa only [hmem] using h
  have hb := (orthonormal_lineLp (dfix := dfix)).orthogonalFamily.hasSum_linearIsometry b
  exact hs.unique (by simpa only [lineField, LinearIsometry.toSpanSingleton_apply] using hb)

/-- The real part of any multiplier field is sub-Gaussian with its variance as
the sub-Gaussian parameter. -/
theorem hasSubgaussianMGF_realPartLp_multiplierField
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    HasSubgaussianMGF (realPartLp (multiplierField i m))
      (‖realPartLp (multiplierField i m)‖₊ ^ 2) (environmentLaw dfix) := by
  obtain ⟨a, ha⟩ := realPartLp_sliceField_eq_lineField (torusCoeff m)
  rw [multiplierField, ha, (lineField dfix).nnnorm_map]
  exact hasSubgaussianMGF_lineField a

/-- The absolute moments of a real multiplier field are bounded by the
corresponding powers of its standard deviation. -/
theorem integral_abs_realPartLp_multiplierField_pow_le
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) {k : ℕ} (hk : k ≠ 0) :
    ∫ ω, |realPartLp (multiplierField i m) ω| ^ k ∂environmentLaw dfix ≤
      2 * Real.exp (1 / 2) * (k ! : ℝ) * ‖realPartLp (multiplierField i m)‖ ^ k := by
  obtain ⟨a, ha⟩ := realPartLp_sliceField_eq_lineField (torusCoeff m)
  rw [multiplierField, ha, (lineField dfix).norm_map]
  by_cases hz : a = 0
  · rw [hz, map_zero, norm_zero, zero_pow hk, mul_zero]
    have he : (∫ ω, |(0 : EnvL2 dfix) ω| ^ k ∂environmentLaw dfix) = 0 := by
      calc
        _ = ∫ ω : Environment dfix, (0 : ℝ) ∂environmentLaw dfix := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_zero ℝ 2 (environmentLaw dfix)] with ω hω
          simp [zero_pow hk]
        _ = 0 := integral_zero _ _
    rw [he]
  · exact integral_abs_lineField_pow_le hz k

/-- The fourth moment of each transverse gradient is bounded by a universal
constant times the square of its energy, as required in (onevar). -/
theorem integral_pow_four_realFourierCorrector_grad
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T)
    {j : Axis} (hj : j ≠ i.1) :
    ∫ ω, |(transLp (unitVec j) (realFourierCorrector i K) - realFourierCorrector i K) ω| ^ 4
      ∂environmentLaw dfix ≤
      48 * Real.exp (1 / 2) *
        ‖transLp (unitVec j) (realFourierCorrector i K) - realFourierCorrector i K‖ ^ 4 := by
  rw [realFourierCorrector, ← realPartLp_fieldGrad, fourierCorrector,
    fieldGrad_multiplierField, transversePart_unitVec_of_ne hj]
  have h := integral_abs_realPartLp_multiplierField_pow_le
    (i := i) (charMul (Pi.single (⟨j, hj⟩ : {l : Axis // l ≠ i.1}) 1) (inverseCutLp K) -
      inverseCutLp K) (by decide : (4 : ℕ) ≠ 0)
  norm_num [Nat.factorial] at h
  convert h using 1; ring

/-- The fourth moment of the transverse gradient is bounded by the square of
the total gradient energy, with a universal constant. -/
theorem integral_fourth_realFourierCorrector_grad
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T) :
    ∫ ω, (∑ j : {j : Axis // j ≠ i.1},
      |(transLp (unitVec j.1) (realFourierCorrector i K) - realFourierCorrector i K) ω| ^ 2) ^ 2
      ∂environmentLaw dfix ≤
      96 * Real.exp (1 / 2) *
        (∑ j : {j : Axis // j ≠ i.1},
          ‖transLp (unitVec j.1) (realFourierCorrector i K) - realFourierCorrector i K‖ ^ 2) ^ 2 := by
  classical
  let J := {j : Axis // j ≠ i.1}
  let g : J → EnvL2 dfix := fun j =>
    transLp (unitVec j.1) (realFourierCorrector i K) - realFourierCorrector i K
  have hcard : Fintype.card J = 2 := by
    change Fintype.card {j : Axis // ¬ j = i.1} = 2
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    decide
  have hint : ∀ j : J, Integrable (fun ω => |g j ω| ^ 4) (environmentLaw dfix) := by
    intro j
    have h : MemLp (g j) 4 (environmentLaw dfix) := by
      change MemLp (transLp (unitVec j.1) (realFourierCorrector i K) - realFourierCorrector i K) 4 _
      rw [realFourierCorrector, ← realPartLp_fieldGrad, fourierCorrector,
        fieldGrad_multiplierField, transversePart_unitVec_of_ne j.2]
      exact (hasSubgaussianMGF_realPartLp_multiplierField _).memLp 4
    simpa only [Real.norm_eq_abs] using h.integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)
  change (∫ ω, (∑ j : J, |g j ω| ^ 2) ^ 2 ∂environmentLaw dfix) ≤
    96 * Real.exp (1 / 2) * (∑ j : J, ‖g j‖ ^ 2) ^ 2
  calc
    _ ≤ ∫ ω, 2 * (∑ j : J, |g j ω| ^ 4) ∂environmentLaw dfix := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        ((integrable_finsetSum _ fun j _ => hint j).const_mul 2)
      exact Filter.Eventually.of_forall fun ω => by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J)
          (fun _ => (1 : ℝ)) (fun j => |g j ω| ^ 2)
        have h4 : ∀ j : J, |g j ω| ^ 4 = (|g j ω| ^ 2) ^ 2 := by
          intro j
          ring
        simp_rw [h4]
        simpa [hcard] using h
    _ = 2 * ∑ j : J, ∫ ω, |g j ω| ^ 4 ∂environmentLaw dfix := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => hint j)]
    _ ≤ 2 * ∑ j : J, (48 * Real.exp (1 / 2) * ‖g j‖ ^ 4) := by
      gcongr
      exact integral_pow_four_realFourierCorrector_grad K j.2
    _ = 96 * Real.exp (1 / 2) * ∑ j : J, ‖g j‖ ^ 4 := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := by
      gcongr
      have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset J))
        (f := fun j => ‖g j‖ ^ 2) (fun _ _ => sq_nonneg _)
      simpa only [← pow_mul, Nat.reduceMul] using h

end OrientedLines
