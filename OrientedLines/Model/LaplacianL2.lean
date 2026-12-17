module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.L2Space
public import OrientedLines.Model.EnvironmentProcess

/-!
# The operator `H` on `L²(ℙ)` and its resolvent

Section 6.1 of the manuscript estimates additive functionals of the environment process
through the resolvent `(T^{-1} + H)^{-1}` of the display `(maxadd)`, where `H = ½∇^*∇` is the
symmetric part of the generator. This file builds `H` and that resolvent on `L²(ℙ)`.

* `OrientedLines.transLp`: the translation `τ_x` as a linear isometry of `L²(ℙ)`, from the
  invariance of `ℙ`. It composes as `τ_y ∘ τ_x = τ_{x+y}`
  (`OrientedLines.transLp_transLp`), is invertible, and `τ_x` and `τ_{-x}` are adjoint
  (`OrientedLines.inner_transLp`).
* `OrientedLines.laplacianLp`: `H` as a continuous linear operator, built from the
  translations alone. It agrees almost everywhere with the pointwise
  `OrientedLines.laplacian` (`OrientedLines.coeFn_laplacianLp`), is self-adjoint
  (`OrientedLines.inner_laplacianLp`), and satisfies the Dirichlet identity
  `⟨f, Hf⟩ = ½ ∑_i ‖∇_i f‖²` (`OrientedLines.inner_laplacianLp_self`), so it is non-negative.
* `OrientedLines.shiftedLaplacianEquiv`: for `λ > 0` the operator `λ + H` is a continuous
  linear equivalence of `L²(ℙ)`, with `‖(λ + H)^{-1} f‖ ≤ λ^{-1} ‖f‖`
  (`OrientedLines.norm_shiftedLaplacianEquiv_symm_le`).

The invertibility is proved by hand rather than through Lax-Milgram: `λ ‖f‖ ≤ ‖(λ + H) f‖`
makes the operator antilipschitz, hence injective with closed range, and self-adjointness
makes the orthogonal complement of that range trivial.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace OrientedLines

noncomputable section

variable {dfix : ℕ} {lam : ℝ}

/-- `L²` of the law of the environment -/
noncomputable abbrev EnvL2 (dfix : ℕ) := Lp ℝ 2 (environmentLaw dfix)

/-- the translation `τ_x` as a linear isometry of `L²(ℙ)` -/
noncomputable def transLp (x : Lattice) : EnvL2 dfix →ₗᵢ[ℝ] EnvL2 dfix :=
  Lp.compMeasurePreservingₗᵢ ℝ (translate x) (measurePreserving_translate x)

theorem coeFn_transLp (x : Lattice) (f : EnvL2 dfix) :
    transLp x f =ᵐ[environmentLaw dfix] fun ω => f (translate x ω) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_translate x)

@[simp] theorem transLp_zero (f : EnvL2 dfix) : transLp 0 f = f := by
  refine Lp.ext_iff.2 ?_
  refine (coeFn_transLp 0 f).trans ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  show (f : Environment dfix → ℝ) (translate 0 ω) = (f : Environment dfix → ℝ) ω
  rw [translate_zero]

theorem transLp_transLp (x y : Lattice) (f : EnvL2 dfix) :
    transLp y (transLp x f) = transLp (x + y) f := by
  refine Lp.ext_iff.2 ?_
  have h1 := coeFn_transLp y (transLp x f)
  have h2 : (fun ω : Environment dfix => (transLp x f : Environment dfix → ℝ) (translate y ω))
      =ᵐ[environmentLaw dfix]
      fun ω => (f : Environment dfix → ℝ) (translate x (translate y ω)) :=
    (measurePreserving_translate y).quasiMeasurePreserving.ae (coeFn_transLp x f)
  have h3 := coeFn_transLp (x + y) f
  refine h1.trans (h2.trans (Filter.EventuallyEq.trans ?_ h3.symm))
  refine Filter.Eventually.of_forall fun ω => ?_
  show (f : Environment dfix → ℝ) (translate x (translate y ω))
      = (f : Environment dfix → ℝ) (translate (x + y) ω)
  rw [translate_translate]

theorem transLp_neg_transLp (x : Lattice) (f : EnvL2 dfix) :
    transLp x (transLp (-x) f) = f := by
  rw [transLp_transLp]
  simp

/-- `τ_x` and `τ_{-x}` are adjoint on `L²(ℙ)` -/
theorem inner_transLp (x : Lattice) (f g : EnvL2 dfix) :
    ⟪transLp x f, g⟫ = ⟪f, transLp (-x) g⟫ := by
  conv_lhs => rw [← transLp_neg_transLp x g]
  exact (transLp x).inner_map_map f (transLp (-x) g)

/-- the translation as a continuous linear map of `L²(ℙ)` -/
noncomputable def transCLM (x : Lattice) : EnvL2 dfix →L[ℝ] EnvL2 dfix :=
  (transLp x).toContinuousLinearMap

@[simp] theorem transCLM_apply (x : Lattice) (f : EnvL2 dfix) :
    transCLM x f = transLp x f := rfl

/-- the operator `H = ½∇^*∇` of the manuscript, on `L²(ℙ)` -/
noncomputable def laplacianLp : EnvL2 dfix →L[ℝ] EnvL2 dfix :=
  (2 : ℝ)⁻¹ • ∑ i : Axis, ((2 : ℝ) • ContinuousLinearMap.id ℝ (EnvL2 dfix)
    - transCLM (unitVec i) - transCLM (-unitVec i))

theorem laplacianLp_apply (f : EnvL2 dfix) :
    laplacianLp f = (2 : ℝ)⁻¹ •
      ∑ i : Axis, ((2 : ℝ) • f - transLp (unitVec i) f - transLp (-unitVec i) f) := by
  unfold laplacianLp
  simp only [smul_apply, _root_.sum_apply, sub_apply,
    ContinuousLinearMap.id_apply, transCLM_apply]

theorem coeFn_finsetSum {ι : Type*} (s : Finset ι) (F : ι → EnvL2 dfix) :
    (∑ i ∈ s, F i : EnvL2 dfix) =ᵐ[environmentLaw dfix]
      fun ω => ∑ i ∈ s, (F i : Environment dfix → ℝ) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact (Lp.coeFn_zero ℝ 2 (environmentLaw dfix)).trans
        (Filter.EventuallyEq.rfl)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with ω h1 h2
      rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

theorem coeFn_laplacianLp (f : EnvL2 dfix) :
    laplacianLp f =ᵐ[environmentLaw dfix]
      fun ω => laplacian (fun ω => (f : Environment dfix → ℝ) ω) ω := by
  have hsum : ∀ i : Axis,
      ((2 : ℝ) • f - transLp (unitVec i) f - transLp (-unitVec i) f : EnvL2 dfix)
        =ᵐ[environmentLaw dfix]
        fun ω => 2 * (f : Environment dfix → ℝ) ω
          - (f : Environment dfix → ℝ) (translate (unitVec i) ω)
          - (f : Environment dfix → ℝ) (translate (-unitVec i) ω) := by
    intro i
    refine ((Lp.coeFn_sub _ _).trans ?_)
    filter_upwards [Lp.coeFn_sub ((2 : ℝ) • f) (transLp (unitVec i) f),
      Lp.coeFn_smul (2 : ℝ) f, coeFn_transLp (unitVec i) f,
      coeFn_transLp (-unitVec i) f] with ω h1 h2 h3 h4
    simp only [Pi.sub_apply, h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul]
  rw [laplacianLp_apply]
  filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹
      (∑ i : Axis, ((2 : ℝ) • f - transLp (unitVec i) f - transLp (-unitVec i) f)),
    coeFn_finsetSum Finset.univ (fun i : Axis => ((2 : ℝ) • f - transLp (unitVec i) f
      - transLp (-unitVec i) f)),
    ae_all_iff.2 hsum] with ω h1 h2 h3
  rw [h1, Pi.smul_apply, h2]
  unfold laplacian
  rw [smul_eq_mul, Finset.sum_congr rfl (fun i _ => h3 i)]
  ring

theorem inner_laplacianLp_self (f : EnvL2 dfix) :
    ⟪f, laplacianLp f⟫ = (∑ i : Axis, ‖transLp (unitVec i) f - f‖ ^ 2) / 2 := by
  rw [laplacianLp_apply, real_inner_smul_right, inner_sum]
  have hterm : ∀ i : Axis,
      ⟪f, (2 : ℝ) • f - transLp (unitVec i) f - transLp (-unitVec i) f⟫
        = ‖transLp (unitVec i) f - f‖ ^ 2 := by
    intro i
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right]
    have hsym : ⟪f, transLp (-unitVec i) f⟫ = ⟪f, transLp (unitVec i) f⟫ := by
      rw [← inner_transLp (unitVec i) f f, real_inner_comm]
    rw [hsym, norm_sub_sq_real, (transLp (unitVec i)).norm_map,
      real_inner_comm (transLp (unitVec i) f) f, real_inner_self_eq_norm_sq]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  ring

theorem inner_laplacianLp_self_nonneg (f : EnvL2 dfix) : 0 ≤ ⟪f, laplacianLp f⟫ := by
  rw [inner_laplacianLp_self]
  exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)

/-- `H` is self-adjoint on `L²(ℙ)` -/
theorem inner_laplacianLp (f g : EnvL2 dfix) :
    ⟪laplacianLp f, g⟫ = ⟪f, laplacianLp g⟫ := by
  rw [laplacianLp_apply, laplacianLp_apply, real_inner_smul_left, real_inner_smul_right,
    sum_inner, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left,
    inner_sub_right, inner_sub_right, real_inner_smul_right]
  have h1 : ⟪transLp (unitVec i) f, g⟫ = ⟪f, transLp (-unitVec i) g⟫ :=
    inner_transLp (unitVec i) f g
  have h2 : ⟪transLp (-unitVec i) f, g⟫ = ⟪f, transLp (unitVec i) g⟫ := by
    rw [inner_transLp (-unitVec i) f g]
    simp
  rw [h1, h2]
  ring

/-- the operator `λ + H` -/
noncomputable def shiftedLaplacian (lam : ℝ) : EnvL2 dfix →L[ℝ] EnvL2 dfix :=
  lam • ContinuousLinearMap.id ℝ (EnvL2 dfix) + laplacianLp

@[simp] theorem shiftedLaplacian_apply (lam : ℝ) (f : EnvL2 dfix) :
    shiftedLaplacian lam f = lam • f + laplacianLp f := rfl

theorem inner_shiftedLaplacian_self_ge (f : EnvL2 dfix) :
    lam * ‖f‖ ^ 2 ≤ ⟪f, shiftedLaplacian lam f⟫ := by
  rw [shiftedLaplacian_apply, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  linarith [inner_laplacianLp_self_nonneg f]

theorem norm_le_norm_shiftedLaplacian (f : EnvL2 dfix) :
    lam * ‖f‖ ≤ ‖shiftedLaplacian lam f‖ := by
  rcases eq_or_lt_of_le (norm_nonneg f) with h | h
  · have hf : ‖f‖ = 0 := h.symm
    rw [hf, mul_zero]
    exact norm_nonneg _
  · have h1 := inner_shiftedLaplacian_self_ge (lam := lam) f
    have h2 := real_inner_le_norm f (shiftedLaplacian lam f)
    have h3 : lam * ‖f‖ * ‖f‖ ≤ ‖shiftedLaplacian lam f‖ * ‖f‖ := by nlinarith
    exact le_of_mul_le_mul_right h3 h

theorem antilipschitz_shiftedLaplacian (hlam : 0 < lam) :
    AntilipschitzWith ⟨lam⁻¹, le_of_lt (inv_pos.2 hlam)⟩
      (shiftedLaplacian (dfix := dfix) lam) := by
  refine AddMonoidHomClass.antilipschitz_of_bound _ fun f => ?_
  have h := norm_le_norm_shiftedLaplacian (lam := lam) f
  show ‖f‖ ≤ lam⁻¹ * ‖shiftedLaplacian lam f‖
  rw [inv_mul_eq_div, le_div_iff₀ hlam]
  linarith

theorem ker_shiftedLaplacian (hlam : 0 < lam) :
    LinearMap.ker (shiftedLaplacian (dfix := dfix) lam : EnvL2 dfix →ₗ[ℝ] EnvL2 dfix) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro f hf
  have h := norm_le_norm_shiftedLaplacian (lam := lam) f
  rw [show shiftedLaplacian (dfix := dfix) lam f = 0 from hf, norm_zero] at h
  have : ‖f‖ ≤ 0 := by nlinarith [norm_nonneg f]
  exact norm_le_zero_iff.1 this

theorem isClosed_range_shiftedLaplacian (hlam : 0 < lam) :
    IsClosed (Set.range (shiftedLaplacian (dfix := dfix) lam)) :=
  (antilipschitz_shiftedLaplacian hlam).isClosed_range
    (shiftedLaplacian (dfix := dfix) lam).lipschitz.uniformContinuous

theorem range_shiftedLaplacian (hlam : 0 < lam) :
    LinearMap.range (shiftedLaplacian (dfix := dfix) lam : EnvL2 dfix →ₗ[ℝ] EnvL2 dfix) = ⊤ := by
  have hclosed : IsClosed
      ((LinearMap.range (shiftedLaplacian (dfix := dfix) lam : EnvL2 dfix →ₗ[ℝ] EnvL2 dfix))
        : Set (EnvL2 dfix)) := by
    rw [LinearMap.coe_range]
    exact isClosed_range_shiftedLaplacian hlam
  have : CompleteSpace
      (LinearMap.range (shiftedLaplacian (dfix := dfix) lam : EnvL2 dfix →ₗ[ℝ] EnvL2 dfix)) :=
    hclosed.completeSpace_coe
  refine Submodule.orthogonal_eq_bot_iff.1 ?_
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hmem := hg (shiftedLaplacian lam g) ⟨g, rfl⟩
  have h1 := inner_shiftedLaplacian_self_ge (lam := lam) g
  rw [real_inner_comm] at hmem
  rw [hmem] at h1
  have : ‖g‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖g‖]
  have : ‖g‖ = 0 := by nlinarith [norm_nonneg g, sq_nonneg ‖g‖]
  exact norm_le_zero_iff.1 (le_of_eq this)

/-- **the resolvent `(λ + H)^{-1}` for `λ > 0`** -/
noncomputable def shiftedLaplacianEquiv (hlam : 0 < lam) :
    EnvL2 dfix ≃L[ℝ] EnvL2 dfix :=
  ContinuousLinearEquiv.ofBijective (shiftedLaplacian lam) (ker_shiftedLaplacian hlam)
    (range_shiftedLaplacian hlam)

@[simp] theorem shiftedLaplacianEquiv_apply (hlam : 0 < lam) (f : EnvL2 dfix) :
    shiftedLaplacianEquiv (dfix := dfix) hlam f = shiftedLaplacian lam f := rfl

theorem norm_shiftedLaplacianEquiv_symm_le (hlam : 0 < lam) (f : EnvL2 dfix) :
    ‖(shiftedLaplacianEquiv (dfix := dfix) hlam).symm f‖ ≤ lam⁻¹ * ‖f‖ := by
  have h := norm_le_norm_shiftedLaplacian (lam := lam)
    ((shiftedLaplacianEquiv (dfix := dfix) hlam).symm f)
  rw [← shiftedLaplacianEquiv_apply hlam, ContinuousLinearEquiv.apply_symm_apply] at h
  rw [inv_mul_eq_div, le_div_iff₀ hlam]
  linarith

/-- the discrete gradient is bounded by twice the norm on `L²(ℙ)` -/
theorem norm_sub_transLp_le (i : Axis) (f : EnvL2 dfix) :
    ‖transLp (unitVec i) f - f‖ ≤ 2 * ‖f‖ := by
  calc ‖transLp (unitVec i) f - f‖ ≤ ‖transLp (unitVec i) f‖ + ‖f‖ := norm_sub_le _ _
    _ = 2 * ‖f‖ := by rw [(transLp (unitVec i)).norm_map]; ring

/-- `H ≤ 6` on `L²(ℙ)` -/
theorem inner_laplacianLp_self_le (f : EnvL2 dfix) :
    ⟪f, laplacianLp f⟫ ≤ 6 * ‖f‖ ^ 2 := by
  rw [inner_laplacianLp_self]
  have hterm : ∀ i : Axis, ‖transLp (unitVec i) f - f‖ ^ 2 ≤ 4 * ‖f‖ ^ 2 := by
    intro i
    have h := norm_sub_transLp_le i f
    nlinarith [norm_nonneg (transLp (unitVec i) f - f), norm_nonneg f]
  have hsum : (∑ i : Axis, ‖transLp (unitVec i) f - f‖ ^ 2) ≤ ∑ _i : Axis, 4 * ‖f‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => hterm i
  have hcard : (∑ _i : Axis, 4 * ‖f‖ ^ 2) = 12 * ‖f‖ ^ 2 := by
    rw [Finset.sum_const]
    simp [Axis]
    ring
  rw [hcard] at hsum
  linarith


/-! ### The resolvent estimates of `(maxadd)` -/

/-- the resolvent `(λ + H)^{-1}` -/
noncomputable def resolvent (hlam : 0 < lam) (f : EnvL2 dfix) : EnvL2 dfix :=
  (shiftedLaplacianEquiv (dfix := dfix) hlam).symm f

@[simp] theorem shiftedLaplacian_resolvent (hlam : 0 < lam) (f : EnvL2 dfix) :
    shiftedLaplacian lam (resolvent hlam f) = f :=
  (shiftedLaplacianEquiv (dfix := dfix) hlam).apply_symm_apply f

/-- the decomposition `⟨f, h⟩ = λ‖h‖² + ⟨h, Hh⟩` of the manuscript's resolvent estimate -/
theorem inner_resolvent (hlam : 0 < lam) (f : EnvL2 dfix) :
    ⟪f, resolvent hlam f⟫
      = lam * ‖resolvent hlam f‖ ^ 2 + ⟪resolvent hlam f, laplacianLp (resolvent hlam f)⟫ := by
  set h := resolvent hlam f with hh
  have hf : shiftedLaplacian lam h = f := shiftedLaplacian_resolvent hlam f
  conv_lhs => rw [← hf]
  rw [shiftedLaplacian_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm (laplacianLp h)]

theorem inner_resolvent_nonneg (hlam : 0 < lam) (f : EnvL2 dfix) :
    0 ≤ ⟪f, resolvent hlam f⟫ := by
  rw [inner_resolvent hlam f]
  have h1 : 0 ≤ lam * ‖resolvent hlam f‖ ^ 2 := by positivity
  linarith [inner_laplacianLp_self_nonneg (resolvent hlam f)]

/-- `‖h‖² ≤ λ^{-1} ⟨f, h⟩` -/
theorem norm_sq_resolvent_le (hlam : 0 < lam) (f : EnvL2 dfix) :
    ‖resolvent hlam f‖ ^ 2 ≤ lam⁻¹ * ⟪f, resolvent hlam f⟫ := by
  rw [inner_resolvent hlam f, mul_add, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hlam), one_mul]
  have h := inner_laplacianLp_self_nonneg (resolvent hlam f)
  have : 0 ≤ lam⁻¹ * ⟪resolvent hlam f, laplacianLp (resolvent hlam f)⟫ := by
    exact mul_nonneg (le_of_lt (inv_pos.2 hlam)) h
  linarith

/-- `⟨h, Hh⟩ ≤ ⟨f, h⟩`, so the Dirichlet energy of the resolvent is controlled -/
theorem inner_laplacianLp_resolvent_le (hlam : 0 < lam) (f : EnvL2 dfix) :
    ⟪resolvent hlam f, laplacianLp (resolvent hlam f)⟫ ≤ ⟪f, resolvent hlam f⟫ := by
  rw [inner_resolvent hlam f]
  have : 0 ≤ lam * ‖resolvent hlam f‖ ^ 2 := by positivity
  linarith

/-- `⟨f, h⟩ ≤ λ^{-1}‖f‖²` -/
theorem inner_resolvent_le (hlam : 0 < lam) (f : EnvL2 dfix) :
    ⟪f, resolvent hlam f⟫ ≤ lam⁻¹ * ‖f‖ ^ 2 := by
  have h1 : ⟪f, resolvent hlam f⟫ ≤ ‖f‖ * ‖resolvent hlam f‖ := real_inner_le_norm _ _
  have h2 : ‖resolvent hlam f‖ ≤ lam⁻¹ * ‖f‖ :=
    norm_shiftedLaplacianEquiv_symm_le hlam f
  have h3 : ‖f‖ * ‖resolvent hlam f‖ ≤ ‖f‖ * (lam⁻¹ * ‖f‖) :=
    mul_le_mul_of_nonneg_left h2 (norm_nonneg f)
  calc ⟪f, resolvent hlam f⟫ ≤ ‖f‖ * ‖resolvent hlam f‖ := h1
    _ ≤ ‖f‖ * (lam⁻¹ * ‖f‖) := h3
    _ = lam⁻¹ * ‖f‖ ^ 2 := by ring

/-- the resolvent is self-adjoint -/
theorem inner_resolvent_comm (hlam : 0 < lam) (f g : EnvL2 dfix) :
    ⟪resolvent hlam f, g⟫ = ⟪f, resolvent hlam g⟫ := by
  have hf : shiftedLaplacian lam (resolvent hlam f) = f := shiftedLaplacian_resolvent hlam f
  have hg : shiftedLaplacian lam (resolvent hlam g) = g := shiftedLaplacian_resolvent hlam g
  conv_lhs => rw [← hg]
  conv_rhs => rw [← hf]
  rw [shiftedLaplacian_apply, shiftedLaplacian_apply, inner_add_right, inner_add_left,
    real_inner_smul_right, real_inner_smul_left, inner_laplacianLp]

end

end OrientedLines
