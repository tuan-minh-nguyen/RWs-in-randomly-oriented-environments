module

public import OrientedLines.Model.FacePotential
public import OrientedLines.Model.MultiplierCoefficients
public import OrientedLines.Model.StreamCoefficients
/-!
# Stationary face potentials on transverse Fourier bands

We assemble the inverses on the transverse tori in the orthogonal sum of the
line-variable spaces. Taking real parts, we obtain the stationary antisymmetric
face potential and the squared-norm estimate (bdry.plaquette) in Section 4.1.
-/

@[expose] public section

namespace OrientedLines
open MeasureTheory Filter Finset Analysis AddCircle
open scoped ENNReal NNReal RealInnerProductSpace
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}
local notation "H" => Lp ℂ 2 (environmentLaw dfix)
noncomputable abbrev TransverseLp (i : OrientedAxis dfix) := Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi))
local notation "M" => TransverseLp

theorem inner_multiplierField_of_ne (i j : OrientedAxis dfix) (hij : i ≠ j)
    (m : M i) (n : M j) :
    inner ℂ (multiplierField i m) (multiplierField j n) = 0 := by
  classical
  have hv (k : TorusIndex i.1) :
      inner ℂ (lineLpC (sliceIndex i k)) (multiplierField j n) = 0 := by
    have hs := (innerSL ℂ (lineLpC (sliceIndex i k))).hasSum (hasSum_multiplierField (i := j) n)
    have hkl (l : TorusIndex j.1) : sliceIndex i k ≠ sliceIndex j l := by
      intro h
      exact hij (congrArg Sigma.fst h)
    simp only [innerSL_apply_apply,inner_smul_right,inner_lineLpC,if_neg (hkl _),mul_zero] at hs
    exact hs.unique hasSum_zero
  have hs := (innerSL ℂ (multiplierField j n)).hasSum (hasSum_multiplierField (i := i) m)
  have hv' (k : TorusIndex i.1) :
      inner ℂ (multiplierField j n) (lineLpC (sliceIndex i k))=0 := by
    rw [← inner_conj_symm, hv k, map_zero]
  simp only [innerSL_apply_apply,inner_smul_right,hv',mul_zero] at hs
  rw [← inner_conj_symm, hs.unique hasSum_zero, map_zero]

theorem norm_sq_sum_multiplierField (m : ∀ i : OrientedAxis dfix, M i) :
    ‖∑ i, multiplierField i (m i)‖^2 = ∑ i, ‖m i‖^2 := by
  classical
  let v := fun i => multiplierField i (m i)
  have hI : inner ℂ (∑ i,v i) (∑ i,v i) = ∑ i, inner ℂ (v i) (v i) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · intro j _ hji
      exact inner_multiplierField_of_ne i j (Ne.symm hji) (m i) (m j)
    · simp
  have hre := congrArg Complex.reCLM hI
  simp only [map_sum,Complex.reCLM_apply] at hre
  calc
    _ = (inner ℂ (∑ i,v i) (∑ i,v i)).re := norm_sq_eq_re_inner (𝕜:=ℂ) _
    _ = ∑ i, (inner ℂ (v i) (v i)).re := hre
    _ = _ := Finset.sum_congr rfl fun i _ => (norm_sq_eq_re_inner (𝕜:=ℂ) (v i)).symm.trans (by simp [v,norm_multiplierField_eq])

theorem sum_multiplierField_eq_zero_iff (m : ∀ i : OrientedAxis dfix, M i) :
    (∑ i, multiplierField i (m i)) = 0 ↔ ∀ i, m i = 0 := by
  constructor
  · intro h i
    have hnorm := norm_sq_sum_multiplierField m
    rw [h,norm_zero,zero_pow (by decide : 2≠0)] at hnorm
    have hle := Finset.single_le_sum (f := fun i => ‖m i‖^2)
      (fun i _ => sq_nonneg ‖m i‖) (mem_univ i)
    rw [← hnorm] at hle
    exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))
  · intro h
    simp [h,multiplierField]

theorem fieldGrad_sum {J : Type*} (s : Finset J) (j : Axis) (v : J → H) :
    fieldGrad j (∑ k ∈ s,v k) = ∑ k ∈ s,fieldGrad j (v k) := by
  simp only [fieldGrad,map_sum,Finset.sum_sub_distrib]

theorem fieldGradStar_sum {J : Type*} (s : Finset J) (j : Axis) (v : J → H) :
    fieldGradStar j (∑ k ∈ s,v k) = ∑ k ∈ s,fieldGradStar j (v k) := by
  simp only [fieldGradStar,map_sum,Finset.sum_sub_distrib]

theorem fieldGradStar_sum_multiplierField (j : Axis)
    (m : ∀ i : OrientedAxis dfix, M i) :
    fieldGradStar j (∑ i, multiplierField i (m i)) =
      ∑ i, multiplierField i (charMul (transversePart i.1 (-unitVec j)) (m i) - m i) := by
  rw [fieldGradStar_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fieldGradStar, translateLpC_multiplierField, multiplierField_sub]

theorem sum_fieldGradStar_sum_multiplierField (m : Axis → ∀ i : OrientedAxis dfix, M i) :
    (∑ j, fieldGradStar j (∑ i, multiplierField i (m j i))) =
      ∑ i, multiplierField i (∑ j, (charMul (transversePart i.1 (-unitVec j)) (m j i) - m j i)) := by
  simp_rw [fieldGradStar_sum_multiplierField]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [multiplierField_sum]

theorem sum_fieldGradStar_multiplierField_per_axis (m : Axis → ∀ i : OrientedAxis dfix, M i)
    (hdiv : (∑ j,fieldGradStar j (∑ i,multiplierField i (m j i)))=0) (i : OrientedAxis dfix) :
    (∑ j : {j : Axis // j≠i.1}, (charMul (-(Pi.single j 1)) (m j.1 i) - m j.1 i)) = 0 := by
  rw [sum_fieldGradStar_sum_multiplierField,sum_multiplierField_eq_zero_iff] at hdiv
  have hi := hdiv i
  have hh : (∑ j : Axis, (charMul (transversePart i.1 (-unitVec j)) (m j i)-m j i)) =
      ∑ j : {j : Axis // j≠i.1}, (charMul (-(Pi.single j 1)) (m j.1 i)-m j.1 i) := by
    classical
    let F := fun j : Axis => charMul (transversePart i.1 (-unitVec j)) (m j i)-m j i
    change (∑ j : Axis,F j) = _
    have hzero : F i.1=0 := by simp [F,transversePart_neg,transversePart_unitVec_self]
    rw [← Finset.sum_erase_add _ _ (mem_univ i.1),hzero,add_zero]
    calc
      _ = ∑ j : {j : Axis // j≠i.1}, F j.1 := (Finset.sum_subtype (univ.erase i.1) (p:=fun j : Axis => j≠i.1) (by simp) F)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [F,transversePart_neg,transversePart_unitVec_of_ne j.2]
  rw [← hh]
  exact hi

theorem sum_axis_eq_transverse_of_zero {E : Type*} [AddCommMonoid E] (i : Axis)
    (F : Axis → E) (h : F i=0) :
    (∑ j : Axis,F j) = ∑ j : {j : Axis // j≠i},F j.1 := by
  classical
  rw [← Finset.sum_erase_add _ _ (mem_univ i),h,add_zero]
  exact Finset.sum_subtype (univ.erase i) (p:=fun j : Axis => j≠i) (by simp) F

theorem sum_charMul_adjGrad_eq_transverse (i : OrientedAxis dfix) (m : Axis → M i) :
    (∑ j : Axis, (charMul (transversePart i.1 (-unitVec j)) (m j)-m j)) =
      ∑ j : {j : Axis // j≠i.1}, (charMul (-(Pi.single j 1)) (m j.1)-m j.1) := by
  classical
  rw [sum_axis_eq_transverse_of_zero i.1 _ (by simp [transversePart_neg,transversePart_unitVec_self])]
  apply Finset.sum_congr rfl
  intro j _
  rw [transversePart_neg,transversePart_unitVec_of_ne j.2]

theorem norm_sum_multiplierField_le_of_norm_le (m n : ∀ i : OrientedAxis dfix, M i)
    (C : ℝ) (hC : 0≤C) (h : ∀ i, ‖m i‖≤C*‖n i‖) :
    ‖∑ i,multiplierField i (m i)‖ ≤ C*‖∑ i,multiplierField i (n i)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [norm_sq_sum_multiplierField,mul_pow,norm_sq_sum_multiplierField,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans_eq (mul_pow _ _ _)

theorem fieldGrad_sum_multiplierField (j : Axis)
    (m : ∀ i : OrientedAxis dfix, M i) :
    fieldGrad j (∑ i, multiplierField i (m i)) =
      ∑ i, multiplierField i (charMul (transversePart i.1 (unitVec j)) (m i) - m i) := by
  rw [fieldGrad_sum]
  exact Finset.sum_congr rfl fun i _ => fieldGrad_multiplierField j (m i)

theorem fieldGrad_multiplierField_band_le (j : Axis) (i : OrientedAxis dfix)
    (m : M i) (ρ : ℝ) (hρ : 1≤ρ)
    (hm : ∀ᵐ θ ∂torusMeasure {l : Axis // l≠i.1} (2*Real.pi), m θ≠0 → ρ=1 ∨ torusRadius θ≤2/ρ) :
    ‖charMul (transversePart i.1 (unitVec j)) m-m‖ ≤ (2/ρ)*‖m‖ := by
  classical
  by_cases h : j=i.1
  · rw [h,transversePart_unitVec_self,charMul_zero,sub_self,norm_zero]
    positivity
  · rw [transversePart_unitVec_of_ne h]
    exact norm_grad_band_multiplier_le m ρ hρ hm ⟨j,h⟩

theorem norm_grad_sum_multiplierField_band_le (j : Axis)
    (m : ∀ i : OrientedAxis dfix, M i) (ρ : ℝ) (hρ : 1≤ρ)
    (hm : ∀ i, ∀ᵐ θ ∂torusMeasure {l : Axis // l≠i.1} (2*Real.pi),
      m i θ≠0 → ρ=1 ∨ torusRadius θ≤2/ρ) :
    ‖fieldGrad j (∑ i,multiplierField i (m i))‖ ≤ (2/ρ)*‖∑ i,multiplierField i (m i)‖ := by
  rw [fieldGrad_sum_multiplierField]
  exact norm_sum_multiplierField_le_of_norm_le _ _ _ (by positivity)
    (fun i => fieldGrad_multiplierField_band_le j i (m i) ρ hρ (hm i))

private theorem charMul_zero_right_band (i : OrientedAxis dfix) (z : TorusIndex i.1) :
    charMul z (0:M i)=0 := by
  apply Lp.ext
  filter_upwards [coeFn_charMul z (0:M i),
    Lp.coeFn_zero ℂ 2 (torusMeasure {l : Axis // l≠i.1} (2*Real.pi))] with θ h hz
  change (0:M i) θ = (0:ℂ) at hz
  rw [h,hz,mul_zero]

set_option maxHeartbeats 1000000 in
theorem exists_band_inverse_sum_multiplierField
    (m : Axis → ∀ i : OrientedAxis dfix, M i) (ρ : ℝ) (hρ : 1≤ρ)
    (hm : ∀ j i, ∀ᵐ θ ∂torusMeasure {l : Axis // l≠i.1} (2*Real.pi),
      m j i θ≠0 → ρ⁻¹≤torusRadius θ)
    (hdiv : (∑ j,fieldGradStar j (∑ i,multiplierField i (m j i)))=0) :
    ∃ W : Axis → H,
      (∀ j, (∑ k, fieldGradStar k (fieldGrad k (W j))) = ∑ i,multiplierField i (m j i)) ∧
      (∑ j, fieldGradStar j (W j)) = 0 ∧
      (∀ j k, ‖fieldGrad k (W j)‖ ≤ 2*ρ*‖∑ i,multiplierField i (m j i)‖) ∧
      (∀ j k l, ‖fieldGrad l (fieldGrad k (W j))‖ ≤ ‖∑ i,multiplierField i (m j i)‖) := by
  classical
  have hmi (i : OrientedAxis dfix) :
      (∑ j : {j : Axis // j≠i.1}, (charMul (-(Pi.single j 1)) (m j.1 i) - m j.1 i)) = 0 :=
    sum_fieldGradStar_multiplierField_per_axis (dfix:=dfix) m hdiv i
  have hex (j : Axis) (i : OrientedAxis dfix) := exists_band_inverse_multiplier (m j i) ρ hρ (hm j i)
  choose u hu hun hmul using hex
  let W := fun j : Axis => ∑ i,multiplierField i (u j i)
  refine ⟨W,?_,?_,?_,?_⟩
  · intro j
    have he (i : OrientedAxis dfix) :
        (∑ k : Axis,fieldGradStar k (fieldGrad k (multiplierField i (u j i)))) =
          multiplierField i (m j i) := by
      rw [sum_axis_eq_transverse_of_zero i.1 _ (by rw [fieldGrad_self_multiplierField]; simp [fieldGradStar])]
      have hterm (k : {k : Axis // k≠i.1}) :
          fieldGradStar k.1 (fieldGrad k.1 (multiplierField i (u j i))) =
            multiplierField i (charMul (-(Pi.single k 1)) (charMul (Pi.single k 1) (u j i)-u j i) -
              (charMul (Pi.single k 1) (u j i)-u j i)) := by
        rw [fieldGrad_multiplierField,transversePart_unitVec_of_ne k.2,fieldGradStar_multiplierField k.2]
      rw [Finset.sum_congr rfl fun k _ => hterm k,← multiplierField_sum,
        sum_charMul_adjGrad_grad_band_inverse (m j i) (u j i) (hmul j i)]
    dsimp [W]
    simp_rw [fieldGrad_sum,fieldGradStar_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => he i
  · dsimp [W]
    rw [sum_fieldGradStar_sum_multiplierField,sum_multiplierField_eq_zero_iff]
    intro i
    rw [sum_charMul_adjGrad_eq_transverse i]
    exact sum_charMul_adjGrad_band_inverse_eq_zero (ι := {j : Axis // j≠i.1})
      (fun j => m j.1 i) (fun j => u j.1 i) (fun j => hu j.1 i) (hmi i)
  · intro j k
    dsimp [W]
    rw [fieldGrad_sum_multiplierField]
    apply norm_sum_multiplierField_le_of_norm_le _ _ _ (by positivity)
    intro i
    by_cases hk : k=i.1
    · rw [hk,transversePart_unitVec_self,charMul_zero,sub_self,norm_zero]
      positivity
    · rw [transversePart_unitVec_of_ne hk]
      exact norm_band_inverse_gradient_le (m j i) (u j i) ρ hρ (hm j i) (hu j i) ⟨k,hk⟩
  · intro j k l
    dsimp [W]
    rw [fieldGrad_sum_multiplierField,fieldGrad_sum_multiplierField]
    have hc : ‖∑ i,multiplierField i (charMul (transversePart i.1 (unitVec l))
      (charMul (transversePart i.1 (unitVec k)) (u j i)-u j i)-
      (charMul (transversePart i.1 (unitVec k)) (u j i)-u j i))‖ ≤
        1*‖∑ i,multiplierField i (m j i)‖ := by
      apply norm_sum_multiplierField_le_of_norm_le _ _ _ zero_le_one
      intro i
      by_cases hk : k=i.1
      · rw [hk,transversePart_unitVec_self,charMul_zero,sub_self,
          charMul_zero_right_band,sub_zero,norm_zero]
        positivity
      · by_cases hl : l=i.1
        · rw [hl,transversePart_unitVec_self,charMul_zero,sub_self,norm_zero]
          positivity
        · rw [transversePart_unitVec_of_ne hk,transversePart_unitVec_of_ne hl,one_mul]
          exact norm_band_inverse_second_gradient_le (m j i) (u j i) (hu j i) ⟨k,hk⟩ ⟨l,hl⟩
    simpa only [one_mul] using hc


/-- The two discrete differences as operators on the real environment L². -/
noncomputable def gradientLp (j : Axis) (f : EnvL2 dfix) : EnvL2 dfix :=
  transLp (unitVec j) f-f

noncomputable def adjGradientLp (j : Axis) (f : EnvL2 dfix) : EnvL2 dfix :=
  transLp (-unitVec j) f-f

theorem realPartLp_fieldGrad_eq (j : Axis) (f : H) :
    realPartLp (fieldGrad j f) = gradientLp j (realPartLp f) :=
  realPartLp_fieldGrad j f

theorem realPartLp_fieldGradStar_eq (j : Axis) (f : H) :
    realPartLp (fieldGradStar j f) = adjGradientLp j (realPartLp f) :=
  realPartLp_fieldGradStar j f

theorem ae_im_fieldGradStar_eq_zero (j : Axis) (f : H)
    (hf : ∀ᵐ ω ∂environmentLaw dfix, (f ω).im=0) :
    ∀ᵐ ω ∂environmentLaw dfix, (fieldGradStar j f ω).im=0 := by
  filter_upwards [Lp.coeFn_sub (translateLpC (-unitVec j) f) f,
    ae_im_translateLpC (-unitVec j) f hf,hf] with ω hsub htr hω
  rw [fieldGradStar,hsub,Pi.sub_apply,Complex.sub_im,htr,hω,sub_zero]

theorem ae_im_sum_eq_zero {J : Type*} (s : Finset J) (v : J → H)
    (hv : ∀ j ∈ s, ∀ᵐ ω ∂environmentLaw dfix, (v j ω).im=0) :
    ∀ᵐ ω ∂environmentLaw dfix, ((∑ j ∈ s,v j) ω).im=0 := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℂ 2 (environmentLaw dfix)] with ω hω
             simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (v a) (∑ j ∈ s,v j), hv a (mem_insert_self a s),
      ih (fun j hj => hv j (mem_insert_of_mem hj))] with ω hω h₁ h₂
    rw [hω,Pi.add_apply,Complex.add_im,h₁,h₂,add_zero]

theorem sum_fieldGradStar_eq_zero_of_real (v : Axis → H)
    (hv : ∀ j, ∀ᵐ ω ∂environmentLaw dfix, (v j ω).im=0)
    (hdiv : (∑ j,adjGradientLp j (realPartLp (v j)))=0) :
    (∑ j,fieldGradStar j (v j))=0 := by
  have hre : realPartLp (∑ j,fieldGradStar j (v j))=0 := by
    simp only [map_sum,realPartLp_fieldGradStar_eq,hdiv]
  have him := ae_im_sum_eq_zero univ (fun j => fieldGradStar j (v j))
    (fun j _ => ae_im_fieldGradStar_eq_zero j (v j) (hv j))
  have hnorm := norm_realPartLp_eq _ him
  rw [hre,norm_zero,eq_comm] at hnorm
  exact norm_eq_zero.mp hnorm

theorem gradientLp_adjGradientLp_comm (i j : Axis) (f : EnvL2 dfix) :
    gradientLp i (adjGradientLp j f)=adjGradientLp j (gradientLp i f) := by
  simp only [gradientLp,adjGradientLp,map_sub,transLp_transLp]
  rw [add_comm (-unitVec j) (unitVec i)]
  abel

theorem adjGradientLp_sub (j : Axis) (f g : EnvL2 dfix) :
    adjGradientLp j (f-g)=adjGradientLp j f-adjGradientLp j g := by
  simp only [adjGradientLp,map_sub]; abel

theorem gradientLp_sub (j : Axis) (f g : EnvL2 dfix) :
    gradientLp j (f-g)=gradientLp j f-gradientLp j g := by
  simp only [gradientLp,map_sub]; abel

theorem gradientLp_sum {J : Type*} (s : Finset J) (j : Axis) (v : J → EnvL2 dfix) :
    gradientLp j (∑ k ∈ s,v k)=∑ k ∈ s,gradientLp j (v k) := by
  simp only [gradientLp,map_sum,Finset.sum_sub_distrib]

theorem gradientLp_zero (j : Axis) : gradientLp j (0:EnvL2 dfix)=0 := by
  simp [gradientLp]

theorem coeFn_gradientLp (j : Axis) (f : EnvL2 dfix) :
    gradientLp j f =ᵐ[environmentLaw dfix] fun ω => gradient j f ω := by
  filter_upwards [Lp.coeFn_sub (transLp (unitVec j) f) f,coeFn_transLp (unitVec j) f] with ω h₁ h₂
  rw [gradientLp,h₁,Pi.sub_apply,h₂,gradient]

theorem coeFn_adjGradientLp (j : Axis) (f : EnvL2 dfix) :
    adjGradientLp j f =ᵐ[environmentLaw dfix] fun ω => adjGradient j f ω := by
  filter_upwards [Lp.coeFn_sub (transLp (-unitVec j) f) f,coeFn_transLp (-unitVec j) f] with ω h₁ h₂
  rw [adjGradientLp,h₁,Pi.sub_apply,h₂,adjGradient]

noncomputable def facePotentialLp (W : Axis → EnvL2 dfix) (i j : Axis) : EnvL2 dfix :=
  gradientLp i (W j)-gradientLp j (W i)

theorem facePotentialLp_antisymm (W : Axis → EnvL2 dfix) (i j : Axis) :
    facePotentialLp W j i = -facePotentialLp W i j := by
  unfold facePotentialLp; abel

theorem sum_adjGradientLp_facePotential (W V : Axis → EnvL2 dfix)
    (hW : ∀ i, (∑ j,adjGradientLp j (gradientLp j (W i)))=V i)
    (hdiv : (∑ j,adjGradientLp j (W j))=0) (i : Axis) :
    (∑ j,adjGradientLp j (facePotentialLp W j i))=V i := by
  have ht (j : Axis) : adjGradientLp j (facePotentialLp W j i) =
      adjGradientLp j (gradientLp j (W i)) - gradientLp i (adjGradientLp j (W j)) := by
    rw [facePotentialLp,adjGradientLp_sub,gradientLp_adjGradientLp_comm i j]
  rw [Finset.sum_congr rfl fun j _ => ht j]
  rw [Finset.sum_sub_distrib,hW,← gradientLp_sum,hdiv,gradientLp_zero,sub_zero]

set_option maxHeartbeats 2000000 in
theorem exists_real_band_face_potential
    (m : Axis → ∀ i : OrientedAxis dfix, M i) (ρ σ : ℝ) (hρ : 1≤ρ) (hσ : 0≤σ)
    (hm : ∀ j i, ∀ᵐ θ ∂torusMeasure {l : Axis // l≠i.1} (2*Real.pi),
      m j i θ≠0 → ρ⁻¹≤torusRadius θ ∧ (ρ=1 ∨ torusRadius θ≤2/ρ))
    (hreal : ∀ j, ∀ᵐ ω ∂environmentLaw dfix,
      ((∑ i,multiplierField i (m j i)) ω).im=0)
    (V : Axis → EnvL2 dfix)
    (hV : ∀ j,V j=realPartLp (∑ i,multiplierField i (m j i)))
    (hdiv : (∑ j,adjGradientLp j (V j))=0)
    (hVn : ∑ j, ‖V j‖^2 ≤ σ^2) :
    ∃ W : Axis → EnvL2 dfix,
      (∀ j, (∑ k,adjGradientLp k (gradientLp k (W j)))=V j) ∧
      (∑ j,adjGradientLp j (W j))=0 ∧
      (∀ i, (∑ j,adjGradientLp j (facePotentialLp W j i))=V i) ∧
      (∀ i j, ‖facePotentialLp W i j‖≤4*ρ*σ) ∧
      (∀ i j k, ‖gradientLp k (facePotentialLp W i j)‖≤2*σ) ∧
      (∀ i j, ‖gradientLp j (V i)‖≤2/ρ*σ) := by
  classical
  let v := fun j : Axis => ∑ i,multiplierField i (m j i)
  have hdivC : (∑ j,fieldGradStar j (v j))=0 :=
    sum_fieldGradStar_eq_zero_of_real v hreal (by simpa only [hV] using hdiv)
  obtain ⟨w,hw,hwdiv,hwn,hwdd⟩ := exists_band_inverse_sum_multiplierField
    m ρ hρ (fun j i => (hm j i).mono fun θ hθ hn => (hθ hn).1) hdivC
  let W := fun j => realPartLp (w j)
  have hW : ∀ j, (∑ k,adjGradientLp k (gradientLp k (W j)))=V j := by
    intro j
    have h := congrArg (realPartLp (dfix:=dfix)) (hw j)
    simpa only [map_sum,realPartLp_fieldGradStar_eq,realPartLp_fieldGrad_eq,W,← hV j] using h
  have hWdiv : (∑ j,adjGradientLp j (W j))=0 := by
    have h := congrArg (realPartLp (dfix:=dfix)) hwdiv
    simpa only [map_sum,map_zero,realPartLp_fieldGradStar_eq,W] using h
  have hVnorm (j : Axis) : ‖V j‖≤σ := by
    have hs := (Finset.single_le_sum (f:=fun j=>‖V j‖^2) (fun _ _=>sq_nonneg _) (mem_univ j)).trans hVn
    exact (sq_le_sq₀ (norm_nonneg _) hσ).mp hs
  have hvnorm (j : Axis) : ‖v j‖≤σ := by
    rw [← norm_realPartLp_eq _ (hreal j), ← hV j]
    exact hVnorm j
  have hgrad (j k : Axis) : ‖gradientLp k (W j)‖≤2*ρ*σ := by
    change ‖gradientLp k (realPartLp (w j))‖≤_
    rw [← realPartLp_fieldGrad_eq]
    exact (norm_realPartLp_le _).trans ((hwn j k).trans
      (mul_le_mul_of_nonneg_left (hvnorm j) (by positivity)))
  have hdd (j k l : Axis) : ‖gradientLp l (gradientLp k (W j))‖≤σ := by
    change ‖gradientLp l (gradientLp k (realPartLp (w j)))‖≤_
    rw [← realPartLp_fieldGrad_eq,← realPartLp_fieldGrad_eq]
    exact (norm_realPartLp_le _).trans ((hwdd j k l).trans (hvnorm j))
  refine ⟨W,hW,hWdiv,fun i => sum_adjGradientLp_facePotential W V hW hWdiv i,?_,?_,?_⟩
  · intro i j
    unfold facePotentialLp
    refine (norm_sub_le _ _).trans ?_
    linarith [hgrad j i,hgrad i j]
  · intro i j k
    rw [facePotentialLp,gradientLp_sub]
    refine (norm_sub_le _ _).trans ?_
    linarith [hdd j i k,hdd i j k]
  · intro i j
    rw [hV i,← realPartLp_fieldGrad_eq]
    have hh := norm_grad_sum_multiplierField_band_le j (m i) ρ hρ
      (fun k => (hm i k).mono fun θ hθ hn => (hθ hn).2)
    exact (norm_realPartLp_le _).trans (hh.trans (mul_le_mul_of_nonneg_left (hvnorm i) (by positivity)))


/-- The sum of the three squared-norm estimates in (bdry.plaquette). -/
theorem band_face_potential_energy_le (W V : Axis → EnvL2 dfix)
    (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 0 ≤ σ)
    (hB : ∀ i j, ‖facePotentialLp W i j‖ ≤ 4*ρ*σ)
    (hBd : ∀ i j k, ‖gradientLp k (facePotentialLp W i j)‖ ≤ 2*σ)
    (hVd : ∀ i j, ‖gradientLp j (V i)‖ ≤ 2/ρ*σ) :
    (ρ⁻¹)^2 * (∑ i, ∑ j, ‖facePotentialLp W i j‖^2) +
      (∑ i, ∑ j, ∑ k, ‖gradientLp k (facePotentialLp W i j)‖^2) +
      ρ^2 * (∑ i, ∑ j, ‖gradientLp j (V i)‖^2) ≤ 288*σ^2 := by
  classical
  have h1 : (∑ i, ∑ j, ‖facePotentialLp W i j‖^2) ≤ 9*(4*ρ*σ)^2 := by
    calc
      _ ≤ ∑ _i : Axis, ∑ _j : Axis, (4*ρ*σ)^2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hB i j)
      _ = _ := by simp [Axis]; ring
  have h2 : (∑ i, ∑ j, ∑ k, ‖gradientLp k (facePotentialLp W i j)‖^2) ≤ 27*(2*σ)^2 := by
    calc
      _ ≤ ∑ _i : Axis, ∑ _j : Axis, ∑ _k : Axis, (2*σ)^2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hBd i j k)
      _ = _ := by simp [Axis]; ring
  have h3 : (∑ i, ∑ j, ‖gradientLp j (V i)‖^2) ≤ 9*(2/ρ*σ)^2 := by
    calc
      _ ≤ ∑ _i : Axis, ∑ _j : Axis, (2/ρ*σ)^2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hVd i j)
      _ = _ := by simp [Axis]; ring
  calc
    _ ≤ (ρ⁻¹)^2 * (9*(4*ρ*σ)^2) + 27*(2*σ)^2 + ρ^2*(9*(2/ρ*σ)^2) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2)
        (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
    _ = _ := by field_simp; ring

end OrientedLines
