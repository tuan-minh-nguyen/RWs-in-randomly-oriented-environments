module
public import OrientedLines.Model.ShiftedRewardL2
public import OrientedLines.Model.LaplacianL2

/-! # The symmetric generator and resolvent on the shifted environment -/
@[expose] public section
open MeasureTheory Set Finset Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Discrete
noncomputable section

/-- A continuous linear operator on a real Hilbert space with a strictly
positive lower bound on its quadratic form is invertible. -/
def coerciveEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) {a : ℝ} (ha : 0<a)
    (h : ∀ f : E,a*‖f‖^2≤⟪f,T f⟫) : E ≃L[ℝ] E := by
  have hnorm (f : E) : a*‖f‖≤‖T f‖ := by
    rcases eq_or_lt_of_le (norm_nonneg f) with hf | hf
    · rw [← hf,mul_zero]; exact norm_nonneg _
    · have h1 := h f
      have h2 := real_inner_le_norm f (T f)
      apply le_of_mul_le_mul_right _ hf
      nlinarith
  have hant : AntilipschitzWith ⟨a⁻¹,(inv_pos.2 ha).le⟩ T := by
    refine AddMonoidHomClass.antilipschitz_of_bound _ fun f => ?_
    show ‖f‖≤a⁻¹*‖T f‖
    rw [inv_mul_eq_div,le_div_iff₀ ha]
    linarith [hnorm f]
  have hker : LinearMap.ker (T : E →ₗ[ℝ] E)=⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro f hf
    have he := hnorm f
    change T f=0 at hf
    rw [hf,norm_zero] at he
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg f])
  have hrange : LinearMap.range (T : E →ₗ[ℝ] E)=⊤ := by
    have hclosed : IsClosed (LinearMap.range (T : E →ₗ[ℝ] E) : Set E) := by
      rw [LinearMap.coe_range]
      exact hant.isClosed_range T.lipschitz.uniformContinuous
    have : CompleteSpace (LinearMap.range (T : E →ₗ[ℝ] E)) := hclosed.completeSpace_coe
    refine Submodule.orthogonal_eq_bot_iff.1 ?_
    rw [Submodule.eq_bot_iff]
    intro f hf
    have he := hf (T f) ⟨f,rfl⟩
    rw [real_inner_comm] at he
    have hh := h f
    rw [he] at hh
    apply norm_le_zero_iff.mp
    by_contra! hh'
    exact (not_lt_of_ge hh) (mul_pos ha (sq_pos_of_pos hh'))
  exact ContinuousLinearEquiv.ofBijective T hker hrange

variable {dfix R : ℕ} [NeZero R]

abbrev ShiftedEnvL2 (dfix R : ℕ) [NeZero R] := Lp ℝ 2 (shiftedEnvironmentLaw R dfix)

def shiftedTransLp (x : Lattice) : ShiftedEnvL2 dfix R →ₗᵢ[ℝ] ShiftedEnvL2 dfix R :=
  Lp.compMeasurePreservingₗᵢ ℝ (shiftedTranslate x) (measurePreserving_shiftedTranslate x)

theorem coeFn_shiftedTransLp (x : Lattice) (f : ShiftedEnvL2 dfix R) :
    shiftedTransLp x f =ᵐ[shiftedEnvironmentLaw R dfix] fun w => f (shiftedTranslate x w) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_shiftedTranslate x)

@[simp] theorem shiftedTransLp_zero (f : ShiftedEnvL2 dfix R) : shiftedTransLp 0 f=f := by
  apply Lp.ext_iff.2
  simpa only [shiftedTranslate_zero] using coeFn_shiftedTransLp 0 f

theorem shiftedTransLp_comp (x y : Lattice) (f : ShiftedEnvL2 dfix R) :
    shiftedTransLp y (shiftedTransLp x f)=shiftedTransLp (x+y) f := by
  apply Lp.ext_iff.2
  have h₁ := coeFn_shiftedTransLp y (shiftedTransLp x f)
  have h₂ := (measurePreserving_shiftedTranslate (R:=R) (dfix:=dfix) y).quasiMeasurePreserving.ae
    (coeFn_shiftedTransLp x f)
  have h₃ := coeFn_shiftedTransLp (x+y) f
  filter_upwards [h₁,h₂,h₃] with w h1 h2 h3
  rw [h1,h2,h3,shiftedTranslate_comp]

theorem inner_shiftedTransLp (x : Lattice) (f g : ShiftedEnvL2 dfix R) :
    ⟪shiftedTransLp x f,g⟫=⟪f,shiftedTransLp (-x) g⟫ := by
  have he : shiftedTransLp x (shiftedTransLp (-x) g)=g := by
    rw [shiftedTransLp_comp,neg_add_cancel,shiftedTransLp_zero]
  conv_lhs => rw [← he]
  exact (shiftedTransLp x).inner_map_map f (shiftedTransLp (-x) g)

def shiftedEnvH : ShiftedEnvL2 dfix R →L[ℝ] ShiftedEnvL2 dfix R :=
  (2:ℝ)⁻¹ • ∑ i : Axis, ((2:ℝ) • ContinuousLinearMap.id ℝ (ShiftedEnvL2 dfix R)
    -(shiftedTransLp (unitVec i)).toContinuousLinearMap
    -(shiftedTransLp (-unitVec i)).toContinuousLinearMap)

theorem shiftedEnvH_apply (f : ShiftedEnvL2 dfix R) :
    shiftedEnvH f=(2:ℝ)⁻¹ • ∑ i : Axis, ((2:ℝ) • f-shiftedTransLp (unitVec i) f-
      shiftedTransLp (-unitVec i) f) := by
  unfold shiftedEnvH
  simp only [smul_apply,_root_.sum_apply,sub_apply,ContinuousLinearMap.id_apply]
  rfl

theorem inner_shiftedEnvH_self (f : ShiftedEnvL2 dfix R) :
    ⟪f,shiftedEnvH f⟫=(∑ i : Axis,‖shiftedTransLp (unitVec i) f-f‖^2)/2 := by
  rw [shiftedEnvH_apply,real_inner_smul_right,inner_sum]
  have he (i : Axis) : ⟪f,(2:ℝ) • f-shiftedTransLp (unitVec i) f-
      shiftedTransLp (-unitVec i) f⟫=‖shiftedTransLp (unitVec i) f-f‖^2 := by
    rw [inner_sub_right,inner_sub_right,real_inner_smul_right]
    have hsym : ⟪f,shiftedTransLp (-unitVec i) f⟫=⟪f,shiftedTransLp (unitVec i) f⟫ := by
      rw [← inner_shiftedTransLp (unitVec i) f f,real_inner_comm]
    rw [hsym,norm_sub_sq_real,(shiftedTransLp (unitVec i)).norm_map,
      real_inner_comm (shiftedTransLp (unitVec i) f) f,real_inner_self_eq_norm_sq]
    ring
  rw [Finset.sum_congr rfl (fun i _ => he i)]
  ring

theorem inner_shiftedEnvH_nonneg (f : ShiftedEnvL2 dfix R) : 0≤⟪f,shiftedEnvH f⟫ := by
  rw [inner_shiftedEnvH_self]
  positivity

def shiftedEnvResolventEquiv {lam : ℝ} (hlam : 0<lam) :
    ShiftedEnvL2 dfix R ≃L[ℝ] ShiftedEnvL2 dfix R :=
  coerciveEquiv (lam • ContinuousLinearMap.id ℝ (ShiftedEnvL2 dfix R)+shiftedEnvH)
    hlam fun f => by
      change lam*‖f‖^2≤⟪f,lam • f+shiftedEnvH f⟫
      rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
      linarith [inner_shiftedEnvH_nonneg f]

def shiftedEnvResolvent {lam : ℝ} (hlam : 0<lam) (f : ShiftedEnvL2 dfix R) :
    ShiftedEnvL2 dfix R := (shiftedEnvResolventEquiv hlam).symm f

theorem shiftedEnvResolvent_eq {lam : ℝ} (hlam : 0<lam) (f : ShiftedEnvL2 dfix R) :
    lam • shiftedEnvResolvent hlam f+shiftedEnvH (shiftedEnvResolvent hlam f)=f := by
  have he := (shiftedEnvResolventEquiv hlam).apply_symm_apply f
  change (lam • ContinuousLinearMap.id ℝ (ShiftedEnvL2 dfix R)+shiftedEnvH (dfix:=dfix) (R:=R) : ShiftedEnvL2 dfix R →L[ℝ] ShiftedEnvL2 dfix R)
    (shiftedEnvResolvent hlam f)=f at he
  simpa only [add_apply,smul_apply,
    ContinuousLinearMap.id_apply] using he

theorem inner_shiftedEnvResolvent {lam : ℝ} (hlam : 0<lam) (f : ShiftedEnvL2 dfix R) :
    ⟪f,shiftedEnvResolvent hlam f⟫=lam*‖shiftedEnvResolvent hlam f‖^2+
      ⟪shiftedEnvResolvent hlam f,shiftedEnvH (shiftedEnvResolvent hlam f)⟫ := by
  let h := shiftedEnvResolvent hlam f
  have he : lam • h+shiftedEnvH h=f := shiftedEnvResolvent_eq hlam f
  change ⟪f,h⟫=_
  conv_lhs => rw [← he]
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_comm (shiftedEnvH h)]

def shiftedGradient (i : Axis) (f : ShiftedEnvironment dfix R → ℝ)
    (w : ShiftedEnvironment dfix R) : ℝ :=
  f (shiftedTranslate (unitVec i) w)-f w

theorem measurable_shiftedGradient (i : Axis) {f : ShiftedEnvironment dfix R → ℝ}
    (hf : Measurable f) : Measurable (shiftedGradient i f) :=
  (hf.comp (measurePreserving_shiftedTranslate _).measurable).sub hf

theorem coeFn_shiftedEnvH (f : ShiftedEnvL2 dfix R) :
    shiftedEnvH f =ᵐ[shiftedEnvironmentLaw R dfix]
      fun w => shiftedCurrentDivergence (fun i η => shiftedGradient i f η/2) w := by
  have hsum : ∀ i : Axis,
      ((2:ℝ) • f-shiftedTransLp (unitVec i) f-shiftedTransLp (-unitVec i) f : ShiftedEnvL2 dfix R)
        =ᵐ[shiftedEnvironmentLaw R dfix] fun w =>
          2 * f w-f (shiftedTranslate (unitVec i) w)-f (shiftedTranslate (-unitVec i) w) := by
    intro i
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [Lp.coeFn_sub ((2:ℝ) • f) (shiftedTransLp (unitVec i) f),
      Lp.coeFn_smul (2:ℝ) f,coeFn_shiftedTransLp (unitVec i) f,coeFn_shiftedTransLp (-unitVec i) f]
      with w h1 h2 h3 h4
    simp only [Pi.sub_apply,h1,h2,h3,h4,Pi.smul_apply,smul_eq_mul]
  have hsum' (s : Finset Axis) (F : Axis → ShiftedEnvL2 dfix R) :
      (∑ i∈s,F i : ShiftedEnvL2 dfix R) =ᵐ[shiftedEnvironmentLaw R dfix]
        fun w => ∑ i∈s,F i w := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (Lp.coeFn_zero ℝ 2 (shiftedEnvironmentLaw R dfix)).trans Filter.EventuallyEq.rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (F a) (∑ i∈s,F i),ih] with w h1 h2
      rw [h1,Pi.add_apply,h2,Finset.sum_insert ha]
  rw [shiftedEnvH_apply]
  filter_upwards [Lp.coeFn_smul (2:ℝ)⁻¹ (∑ i : Axis,((2:ℝ) • f-shiftedTransLp (unitVec i) f-
      shiftedTransLp (-unitVec i) f)),
    hsum' Finset.univ (fun i : Axis => ((2:ℝ) • f-shiftedTransLp (unitVec i) f-
      shiftedTransLp (-unitVec i) f)),ae_all_iff.2 hsum] with w h1 h2 h3
  unfold shiftedCurrentDivergence
  rw [h1,Pi.smul_apply,h2,smul_eq_mul,Finset.sum_congr rfl (fun i _ => h3 i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold shiftedGradient
  dsimp only
  rw [shiftedTranslate_comp,add_neg_cancel,shiftedTranslate_zero]
  ring

theorem ae_shiftedEnvResolvent_split {lam : ℝ} (hlam : 0<lam) (f : ShiftedEnvL2 dfix R) :
    (f : ShiftedEnvironment dfix R → ℝ)=ᵐ[shiftedEnvironmentLaw R dfix]
      fun w => lam*(shiftedEnvResolvent hlam f) w+
        shiftedCurrentDivergence (fun i η => shiftedGradient i (shiftedEnvResolvent hlam f) η/2) w := by
  let h := shiftedEnvResolvent hlam f
  have hf : lam • h+shiftedEnvH h=f := shiftedEnvResolvent_eq hlam f
  filter_upwards [Lp.coeFn_add (lam • h) (shiftedEnvH h),Lp.coeFn_smul lam h,
    coeFn_shiftedEnvH h] with w ha hb hc
  rw [hf] at ha
  rw [ha,Pi.add_apply,hb,Pi.smul_apply,smul_eq_mul,hc]

end
end OrientedLines
