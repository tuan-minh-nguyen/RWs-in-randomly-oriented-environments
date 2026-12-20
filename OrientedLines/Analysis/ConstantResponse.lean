module

public import OrientedLines.Analysis.DirectSumResponse

/-! # Quadratic responses with an additional constant component -/

@[expose] public section
namespace OrientedLines.Analysis
open Finset Filter
open scoped ENNReal RealInnerProductSpace Topology
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]

/-- The two Hilbert spaces of a response with an additional constant component. -/
abbrev ConstantResponseFamily (H : Type) (b : Bool) : Type := Bool.rec ℝ H b
instance : ∀ b, NormedAddCommGroup (ConstantResponseFamily H b) := by intro b; cases b <;> infer_instance
noncomputable instance : ∀ b, InnerProductSpace ℝ (ConstantResponseFamily H b) := by intro b; cases b <;> infer_instance
instance : ∀ b, FiniteDimensional ℝ (ConstantResponseFamily H b) := by intro b; cases b <;> infer_instance
instance : ∀ b, CompleteSpace (ConstantResponseFamily H b) := by intro b; cases b <;> infer_instance

abbrev ConstantResponseSpace (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :=
  ResponseDirectSum (ConstantResponseFamily H)

noncomputable def constantResponseDatum (x : H) : ConstantResponseSpace H :=
  WithLp.toLp 2 (fun b => match b with | false => (1:ℝ) | true => x)

noncomputable def constantResponseVariations (V : Submodule ℝ H) : Submodule ℝ (ConstantResponseSpace H) :=
  responseBlockVariations (ConstantResponseFamily H) (fun b => match b with | false => ⊥ | true => V)

noncomputable def constantResponseOp (L : H →L[ℝ] H) : ConstantResponseSpace H →L[ℝ] ConstantResponseSpace H :=
  responseBlockOp (ConstantResponseFamily H) (fun b => match b with | false => 0 | true => L)

noncomputable def centeredResponseOp (B : H →L[ℝ] H) (c : ℝ) : ConstantResponseSpace H →L[ℝ] ConstantResponseSpace H :=
  responseBlockOp (ConstantResponseFamily H) (fun b => match b with
    | false => (-c/(1+|c|)) • (1:ℝ →L[ℝ] ℝ)
    | true => (1+|c|)⁻¹ • B)

@[simp] theorem norm_sq_constantResponseDatum (x : H) :
    ‖constantResponseDatum x‖^2 = 1+‖x‖^2 := by
  rw [norm_sq_responseDirectSum,Fintype.sum_bool]
  simp [constantResponseDatum]
  ring

theorem norm_centeredResponseOp_le (B : H →L[ℝ] H) (c : ℝ) (hB : ‖B‖≤1) :
    ‖centeredResponseOp B c‖≤1 := by
  apply norm_responseBlockOp_le _ _ zero_le_one
  intro b
  have hc : 0 < 1+|c| := by positivity
  cases b
  · change ‖(-c/(1+|c|)) • (1:ℝ →L[ℝ] ℝ)‖≤1
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos hc,norm_one,mul_one]
    exact (div_le_one hc).2 (by linarith [abs_nonneg c])
  · change ‖(1+|c|)⁻¹ • B‖≤1
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hc]
    calc
      _ ≤ (1+|c|)⁻¹*1 := mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ 1 := by rw [mul_one,inv_le_one₀ hc]; linarith [abs_nonneg c]

theorem constantResponseOp_norm_le (L : H →L[ℝ] H) :
    ‖constantResponseOp L‖≤‖L‖ := by
  apply norm_responseBlockOp_le _ _ (norm_nonneg _)
  intro b
  cases b <;> simp

theorem constantResponseOp_mul_zero (L M : H →L[ℝ] H) (h : ∀ z,L (M z)=0)
    (z : ConstantResponseSpace H) : constantResponseOp L (constantResponseOp M z)=0 := by
  apply responseBlockOp_mul_zero
  intro b x
  cases b
  · exact _root_.zero_apply _
  · exact h x

theorem constantResponseOp_summability_bound (L : ℕ → H →L[ℝ] H) (s : Finset ℕ) {D : ℝ} (hD : 0≤D)
    (h : ∀ z,∑ b∈s,(‖L b z‖^2+‖ContinuousLinearMap.adjoint (L b) z‖^2)≤D*‖z‖^2)
    (z : ConstantResponseSpace H) :
    ∑ b∈s,(‖constantResponseOp (L b) z‖^2+‖ContinuousLinearMap.adjoint (constantResponseOp (L b)) z‖^2)≤D*‖z‖^2 := by
  apply sum_sq_responseBlockOp_le
  intro i y
  cases i
  · change ∑ b∈s,(‖(0:ℝ →L[ℝ] ℝ) y‖^2+‖ContinuousLinearMap.adjoint (0:ℝ →L[ℝ] ℝ) y‖^2)≤D*‖y‖^2
    simp
    positivity
  · exact h y

theorem centeredResponseOp_symm (B : H →L[ℝ] H) (c : ℝ)
    (hB : ∀ x y,⟪B x,y⟫=⟪x,B y⟫) (x y : ConstantResponseSpace H) :
    ⟪centeredResponseOp B c x,y⟫=⟪x,centeredResponseOp B c y⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply sum_congr rfl
  intro b _
  simp only [centeredResponseOp,responseBlockOp_apply]
  cases b
  · simp [real_inner_smul_left,real_inner_smul_right]; ring
  · simp [real_inner_smul_left,real_inner_smul_right,hB]

theorem transformedMinimizer_constantResponse_false (V : Submodule ℝ H) (x : H) (L : H →L[ℝ] H) :
    transformedMinimizer (constantResponseVariations V) (constantResponseDatum x) (1+constantResponseOp L) false = 1 := by
  rw [constantResponseVariations,constantResponseOp,transformedMinimizer_responseBlock]
  obtain ⟨w,hw⟩ := transformedMinimizer_mem_affine (⊥ : Submodule ℝ ℝ) 1 (1+0)
  have hz : (w:ℝ)=0 := (Submodule.mem_bot ℝ).mp w.property
  simpa [constantResponseDatum,hz] using hw

theorem transformedMinimizer_constantResponse_true (V : Submodule ℝ H) (x : H) (L : H →L[ℝ] H) :
    transformedMinimizer (constantResponseVariations V) (constantResponseDatum x) (1+constantResponseOp L) true =
      transformedMinimizer V x (1+L) := by
  rw [constantResponseVariations,constantResponseOp,transformedMinimizer_responseBlock]
  rfl

/-- The centered normalized quadratic response is again a quadratic response
of operator norm at most one. -/
theorem centeredResponseOp_quadratic (V : Submodule ℝ H) (x : H) (L B : H →L[ℝ] H) (c : ℝ) :
    let Y := transformedMinimizer V x (1+L)
    let Y' := transformedMinimizer (constantResponseVariations V) (constantResponseDatum x) (1+constantResponseOp L)
    ⟪Y',centeredResponseOp B c Y'⟫=(⟪Y,B Y⟫-c)/(1+|c|) := by
  dsimp only
  rw [PiLp.inner_apply,Fintype.sum_bool]
  simp only [centeredResponseOp,responseBlockOp_apply,transformedMinimizer_constantResponse_false,
    transformedMinimizer_constantResponse_true,_root_.smul_apply,one_apply_eq_self,
    real_inner_smul_right,real_inner_self_eq_norm_sq,norm_one,one_pow,mul_one]
  ring


noncomputable def constantResponseOpCLM : (H →L[ℝ] H) →L[ℝ] (ConstantResponseSpace H →L[ℝ] ConstantResponseSpace H) :=
  LinearMap.toContinuousLinearMap
    { toFun := constantResponseOp
      map_add' := by
        intro A B
        ext z b
        change constantResponseOp (A+B) z b = (constantResponseOp A+constantResponseOp B) z b
        simp only [constantResponseOp,responseBlockOp_apply,_root_.add_apply,PiLp.add_apply]
        cases b <;> simp
      map_smul' := by
        intro c A
        ext z b
        change constantResponseOp (c • A) z b = (c • constantResponseOp A) z b
        simp only [constantResponseOp,responseBlockOp_apply,_root_.smul_apply,PiLp.smul_apply]
        cases b <;> simp }

theorem constantResponseOpCLM_apply (L : H →L[ℝ] H) :
    constantResponseOpCLM L = constantResponseOp L := rfl

theorem constantResponseOp_sum {I : Type*} (s : Finset I) (L : I → H →L[ℝ] H) (a : I→ℝ) :
    constantResponseOp (∑ b∈s,a b • L b)=∑ b∈s,a b • constantResponseOp (L b) := by
  rw [← constantResponseOpCLM_apply,map_sum]
  simp only [map_smul,constantResponseOpCLM_apply]

theorem tendsto_constantResponseOp_sum_zero (L : ℕ → H →L[ℝ] H) (a : ℕ→ℝ)
    (h : Tendsto (fun N => ∑ b∈range N,a b • L b) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ b∈range N,a b • constantResponseOp (L b)) atTop (𝓝 0) := by
  have ht := (constantResponseOpCLM (H:=H)).continuous.continuousAt.tendsto.comp h
  rw [map_zero] at ht
  apply ht.congr
  intro N
  exact constantResponseOp_sum (range N) L a

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]
theorem continuous_constantResponseDatum : Continuous (constantResponseDatum (H:=H)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro b
  cases b
  · exact continuous_const
  · exact continuous_id
theorem norm_constantResponseDatum_le (x : H) : ‖constantResponseDatum x‖≤1+‖x‖ := by
  nlinarith [norm_sq_constantResponseDatum x, norm_nonneg (constantResponseDatum x),norm_nonneg x]
theorem norm_constantResponseDatum_sub (x y : H) :
    ‖constantResponseDatum x-constantResponseDatum y‖=‖x-y‖ := by
  have h : ‖constantResponseDatum x-constantResponseDatum y‖^2=‖x-y‖^2 := by
    rw [norm_sq_responseDirectSum,Fintype.sum_bool]
    simp [constantResponseDatum]
  nlinarith [norm_nonneg (constantResponseDatum x-constantResponseDatum y),norm_nonneg (x-y)]
theorem transformedMinimizer_constantResponse_eq (V : Submodule ℝ H) (x : H) (L : H →L[ℝ] H) :
    transformedMinimizer (constantResponseVariations V) (constantResponseDatum x) (1+constantResponseOp L)=
      constantResponseDatum (transformedMinimizer V x (1+L)) := by
  ext b
  cases b
  · exact transformedMinimizer_constantResponse_false V x L
  · exact transformedMinimizer_constantResponse_true V x L
noncomputable def constantResponseProjection : ConstantResponseSpace H →L[ℝ] ConstantResponseSpace H :=
  responseBlockOp (ConstantResponseFamily H) (fun b => match b with | false => (1:ℝ →L[ℝ] ℝ) | true => 0)
theorem norm_constantResponseProjection_le : ‖constantResponseProjection (H:=H)‖≤1 := by
  apply norm_responseBlockOp_le _ _ zero_le_one
  intro b
  cases b <;> simp
theorem constantResponseProjection_symm (x y : ConstantResponseSpace H) :
    ⟪constantResponseProjection x,y⟫=⟪x,constantResponseProjection y⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_bool,Fintype.sum_bool]
  simp [constantResponseProjection,responseBlockOp_apply]
theorem inner_constantResponseProjection (x : H) :
    ⟪constantResponseDatum x,constantResponseProjection (constantResponseDatum x)⟫=1 := by
  rw [PiLp.inner_apply,Fintype.sum_bool]
  simp [constantResponseProjection,responseBlockOp_apply,constantResponseDatum]
noncomputable def centeredAugmentedResponseOp (B : ConstantResponseSpace H →L[ℝ] ConstantResponseSpace H) (c : ℝ) :
    ConstantResponseSpace H →L[ℝ] ConstantResponseSpace H :=
  (1+|c|)⁻¹ • (B-c • constantResponseProjection)
theorem norm_centeredAugmentedResponseOp_le (B : ConstantResponseSpace H →L[ℝ] ConstantResponseSpace H)
    (c : ℝ) (hB : ‖B‖≤1) : ‖centeredAugmentedResponseOp B c‖≤1 := by
  unfold centeredAugmentedResponseOp
  calc
    _ ≤ ‖(1+|c|)⁻¹‖*‖B-c • constantResponseProjection (H:=H)‖ := ContinuousLinearMap.opNorm_smul_le _ _
    _ = (1+|c|)⁻¹*‖B-c • constantResponseProjection (H:=H)‖ := by
      rw [Real.norm_eq_abs,abs_inv,abs_of_pos (by positivity : 0<1+|c|)]
    _ ≤ (1+|c|)⁻¹*(‖B‖+‖c • constantResponseProjection (H:=H)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le B (c • constantResponseProjection (H:=H))) (by positivity)
    _ ≤ (1+|c|)⁻¹*(1+|c|) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add hB
      have h := ContinuousLinearMap.opNorm_smul_le c (constantResponseProjection (H:=H))
      rw [Real.norm_eq_abs] at h
      exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_constantResponseProjection_le (H:=H)) (abs_nonneg c))
    _ = 1 := inv_mul_cancel₀ (by positivity)
theorem centeredAugmentedResponseOp_symm (B : ConstantResponseSpace H →L[ℝ] ConstantResponseSpace H)
    (c : ℝ) (hB : ∀ x y,⟪B x,y⟫=⟪x,B y⟫) (x y : ConstantResponseSpace H) :
    ⟪centeredAugmentedResponseOp B c x,y⟫=⟪x,centeredAugmentedResponseOp B c y⟫ := by
  simp only [centeredAugmentedResponseOp,_root_.smul_apply,_root_.sub_apply,real_inner_smul_left,
    real_inner_smul_right,inner_sub_left,inner_sub_right,hB,constantResponseProjection_symm]
theorem centeredAugmentedResponseOp_quadratic (B : ConstantResponseSpace H →L[ℝ] ConstantResponseSpace H)
    (c : ℝ) (x : H) :
    ⟪constantResponseDatum x,centeredAugmentedResponseOp B c (constantResponseDatum x)⟫=
      (⟪constantResponseDatum x,B (constantResponseDatum x)⟫-c)/(1+|c|) := by
  simp only [centeredAugmentedResponseOp,_root_.smul_apply,_root_.sub_apply,real_inner_smul_right,
    inner_sub_right,inner_constantResponseProjection,mul_one]
  ring
end OrientedLines.Analysis
