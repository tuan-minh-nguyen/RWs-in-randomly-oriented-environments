module
public import OrientedLines.Model.StreamBand
public import OrientedLines.Model.LaplacianL2

/-! # Fourier representation of the low-frequency resolvent -/
@[expose] public section
open MeasureTheory Finset Set Filter AddCircle
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis
variable {dfix : ℕ} {T : ℝ} [Fact (0<T)]

variable (i : OrientedAxis dfix)

omit [Fact (0<T)] in
theorem denom_half_nonneg (θ : {j : Axis // j≠i.1}→AddCircle T) :
    0≤denom (fun _=>(1/2:ℝ)) θ :=
  Finset.sum_nonneg fun _ _=>by positivity

/-- The low-frequency resolvent multiplier with mass lam > 0. -/
noncomputable def lowFrequencyResolventMul
    (K : Cutoff (fun _ : {j : Axis // j≠i.1}=>(1/2:ℝ)) T) (lam : ℝ) (θ : {j : Axis // j≠i.1}→AddCircle T) : ℂ :=
  K.setᶜ.indicator (fun θ=>(((lam+denom (fun _=>(1/2:ℝ)) θ)⁻¹:ℝ):ℂ)) θ

theorem memLp_lowFrequencyResolventMul (K : Cutoff (fun _ : {j : Axis // j≠i.1}=>(1/2:ℝ)) T)
    {lam : ℝ} (hlam : 0<lam) :
    MemLp (lowFrequencyResolventMul i K lam) 2 (torusMeasure {j : Axis // j≠i.1} T) := by
  have hm : Measurable (lowFrequencyResolventMul i K lam) := by
    unfold lowFrequencyResolventMul
    apply Measurable.indicator _ K.measurableSet'.compl
    exact Complex.measurable_ofReal.comp ((measurable_const.add (continuous_denom _).measurable).inv)
  apply MemLp.of_bound hm.aestronglyMeasurable (lam⁻¹)
  apply Eventually.of_forall
  intro θ
  unfold lowFrequencyResolventMul
  by_cases h : θ∈K.setᶜ
  · rw [Set.indicator_of_mem h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity [denom_half_nonneg i θ])]
    exact inv_anti₀ hlam (by linarith [denom_half_nonneg i θ])
  · rw [Set.indicator_of_notMem h,norm_zero]; positivity

noncomputable def lowFrequencyResolventLp (K : Cutoff (fun _ : {j : Axis // j≠i.1}=>(1/2:ℝ)) T)
    {lam : ℝ} (hlam : 0<lam) : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} T) :=
  (memLp_lowFrequencyResolventMul i K hlam).toLp _


omit [Fact (0<T)] in
theorem half_sum_char_eq_denom (θ : {j : Axis // j≠i.1}→AddCircle T) :
    (1/2:ℂ)*∑ j : Axis,(2-torusChar (transversePart i.1 (unitVec j)) θ-
      torusChar (transversePart i.1 (-unitVec j)) θ)=
      (denom (fun _=>(1/2:ℝ)) θ:ℂ) := by
  classical
  let F : Axis→ℂ := fun j=>2-torusChar (transversePart i.1 (unitVec j)) θ-
      torusChar (transversePart i.1 (-unitVec j)) θ
  have hz : F i.1=0 := by
    dsimp [F]
    rw [transversePart_neg,transversePart_unitVec_self,neg_zero,torusChar_zero]
    norm_num
  have he : ∑ j : Axis,F j=∑ j : {j : Axis // j≠i.1},F j.1 := by
    rw [← Finset.sum_erase_add Finset.univ F (Finset.mem_univ i.1),hz,add_zero]
    exact Finset.sum_subtype _ (by simp) F
  change (1/2:ℂ)*∑ j : Axis,F j=_
  rw [he,Finset.mul_sum,denom_eq_sum]
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  dsimp [F]
  rw [transversePart_neg,transversePart_unitVec_of_ne j.2,torusChar_neg,torusChar_single]
  let z := fourier (T:=T) 1 (θ j)
  change 2-z-(starRingEnd ℂ) z=(‖1-z‖^2:ℝ)
  have hz1 : ‖z‖=1 := by simp [z,fourier_apply,Circle.norm_coe]
  have hmul : z*(starRingEnd ℂ) z=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz1]; norm_num
  have hh := conj_sub_one_mul_one_sub z
  linear_combination -hh-hmul

theorem lowFrequencyResolventLp_eq (K : Cutoff (fun _ : {j : Axis // j≠i.1}=>(1/2:ℝ)) T)
    {lam : ℝ} (hlam : 0<lam) :
    let m := lowFrequencyResolventLp i K hlam
    (lam:ℂ) • m+(1/2:ℂ) • ∑ j : Axis, ((2:ℂ) • m-
      charMul (transversePart i.1 (unitVec j)) m-charMul (transversePart i.1 (-unitVec j)) m)=
      torusCharLp (T:=T) (0 : TorusIndex i.1)-indicatorLp K := by
  dsimp only
  let m := lowFrequencyResolventLp i K hlam
  let A := fun j : Axis=>((2:ℂ) • m-charMul (transversePart i.1 (unitVec j)) m-
    charMul (transversePart i.1 (-unitVec j)) m)
  have ha (j : Axis) :
      (A j : ({j : Axis // j≠i.1}→AddCircle T)→ℂ)=ᵐ[torusMeasure {j : Axis // j≠i.1} T]
      fun θ=>(2-torusChar (transversePart i.1 (unitVec j)) θ-
        torusChar (transversePart i.1 (-unitVec j)) θ)*m θ := by
    filter_upwards [Lp.coeFn_sub ((2:ℂ) • m-charMul (transversePart i.1 (unitVec j)) m)
        (charMul (transversePart i.1 (-unitVec j)) m),
      Lp.coeFn_sub ((2:ℂ) • m) (charMul (transversePart i.1 (unitVec j)) m),
      Lp.coeFn_smul (2:ℂ) m,coeFn_charMul (transversePart i.1 (unitVec j)) m,
      coeFn_charMul (transversePart i.1 (-unitVec j)) m] with θ h1 h2 h3 h4 h5
    dsimp [A] at *
    rw [h1,h2,h3,h4,h5]
    ring
  apply Lp.ext_iff.2
  change ((lam:ℂ) • m+(1/2:ℂ) • ∑ j : Axis,A j : Lp ℂ 2 _) =ᵐ[_] _
  filter_upwards [Lp.coeFn_add ((lam:ℂ) • m) ((1/2:ℂ) • ∑ j : Axis,A j),
    Lp.coeFn_smul (lam:ℂ) m,Lp.coeFn_smul (1/2:ℂ) (∑ j : Axis,A j),
    Lp.coeFn_finsetSum Finset.univ A,ae_all_iff.2 ha,
    (memLp_lowFrequencyResolventMul i K hlam).coeFn_toLp,
    Lp.coeFn_sub (torusCharLp (T:=T) (0 : TorusIndex i.1)) (indicatorLp K),
    (memLp_torusChar (T:=T) (0 : TorusIndex i.1) 2).coeFn_toLp,
    (memLp_indicator_cutoff K).coeFn_toLp] with θ h1 h2 h3 h4 h5 h6 h7 h8 h9
  change torusCharLp (T:=T) (0 : TorusIndex i.1) θ=torusChar 0 θ at h8
  change indicatorLp K θ=K.set.indicator (fun _=>(1:ℂ)) θ at h9
  rw [h1,Pi.add_apply,h2,Pi.smul_apply,h3,Pi.smul_apply,h4,Finset.sum_apply,
    Finset.sum_congr rfl (fun j _=>h5 j),smul_eq_mul,smul_eq_mul,← Finset.sum_mul,
    ← mul_assoc,half_sum_char_eq_denom i θ,← add_mul,h7,Pi.sub_apply,h8,h9,torusChar_zero]
  change ((lam:ℂ)+(denom (fun _=>(1/2:ℝ)) θ:ℂ))*m θ=1-K.set.indicator (fun _=> (1:ℂ)) θ
  rw [show m θ=lowFrequencyResolventMul i K lam θ from h6]
  unfold lowFrequencyResolventMul
  by_cases h : θ∈K.set
  · rw [Set.indicator_of_notMem (show θ∉K.setᶜ by simpa),Set.indicator_of_mem h]
    ring
  · rw [Set.indicator_of_mem (show θ∈K.setᶜ from h),Set.indicator_of_notMem h,sub_zero]
    push_cast
    exact mul_inv_cancel₀ (by exact_mod_cast (show lam+denom (fun _=>(1/2:ℝ)) θ≠0 by
      have hh:=denom_half_nonneg i θ; linarith))

theorem resolvent_lowFreqDrift_eq (K : Cutoff (fun _ : {j : Axis // j≠i.1}=>(1/2:ℝ)) T)
    {lam : ℝ} (hlam : 0<lam) :
    resolvent hlam (realPartLp (lowFreqDrift i K))=
      realPartLp (multiplierField i (lowFrequencyResolventLp i K hlam)) := by
  let m := lowFrequencyResolventLp i K hlam
  have he := congrArg (fun u : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} T)=>
    realPartLp (multiplierField i u)) (lowFrequencyResolventLp_eq i K hlam)
  simp only [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
    multiplierField_add,multiplierField_smul,multiplierField_sum,multiplierField_sub,
    ← translateLpC_multiplierField, map_add,map_sub,realPartLp_real_smul] at he
  change lam • realPartLp (multiplierField i m)+
    realPartLp ((1/2:ℂ) • ∑ j : Axis,((2:ℂ) • multiplierField i m-
      translateLpC (unitVec j) (multiplierField i m)-translateLpC (-unitVec j) (multiplierField i m))) =
      realPartLp (multiplierField i (torusCharLp (T:=T) (0 : TorusIndex i.1)))-realPartLp (multiplierField i (indicatorLp K)) at he
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,realPartLp_real_smul,map_sum] at he
  simp_rw [map_sub,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,realPartLp_real_smul,realPartLp_translate] at he
  apply (shiftedLaplacianEquiv hlam).injective
  rw [shiftedLaplacianEquiv_apply,shiftedLaplacian_resolvent,shiftedLaplacianEquiv_apply]
  change realPartLp (lowFreqDrift i K)=lam • realPartLp (multiplierField i m)+
    laplacianLp (realPartLp (multiplierField i m))
  rw [laplacianLp_apply,lowFreqDrift,multiplierField_sub,map_sub]
  simpa [one_div,realPartLp_real_smul,realPartLp_translate,map_sum] using he.symm

theorem memLp_resolvent_lowFreqDrift (K : Cutoff (fun _ : {j : Axis // j≠i.1}=>(1/2:ℝ)) T)
    {lam : ℝ} (hlam : 0<lam) (p : ℝ≥0) :
    MemLp (resolvent hlam (realPartLp (lowFreqDrift i K))) p (environmentLaw dfix) := by
  rw [resolvent_lowFreqDrift_eq i K hlam]
  exact (hasSubgaussianMGF_realPartLp_multiplierField (i:=i) _).memLp p

theorem resolvent_lowFreqDrift_gradient_eq (K : Cutoff (fun _ : {j : Axis // j≠i.1}=>(1/2:ℝ)) T)
    {lam : ℝ} (hlam : 0<lam) (j : Axis) :
    transLp (unitVec j) (resolvent hlam (realPartLp (lowFreqDrift i K)))-
      resolvent hlam (realPartLp (lowFreqDrift i K))=
      realPartLp (multiplierField i (charMul (transversePart i.1 (unitVec j))
        (lowFrequencyResolventLp i K hlam)-lowFrequencyResolventLp i K hlam)) := by
  rw [resolvent_lowFreqDrift_eq i K hlam,← realPartLp_fieldGrad,fieldGrad_multiplierField]

theorem memLp_resolvent_lowFreqDrift_gradient
    (K : Cutoff (fun _ : {j : Axis // j≠i.1}=>(1/2:ℝ)) T)
    {lam : ℝ} (hlam : 0<lam) (j : Axis) (p : ℝ≥0) :
    MemLp (transLp (unitVec j) (resolvent hlam (realPartLp (lowFreqDrift i K)))-
      resolvent hlam (realPartLp (lowFreqDrift i K)) : EnvL2 dfix) p (environmentLaw dfix) := by
  rw [resolvent_lowFreqDrift_gradient_eq i K hlam j]
  exact (hasSubgaussianMGF_realPartLp_multiplierField (i:=i) _).memLp p

theorem integral_abs_resolvent_lowFreqDrift_pow_le
    (K : Cutoff (fun _ : {j : Axis // j≠i.1}=>(1/2:ℝ)) T)
    {lam : ℝ} (hlam : 0<lam) {k : ℕ} (hk : k≠0) :
    let h := resolvent hlam (realPartLp (lowFreqDrift i K))
    (∫ ω,|h ω|^k ∂environmentLaw dfix)≤
      2*Real.exp (1/2)*(k.factorial:ℝ)*‖h‖^k := by
  dsimp only
  rw [resolvent_lowFreqDrift_eq i K hlam]
  exact integral_abs_realPartLp_multiplierField_pow_le _ hk

theorem integral_abs_resolvent_lowFreqDrift_gradient_pow_le
    (K : Cutoff (fun _ : {j : Axis // j≠i.1}=>(1/2:ℝ)) T)
    {lam : ℝ} (hlam : 0<lam) (j : Axis) {k : ℕ} (hk : k≠0) :
    let g := transLp (unitVec j) (resolvent hlam (realPartLp (lowFreqDrift i K)))-
      resolvent hlam (realPartLp (lowFreqDrift i K))
    (∫ ω,|g ω|^k ∂environmentLaw dfix)≤
      2*Real.exp (1/2)*(k.factorial:ℝ)*‖g‖^k := by
  dsimp only
  rw [resolvent_lowFreqDrift_gradient_eq i K hlam j]
  exact integral_abs_realPartLp_multiplierField_pow_le _ hk

end OrientedLines
