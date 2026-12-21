module
public import OrientedLines.Model.ShiftedLowFrequencyTail

/-! # Second-moment consequence of the low-frequency maximal estimate -/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {dfix R : ℕ} [NeZero R]

theorem lintegral_le_fourthMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w,F w ∂μ)≤(∫⁻ w,F w^4 ∂μ)^((1:ℝ)/4) := by
  have hconj : (4:ℝ).HolderConjugate (4/3) := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hF.aemeasurable (measurable_const (a:=(1:ℝ≥0∞))).aemeasurable
  simpa only [Pi.mul_def,mul_one,ENNReal.one_rpow,lintegral_const,measure_univ,one_mul,ENNReal.rpow_natCast_mul,
    show (4:ℝ)=(4:ℕ) by norm_num,ENNReal.rpow_natCast] using h

theorem exists_shifted_lowFrequency_drift_L2 :
    ∃ C>0, ∀ (R : ℕ) [NeZero R] (i : OrientedAxis dfix) {r : ℝ} (hr : 0<r)
      (σ : ∀ j : OrientedAxis dfix,{k : Axis // k≠j.1}→ℝ)
      (hσ : ∀ j k,0<σ j k) (S : ℝ≥0) (hS : 1≤(S:ℝ)),
      let K := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hr)
      let v := cutoffLowDrift σ K
      (∫⁻ q : ShiftedWalkSpace dfix R,occupationRunningSquare
        (fun z=>v (shiftedTranslate z (q.1.1,q.2)).1 i.1) S q.1.2 ∂shiftedAnnealedLaw dfix R)≤
        ENNReal.ofReal (C*(S:ℝ)*(1+Real.log (1+S/r^2))) := by
  obtain ⟨B,hB,h⟩ := exists_lowFrequency_drift_maximal_bound (dfix:=dfix)
  refine ⟨B^((1:ℝ)/4),by positivity,?_⟩
  intro R _ i r hr σ hσ S hS
  dsimp only
  let K := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hr)
  let K₀ := ballComplCutoff (T:=2*Real.pi)
    (fun _ : {j : Axis // j≠i.1}=>by norm_num : ∀ _ : {j : Axis // j≠i.1},0<(1/2:ℝ)) (inv_pos.mpr hr)
  let f := realPartLp (lowFreqDrift i K₀)
  have hf : Measurable (f : Environment dfix→ℝ) := (Lp.stronglyMeasurable f).measurable
  have hv (ω : Environment dfix) : cutoffLowDrift σ K ω i.1=f ω := by
    simp only [cutoffLowDrift,dif_pos i.2]
    exact congrArg (fun z=>realPartLp z ω) (lowFreqDrift_ballComplCutoff_eq i (hσ i) (fun _=>by norm_num) (inv_pos.mpr hr))
  let F := fun q : Environment dfix×WalkSpace=>occupationRunningSquare (fun z=>f (translate z q.1)) S q.2
  have hF : Measurable F := measurable_annealed_occupationRunningSquare f hf S
  have h₈ := h i (show 0<(r^2)⁻¹ by positivity) S hS
  dsimp only at h₈
  have hsqrt : Real.sqrt ((r^2)⁻¹) = r⁻¹ := by rw [Real.sqrt_inv,Real.sqrt_sq hr.le]
  have h₈' : (∫⁻ q,F q^4 ∂annealedLaw dfix 0)≤ENNReal.ofReal (B*(S:ℝ)^4*(1+Real.log (1+S/r^2))^4) := by
    simpa only [F,K₀,hsqrt,div_eq_mul_inv,mul_comm (r^2)⁻¹] using h₈
  change (∫⁻ q : ShiftedWalkSpace dfix R,occupationRunningSquare
    (fun z=>cutoffLowDrift σ K (translate z q.1.1) i.1) S q.1.2 ∂(annealedLaw dfix 0).prod (cellShiftLaw R))≤_
  simp_rw [hv]
  change (∫⁻ q : ShiftedWalkSpace dfix R,F q.1 ∂(annealedLaw dfix 0).prod (cellShiftLaw R))≤_
  rw [(measurePreserving_fst (μ:=annealedLaw dfix 0) (ν:=cellShiftLaw R)).lintegral_comp hF]
  refine (lintegral_le_fourthMoment _ F hF).trans ((ENNReal.rpow_le_rpow h₈' (by norm_num)).trans_eq ?_)
  have hlog : 0≤1+Real.log (1+(S:ℝ)/r^2) := by
    have := Real.log_nonneg (show 1≤1+(S:ℝ)/r^2 from le_add_of_nonneg_right (by positivity))
    linarith
  rw [ENNReal.ofReal_rpow_of_nonneg (show 0≤B*(S:ℝ)^4*(1+Real.log (1+S/r^2))^4 by positivity) (show (0:ℝ)≤1/4 by norm_num),Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [←Real.rpow_natCast (S:ℝ) 4,←Real.rpow_mul S.coe_nonneg,
    ←Real.rpow_natCast (1+Real.log (1+(S:ℝ)/r^2)) 4,←Real.rpow_mul hlog]
  norm_num

end OrientedLines
