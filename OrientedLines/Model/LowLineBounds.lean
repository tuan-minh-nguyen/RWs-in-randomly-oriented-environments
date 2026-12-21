module

public import OrientedLines.Model.LowLineForms

/-! # Uniform bounds and cancellation for low-frequency line variables -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

theorem norm_sq_low_multiplier_sum (m : (i : OrientedAxis dfix) → TransverseLp i)
    (hm : ∀ i k, (torusCoeff (m i) k).im = 0) :
    ‖∑ i, multiplierLineCoeffs i (m i)‖^2 = ∑ i, ‖m i‖^2 := by
  have hr : ∀ᵐ ω ∂environmentLaw dfix, ((∑ i, multiplierField i (m i)) ω).im = 0 :=
    ae_im_sum_eq_zero univ _ (fun i _ => ae_im_multiplierField_of_real_coeff i (m i) (hm i))
  rw [← (lineField dfix).norm_map,map_sum]
  simp_rw [lineField_multiplierLineCoeffs]
  rw [← map_sum,norm_realPartLp_eq _ hr,norm_sq_sum_multiplierField]

theorem lowLineCoeffs_abs_le {R : ℝ} (hR : 1 ≤ R)
    {a : lp (fun _ : LineIndex dfix => ℝ) 2} (ha : a ∈ lowLineCoeffs dfix R)
    (b : LineIndex dfix) : |a b| ≤ ‖a‖/R := by
  classical
  obtain ⟨m,hm,rfl⟩ := ha
  have hnorm := norm_sq_low_multiplier_sum m (fun i => (hm i).2)
  have hb (i : OrientedAxis dfix) : ‖m i‖ ≤ ‖∑ i, multiplierLineCoeffs i (m i)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hnorm]
    exact Finset.single_le_sum (f:=fun i => ‖m i‖^2) (fun i _ => sq_nonneg _) (mem_univ i)
  have he : (∑ i, multiplierLineCoeffs i (m i)) b = multiplierLineCoeffs b.1 (m b.1) b := by
    rw [lp.coeFn_sum,Finset.sum_apply,Finset.sum_eq_single b.1]
    · intro i _ hi
      exact multiplierLineCoeffs_off_slice i _ (by
        rintro ⟨k,hk⟩
        exact hi (congrArg Sigma.fst hk))
    · simp
  rw [he]
  exact (abs_lowFreq_multiplierLineCoeffs_le_multiplier_norm b.1 hR _ (hm b.1).1 b).trans
    (div_le_div_of_nonneg_right (hb b.1) (by linarith))

theorem lowLineCoeffs_orthogonal_cutoff {R : ℝ} (hR : 0 < R)
    (σ : (i : OrientedAxis dfix) → {j : Axis // j ≠ i.1} → ℝ)
    (hσ : ∀ i j, 0 < σ i j)
    {a : lp (fun _ : LineIndex dfix => ℝ) 2} (ha : a ∈ lowLineCoeffs dfix R)
    (x : Lattice) (k l : Axis) :
    ⟪a, streamLineCoeffs (lineCutoffMultipliers σ hσ (inv_pos.mpr hR)) x k l⟫ = 0 := by
  obtain ⟨m,hm,rfl⟩ := ha
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  apply inner_multiplierLineCoeffs_stream_right_real_eq_zero
  · intro j z
    exact cutLp_coeff_real _ (ballComplCutoff_neg_mem (hσ i) (inv_pos.mpr hR)) j z
  · intro j
    let K := ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr hR)
    filter_upwards [(hm i).1,(memLp_cutMul (σ i) K.measurableSet' K.bound_pos K.le_denom j 2).coeFn_toLp]
      with θ h₁ h₂
    by_cases hz : (R⁻¹)^2 ≤ ∑ j', ‖θ j'‖^2
    · exact Or.inl (h₁ hz)
    · right
      change cutLp K j θ = 0
      rw [cutLp,h₂]
      have hnot : θ ∉ K.set := by
        rw [show K.set = {θ | (R⁻¹)^2 ≤ ∑ j, ‖θ j‖^2} from ballComplCutoff_set _ _]
        exact hz
      simp [cutMul,hnot]

end OrientedLines
