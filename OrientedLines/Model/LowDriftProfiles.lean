module

public import OrientedLines.Model.CellPotentialComparison
public import OrientedLines.Model.ProfileSquare
public import OrientedLines.Model.ConstantPairing

/-! # Low-frequency drift profiles and cell maximum moments -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


open scoped Topology

/-- The scaled low-frequency indicator has norm at most one and is supported
in the disk missing from the stream. -/
theorem scaledLowDrift_multiplier_bound (i : OrientedAxis dfix)
    {σ : {j : Axis // j≠i.1}→ℝ} (hσ : ∀ j,0<σ j) {R : ℝ} (hR : 1≤R) :
    let K := ballComplCutoff (T:=2*Real.pi) hσ (inv_pos.mpr (zero_lt_one.trans_le hR))
    let m := (R:ℂ) • (torusCharLp (T:=2*Real.pi) (0 : TorusIndex i.1)-indicatorLp K)
    ‖m‖≤1 ∧ ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
      (R⁻¹)^2≤∑ j,‖θ j‖^2→m θ=0 := by
  dsimp only
  let K := ballComplCutoff (T:=2*Real.pi) hσ (inv_pos.mpr (zero_lt_one.trans_le hR))
  let m₀ := torusCharLp (T:=2*Real.pi) (0 : TorusIndex i.1)-indicatorLp K
  let m := (R:ℂ) • m₀
  have hmass : (torusMeasure {j : Axis // j≠i.1} (2*Real.pi)).real K.setᶜ=
      (R⁻¹)^2/(4*Real.pi) := by
    have hh := cutoff_compl_measure_real (card_transverse_axes i.1)
      (sq_pos_of_pos (by positivity : 0<R⁻¹)) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR))
    simpa only [K,ballComplCutoff_set,Real.sqrt_sq (by positivity : 0≤R⁻¹)] using hh
  have hnorm : ‖m₀‖^2=(R⁻¹)^2/(4*Real.pi) := by
    have hh := norm_sq_realLowFreqDrift (i:=i) K (ballComplCutoff_neg_mem hσ _)
    rw [norm_realPartLp_eq _ (ae_im_lowFreqDrift_eq_zero K (ballComplCutoff_neg_mem hσ _)),
      lowFreqDrift,norm_multiplierField_eq,hmass] at hh
    exact hh
  refine ⟨?_,?_⟩
  · change ‖m‖≤1
    have hN : ‖m‖^2=(4*Real.pi)⁻¹ := by
      rw [show m=(R:ℂ) • m₀ from rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0≤R),mul_pow,hnorm]
      field_simp
    have hh := inv_le_one_of_one_le₀ (show 1≤4*Real.pi by linarith [Real.pi_gt_three])
    nlinarith only [hN,hh,norm_nonneg m]
  · filter_upwards [Lp.coeFn_smul (R:ℂ) m₀,
      Lp.coeFn_sub (torusCharLp (T:=2*Real.pi) (0 : TorusIndex i.1)) (indicatorLp K),
      (memLp_torusChar (T:=2*Real.pi) (0 : TorusIndex i.1) 2).coeFn_toLp,
      (memLp_indicator_cutoff K).coeFn_toLp] with θ h1 h2 h3 h4 hθ
    change m θ=0
    rw [show m θ=_ from h1,Pi.smul_apply,smul_eq_mul,show m₀ θ=_ from h2,
      Pi.sub_apply,torusCharLp,h3,indicatorLp,h4,torusChar_zero]
    have hmem : θ∈K.set := by simpa only [K,ballComplCutoff_set,Set.mem_setOf_eq] using hθ
    rw [Set.indicator_of_mem hmem,sub_self,mul_zero]

/-- The scaled low-frequency drift has normalized Taylor coefficients with
exact orthogonality to the actual fine stream. -/
theorem exists_ae_scaled_low_drift_profiles (e : ℕ ≃ ℕ×ℕ×ℕ)
    (U : Box 3) {R : ℝ} (hR : 1≤R) (hsize : ∀ i,(U.size i:ℝ)≤R)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) (i : OrientedAxis dfix) :
    let KR := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr (zero_lt_one.trans_le hR))
    let m₀ := lineCutoffMultipliers σ hσ (inv_pos.mpr (zero_lt_one.trans_le hR))
    ∃ (a : ℕ→lp (fun _ : LineIndex dfix=>ℝ) 2) (w : ℕ→↥U.vertices→ℝ),
      (∀ n, ‖a n‖^2≤1) ∧ (∀ n b,|a n b|≤1/R) ∧
      (∀ n x l r,⟪a n,streamLineCoeffs m₀ x l r⟫=0) ∧
      (∀ n x,|w n x|≤1) ∧
      ∀ x : ↥U.vertices, ∀ᵐ ω ∂environmentLaw dfix,
        HasSum (fun n=>lineProfileWeight e n*w n x*lineField dfix (a n) ω)
          (R*cutoffLowDrift σ KR (translate x.val ω) i.1) := by
  dsimp only
  let hR₀ := zero_lt_one.trans_le hR
  let KR := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hR₀)
  let m₀ := lineCutoffMultipliers σ hσ (inv_pos.mpr hR₀)
  let m := (R:ℂ) • (torusCharLp (T:=2*Real.pi) (0 : TorusIndex i.1)-indicatorLp (KR i))
  let e' : Fin 2 ≃ {j : Axis // j≠i.1} := Fintype.equivOfCardEq (by simp [card_transverse_axes])
  have hreal (j) k : (torusCoeff (m₀ i j) k).im=0 :=
    cutLp_coeff_real _ (ballComplCutoff_neg_mem (hσ i) (inv_pos.mpr hR₀)) j k
  have hhigh (j : {j : Axis // j≠i.1}) : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
      ∑ k,‖θ k‖^2<(R⁻¹)^2→m₀ i j θ=0 := by
    filter_upwards [(memLp_cutMul (σ i) (KR i).measurableSet' (KR i).bound_pos (KR i).le_denom j 2).coeFn_toLp]
      with θ hθ hθ'
    rw [show m₀ i j θ=_ from hθ,cutMul,Set.indicator_of_notMem]
    simpa only [KR,ballComplCutoff_set,Set.mem_setOf_eq] using not_le_of_gt hθ'
  have hmb := scaledLowDrift_multiplier_bound i (hσ i) hR
  obtain ⟨a,w,ha,hb,hc,hw,hf⟩ := exists_global_line_profile_expansion_on_box e m₀ U R hR hsize
    i e' m hmb.1 hmb.2 hreal hhigh
  refine ⟨a,w,ha,hb,hc,hw,?_⟩
  intro x
  let g := fun n=>(lineProfileWeight e n*w n x) • lineField dfix (a n)
  have hg : Summable (fun n=>‖g n‖) := (hasSum_lineProfileWeight e).summable.of_nonneg_of_le
    (fun _=>norm_nonneg _) (fun n=>by
      dsimp [g]
      rw [norm_smul,Real.norm_eq_abs,abs_mul,(lineField dfix).norm_map,
        abs_of_pos (lineProfileWeight_pos e n)]
      have hn : ‖a n‖≤1 := by nlinarith only [ha n,norm_nonneg (a n)]
      exact (mul_le_of_le_one_right (mul_nonneg (lineProfileWeight_pos e n).le (abs_nonneg _))
        hn).trans (mul_le_of_le_one_right (lineProfileWeight_pos e n).le (hw n x)))
  have h := Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hg)
  rw [(hf x).tsum_eq] at h
  have hscale := ae_realPartLp_scaled_multiplier i x.val
    (torusCharLp (T:=2*Real.pi) (0 : TorusIndex i.1)-indicatorLp (KR i)) R
  have htr := coeFn_transLp x.val (realPartLp (lowFreqDrift i (KR i)))
  rw [← realPartLp_translate] at htr
  filter_upwards [h,hscale,htr,ae_all_iff.2 (fun n=>Lp.coeFn_smul
    (lineProfileWeight e n*w n x) (lineField dfix (a n)))] with ω hω h1 h2 hn
  have he : (realPartLp (translateLpC x.val (multiplierField i m))) ω=
      R*cutoffLowDrift σ KR (translate x.val ω) i.1 := by
    rw [show _ = _ from h1,show realPartLp (translateLpC x.val
      (multiplierField i (torusCharLp (T:=2*Real.pi) (0 : TorusIndex i.1)-indicatorLp (KR i)))) ω =
        realPartLp (lowFreqDrift i (KR i)) (translate x.val ω) from h2]
    simp [cutoffLowDrift,i.property]
  rw [he] at hω
  exact hω.congr_fun (fun n=>by simpa only [g,Pi.smul_apply,smul_eq_mul] using (hn n).symm)

end OrientedLines

