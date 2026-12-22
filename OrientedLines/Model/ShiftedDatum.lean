module

public import OrientedLines.Model.ConstantPairing

/-! # The random shifted datum in the coarse comparison -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem abs_streamEntryLineCoeffs_lowFreq_le (m : StreamMultipliers dfix (2*Real.pi))
    {R B : ℝ} (hR : 1≤R) (hB : 0≤B) (hm : ∀ i j,‖m i j‖≤B)
    (hs : ∀ i j,∀ᵐ θ ∂torusMeasure {k : Axis // k≠i.1} (2*Real.pi), (R⁻¹)^2≤∑ k,‖θ k‖^2 → m i j θ=0)
    (x : Site 3) (k l : Axis) (b : LineIndex dfix) :
    |streamEntryLineCoeffs m x k l b|≤B/R := by
  unfold streamEntryLineCoeffs
  split_ifs with hk hl
  · let i : OrientedAxis dfix := ⟨k,hk⟩
    let j : {j : Axis // j≠i.1} := ⟨l,hl⟩
    have hms : ∀ᵐ θ ∂torusMeasure {k : Axis // k≠i.1} (2*Real.pi), (R⁻¹)^2≤∑ k,‖θ k‖^2 →
        charMul (transversePart k x) (m i j) θ=0 := by
      filter_upwards [hs i j,coeFn_charMul (transversePart k x) (m i j)] with θ hθ hθ' hθ''
      rw [hθ',hθ hθ'',mul_zero]
    have h := abs_lowFreq_multiplierLineCoeffs_le_multiplier_norm i hR (charMul (transversePart k x) (m i j)) hms b
    refine h.trans ?_
    have hnorm : ‖charMul (transversePart k x) (m i j)‖≤‖m i j‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [coeFn_charMul (transversePart k x) (m i j)] with θ hθ
      rw [hθ,norm_mul,norm_torusChar,one_mul]
    exact div_le_div_of_nonneg_right (hnorm.trans (hm i j)) (by positivity)
  · simp; positivity
  · simp; positivity

theorem abs_streamLineCoeffs_lowFreq_le (m : StreamMultipliers dfix (2*Real.pi))
    {R B : ℝ} (hR : 1≤R) (hB : 0≤B) (hm : ∀ i j,‖m i j‖≤B)
    (hs : ∀ i j,∀ᵐ θ ∂torusMeasure {k : Axis // k≠i.1} (2*Real.pi), (R⁻¹)^2≤∑ k,‖θ k‖^2 → m i j θ=0)
    (x : Site 3) (k l : Axis) (b : LineIndex dfix) :
    |streamLineCoeffs m x k l b|≤4*B/R := by
  rw [streamLineCoeffs,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ)),
    lp.coeFn_sub,Pi.sub_apply]
  have h := (abs_sub _ _).trans (add_le_add (abs_streamEntryLineCoeffs_lowFreq_le m hR hB hm hs x l k b)
    (abs_streamEntryLineCoeffs_lowFreq_le m hR hB hm hs x k l b))
  calc
    _ ≤ 2*(B/R+B/R) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

end OrientedLines

namespace OrientedLines.Discrete.Box
open Analysis
variable {d : ℕ} (U : Box d)

theorem sum_abs_mul_euclidean_le {J : Type} [Fintype J] (x y : EuclideanSpace ℝ J) :
    ∑ j,|x j*y j|≤‖x‖*‖y‖ := by
  have h := OrientedLines.sum_mul_le_sqrt_mul_sqrt univ (fun j=>|x j|) (fun j=>|y j|)
    (fun _ _=>abs_nonneg _) (fun _ _=>abs_nonneg _)
  simpa only [abs_mul,sq_abs,←EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _)] using h

theorem sum_abs_plaquettePair_le (U : Box 3) (hU : 0<U.volume)
    (v z : U.EdgeSpace) (hv : ‖v‖≤1) (hz : ‖z‖≤1) :
    (∑ f : ↥U.plaquettes,|(U.faceAOp v) f*(U.faceBOp z) f-(U.faceBOp v) f*(U.faceAOp z) f|)≤18 := by
  have hA := U.norm_faceAOp_le_three hU
  have hB := U.norm_faceBOp_le_three hU
  have hAv := (U.faceAOp.le_opNorm v).trans (mul_le_mul hA hv (norm_nonneg _) (by norm_num))
  have hAz := (U.faceAOp.le_opNorm z).trans (mul_le_mul hA hz (norm_nonneg _) (by norm_num))
  have hBv := (U.faceBOp.le_opNorm v).trans (mul_le_mul hB hv (norm_nonneg _) (by norm_num))
  have hBz := (U.faceBOp.le_opNorm z).trans (mul_le_mul hB hz (norm_nonneg _) (by norm_num))
  calc
    _ ≤ (∑ f : ↥U.plaquettes,(|(U.faceAOp v) f*(U.faceBOp z) f|+|(U.faceBOp v) f*(U.faceAOp z) f|)) :=
      Finset.sum_le_sum fun f _=>abs_sub _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      have h₁ := (sum_abs_mul_euclidean_le (U.faceAOp v) (U.faceBOp z)).trans (mul_le_mul hAv hBz (norm_nonneg _) (by norm_num))
      have h₂ := (sum_abs_mul_euclidean_le (U.faceBOp v) (U.faceAOp z)).trans (mul_le_mul hBv hAz (norm_nonneg _) (by norm_num))
      linarith
end OrientedLines.Discrete.Box

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 1500000 in
/-- The shifted normalized flux datum is a vector of three centered line
forms, with uniform coefficient bounds and exact orthogonality to the fine
stream. The coefficients retain all finite-cell boundary weights. -/
theorem exists_normalized_stream_mean_lineForms_global (U : Box 3) (hU : 0<U.volume) (hsize : ∀ i,0<U.size i)
    (m₀ m : StreamMultipliers dfix (2*Real.pi)) (R S : ℝ) (hR : 1≤R) (hS : 100000000≤S)
    (hm : ∀ i j,‖m i j‖≤2*S)
    (hms : ∀ i j,∀ᵐ θ ∂torusMeasure {k : Axis // k≠i.1} (2*Real.pi), (R⁻¹)^2≤∑ k,‖θ k‖^2 → m i j θ=0)
    (hreal : ∀ i j z,(torusCoeff (m₀ i j) z).im=0)
    (hdisjoint : ∀ i j j',∀ᵐ θ ∂torusMeasure {k : Axis // k≠i.1} (2*Real.pi),m i j θ=0 ∨ m₀ i j' θ=0)
    (s : Axis→ℝ) (hs : ∀ i,1≤s i) (p : Axis→ℝ) (hp : ∑ i,p i^2≤1) :
    ∃ a : Axis→lp (fun _ : LineIndex dfix=>ℝ) 2,
      (∀ i,‖a i‖^2≤1) ∧
      (∀ i b,|a i b|≤1/R) ∧
      (∀ i x j k,⟪a i,streamLineCoeffs m₀ x j k⟫=0) ∧
      (∀ᵐ ω ∂environmentLaw dfix,∀ i,
        (Real.sqrt (s i))⁻¹*U.edgeMean
          (U.streamOp (multiplierPlaquette m ω) (constField (fun j=>p j/Real.sqrt (s j)))) i=
          (144*S)*lineField dfix (a i) ω) := by
  classical
  have hS₀ : 0<S := by linarith
  have hT : 0<144*S := by positivity
  have hR₀ : 0<R := by linarith
  let z := U.weightedEdgeRestrict (constField (fun j=>p j/Real.sqrt (s j)))
  let v := fun i : Axis=>U.weightedEdgeRestrict (constField (Pi.single i 1))
  have hz : ‖z‖≤1 := by
    apply U.norm_weightedEdgeRestrict_const_le_one hsize
    refine (Finset.sum_le_sum (g:=fun i=>p i^2) fun i _=>?_).trans hp
    rw [div_pow,Real.sq_sqrt (by linarith [hs i])]
    exact div_le_self (sq_nonneg _) (hs i)
  have hv (i : Axis) : ‖v i‖≤1 := by
    apply U.norm_weightedEdgeRestrict_const_le_one hsize
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  let t := fun (i : Axis) (f : ↥U.plaquettes)=>(Real.sqrt (s i))⁻¹*
    ((U.faceAOp (v i)) f*(U.faceBOp z) f-(U.faceBOp (v i)) f*(U.faceAOp z) f)
  have ht (i : Axis) : ∑ f,|t i f|≤18 := by
    dsimp only [t]
    simp_rw [abs_mul,abs_of_nonneg (by positivity : 0≤(Real.sqrt (s i))⁻¹),←Finset.mul_sum]
    have h := U.sum_abs_plaquettePair_le hU (v i) z (hv i) hz
    have hi : (Real.sqrt (s i))⁻¹≤1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (hs i))
    exact (mul_le_mul hi h (Finset.sum_nonneg fun _ _=>abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  let g := fun (f : ↥U.plaquettes)=>streamLineCoeffs m f.val.1 f.val.2.1 f.val.2.2
  let a : Axis→lp (fun _ : LineIndex dfix=>ℝ) 2 := fun i=>∑ f,(t i f/(144*S)) • g f
  refine ⟨a,?_,?_,?_,?_⟩
  · intro i
    have hg (f : ↥U.plaquettes) : ‖g f‖≤8*S := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      have h := norm_sq_streamLineCoeffs_le m (V:=(2*S)^2) (sq_nonneg _) (fun i j=>pow_le_pow_left₀ (norm_nonneg _) (hm i j) 2)
        f.val.1 f.val.2.1 f.val.2.2
      exact h.trans_eq (by ring)
    have ha : ‖a i‖≤1 := by
      calc
        _ ≤ ∑ f,‖(t i f/(144*S)) • g f‖ := norm_sum_le _ _
        _ ≤ ∑ f,((8*S)/(144*S))*|t i f| := by
          apply Finset.sum_le_sum
          intro f _
          rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hT]
          refine (mul_le_mul_of_nonneg_left (hg f) (by positivity)).trans_eq ?_
          ring
        _ = ((8*S)/(144*S))*(∑ f,|t i f|) := by rw [Finset.mul_sum]
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left (ht i) (by positivity : 0≤(8*S)/(144*S))
          refine h.trans_eq ?_
          field_simp [hS₀.ne'] <;> norm_num
    nlinarith [norm_nonneg (a i)]
  · intro i b
    have hg (f : ↥U.plaquettes) : |g f b|≤8*S/R := by
      refine (abs_streamLineCoeffs_lowFreq_le m hR (by positivity : 0≤2*S) hm hms
        f.val.1 f.val.2.1 f.val.2.2 b).trans_eq ?_
      ring
    change |(∑ f,(t i f/(144*S)) • g f) b|≤_
    rw [lp.coeFn_sum,Finset.sum_apply]
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    calc
      _ ≤ ∑ f,|(t i f/(144*S))*g f b| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ f,((8*S/R)/(144*S))*|t i f| := by
        apply Finset.sum_le_sum
        intro f _
        rw [abs_mul,abs_div,abs_of_pos hT]
        refine (mul_le_mul_of_nonneg_left (hg f) (by positivity)).trans_eq ?_
        ring
      _ = ((8*S/R)/(144*S))*(∑ f,|t i f|) := by rw [Finset.mul_sum]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (ht i) (by positivity : 0≤(8*S/R)/(144*S))
        refine h.trans_eq ?_
        field_simp [hS₀.ne'] <;> norm_num
  · intro i x j k
    dsimp [a,g]
    rw [sum_inner]
    simp_rw [real_inner_smul_left,inner_streamLineCoeffs_eq_zero_of_disjoint m m₀ hreal hdisjoint,mul_zero,Finset.sum_const_zero]
  · let μ := environmentLaw dfix
    let κ := fun ω=>multiplierPlaquette m ω
    have h₁ : ∀ᵐ ω ∂μ,∀ f : ↥U.plaquettes,lineField dfix (g f) ω=κ ω f.val.1 f.val.2.1 f.val.2.2 :=
      ae_all_iff.2 fun f=>ae_lineField_streamLineCoeffs m f.val.1 f.val.2.1 f.val.2.2
    have h₂ (i : Axis) : ∀ᵐ ω ∂μ,lineField dfix (a i) ω=∑ f,(t i f/(144*S))*lineField dfix (g f) ω := by
      dsimp [a]
      rw [map_sum]
      simp only [map_smul]
      filter_upwards [Lp.coeFn_finsetSum univ (fun f=>(t i f/(144*S)) • lineField dfix (g f)),
        ae_all_iff.2 (fun f : ↥U.plaquettes=>Lp.coeFn_smul (t i f/(144*S)) (lineField dfix (g f)))] with ω hω hω'
      change (∑ f : ↥U.plaquettes,(t i f/(144*S)) • lineField dfix (g f)) ω=∑ f : ↥U.plaquettes,(t i f/(144*S))*lineField dfix (g f) ω
      rw [hω,Finset.sum_apply]
      exact Finset.sum_congr rfl fun f _=>hω' f
    filter_upwards [h₁,ae_all_iff.2 h₂] with ω hω hω' i
    have he : U.edgeMean (U.streamOp (κ ω) (constField (fun j=>p j/Real.sqrt (s j)))) i=
        ⟪v i,U.finiteStreamCLM (κ ω) z⟫ := by
      rw [U.finiteStreamCLM_apply,U.finiteStream_weightedEdgeRestrict hU,U.inner_weightedEdgeRestrict,U.edgeInner_comm,
        U.edgeInner_constField,Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
    rw [he,hω' i]
    simp_rw [hω]
    rw [U.finiteStreamCLM_eq hU]
    simp only [sub_apply,ContinuousLinearMap.comp_apply,inner_sub_right,ContinuousLinearMap.adjoint_inner_right,
      PiLp.inner_apply,U.plaquetteMul_apply,RCLike.inner_apply,RCLike.conj_to_real]
    rw [←Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    dsimp [t]
    field_simp [hS₀.ne']

/-- The corresponding orthogonality restricted to the given cell. -/
theorem exists_normalized_stream_mean_lineForms (U : Box 3) (hU : 0<U.volume) (hsize : ∀ i,0<U.size i)
    (m₀ m : StreamMultipliers dfix (2*Real.pi)) (R S : ℝ) (hR : 1≤R) (hS : 100000000≤S)
    (hm : ∀ i j,‖m i j‖≤2*S)
    (hms : ∀ i j,∀ᵐ θ ∂torusMeasure {k : Axis // k≠i.1} (2*Real.pi), (R⁻¹)^2≤∑ k,‖θ k‖^2 → m i j θ=0)
    (hreal : ∀ i j z,(torusCoeff (m₀ i j) z).im=0)
    (hdisjoint : ∀ i j j',∀ᵐ θ ∂torusMeasure {k : Axis // k≠i.1} (2*Real.pi),m i j θ=0 ∨ m₀ i j' θ=0)
    (s : Axis→ℝ) (hs : ∀ i,1≤s i) (p : Axis→ℝ) (hp : ∑ i,p i^2≤1) :
    ∃ a : Axis→lp (fun _ : LineIndex dfix=>ℝ) 2,
      (∀ i,‖a i‖^2≤1) ∧
      (∀ i b,|a i b|≤1/R) ∧
      (∀ i (f : ↥U.plaquettes),⟪a i,streamLineCoeffs m₀ f.val.1 f.val.2.1 f.val.2.2⟫=0) ∧
      (∀ᵐ ω ∂environmentLaw dfix,∀ i,
        (Real.sqrt (s i))⁻¹*U.edgeMean
          (U.streamOp (multiplierPlaquette m ω) (constField (fun j=>p j/Real.sqrt (s j)))) i=
          (144*S)*lineField dfix (a i) ω) := by
  obtain ⟨a,ha,hb,hc,hd⟩ := exists_normalized_stream_mean_lineForms_global U hU hsize m₀ m R S hR hS hm hms hreal hdisjoint s hs p hp
  exact ⟨a,ha,hb,fun i f=>hc i f.val.1 f.val.2.1 f.val.2.2,hd⟩

end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- The three forms for the actual difference of two radial cutoffs. -/
theorem exists_band_mean_lineForms_global (U : Box 3) (hU : 0<U.volume) (hsize : ∀ i,0<U.size i)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ) (hσ : ∀ i j,0<σ i j)
    (R L S : ℝ) (hR : 1≤R) (hRL : R≤L) (hS : 100000000≤S)
    (s : Axis→ℝ) (hs : ∀ i,1≤s i) (p : Axis→ℝ) (hp : ∑ i,p i^2≤1) :
    let KR := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr (show 0<R by linarith))
    let KL := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr (show 0<L by linarith))
    let m₀ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KR i) j
    let m₁ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KL i) j
    (∀ i j,‖m₀ i j‖≤S) → (∀ i j,‖m₁ i j‖≤S) →
    ∃ a : Axis→lp (fun _ : LineIndex dfix=>ℝ) 2,
      (∀ i,‖a i‖^2≤1) ∧
      (∀ i b,|a i b|≤1/R) ∧
      (∀ i x j k,⟪a i,streamLineCoeffs m₀ x j k⟫=0) ∧
      (∀ᵐ ω ∂environmentLaw dfix,∀ i,
        (Real.sqrt (s i))⁻¹*U.edgeMean
          (U.streamOp (multiplierPlaquette (m₁-m₀) ω) (constField (fun j=>p j/Real.sqrt (s j)))) i=
          (144*S)*lineField dfix (a i) ω) := by
  dsimp only
  intro hm₀ hm₁
  have hR₀ : 0<R := by linarith
  have hL₀ : 0<L := by linarith
  let KR := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr hR₀)
  let KL := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr hL₀)
  let m₀ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KR i) j
  let m₁ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KL i) j
  let m := m₁-m₀
  have hm (i j) : ‖m i j‖≤2*S := (norm_sub_le _ _).trans (by linarith [hm₀ i j,hm₁ i j])
  have hms (i j) := ae_cutLp_band_support (hσ i) hR₀ hL₀ hRL j
  have hreal (i j) z : (torusCoeff (m₀ i j) z).im=0 :=
    cutLp_coeff_real _ (ballComplCutoff_neg_mem (hσ i) (inv_pos.mpr hR₀)) j z
  have hdisjoint (i : OrientedAxis dfix) (j j' : {j : Axis // j≠i.1}) :
      ∀ᵐ θ ∂torusMeasure {k : Axis // k≠i.1} (2*Real.pi),m i j θ=0 ∨ m₀ i j' θ=0 := by
    filter_upwards [hms i j,(memLp_cutMul (σ i) (KR i).measurableSet' (KR i).bound_pos (KR i).le_denom j' 2).coeFn_toLp] with θ hθ hθ'
    by_cases h : (R⁻¹)^2≤∑ k,‖θ k‖^2
    · exact Or.inl (hθ h)
    · apply Or.inr
      rw [show m₀ i j' θ=_ from hθ',cutMul,Set.indicator_of_notMem]
      simpa [KR] using h
  exact exists_normalized_stream_mean_lineForms_global U hU hsize m₀ m R S hR hS hm hms hreal hdisjoint s hs p hp

/-- The radial cutoff forms restricted to the given cell. -/
theorem exists_band_mean_lineForms (U : Box 3) (hU : 0<U.volume) (hsize : ∀ i,0<U.size i)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ) (hσ : ∀ i j,0<σ i j)
    (R L S : ℝ) (hR : 1≤R) (hRL : R≤L) (hS : 100000000≤S)
    (s : Axis→ℝ) (hs : ∀ i,1≤s i) (p : Axis→ℝ) (hp : ∑ i,p i^2≤1) :
    let KR := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr (show 0<R by linarith))
    let KL := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr (show 0<L by linarith))
    let m₀ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KR i) j
    let m₁ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KL i) j
    (∀ i j,‖m₀ i j‖≤S) → (∀ i j,‖m₁ i j‖≤S) →
    ∃ a : Axis→lp (fun _ : LineIndex dfix=>ℝ) 2,
      (∀ i,‖a i‖^2≤1) ∧
      (∀ i b,|a i b|≤1/R) ∧
      (∀ i (f : ↥U.plaquettes),⟪a i,streamLineCoeffs m₀ f.val.1 f.val.2.1 f.val.2.2⟫=0) ∧
      (∀ᵐ ω ∂environmentLaw dfix,∀ i,
        (Real.sqrt (s i))⁻¹*U.edgeMean
          (U.streamOp (multiplierPlaquette (m₁-m₀) ω) (constField (fun j=>p j/Real.sqrt (s j)))) i=
          (144*S)*lineField dfix (a i) ω) := by
  dsimp only
  intro hm₀ hm₁
  obtain ⟨a,ha,hb,hc,hd⟩ := exists_band_mean_lineForms_global U hU hsize σ hσ R L S hR hRL hS s hs p hp hm₀ hm₁
  exact ⟨a,ha,hb,fun i f=>hc i f.val.1 f.val.2.1 f.val.2.2,hd⟩

/-- The polynomial expression for the normalized shift and the shifted datum. -/
noncomputable def meanShiftPolynomial (S : ℝ) : (Axis⊕Axis)→MvPolynomial Axis ℝ :=
  Sum.elim (fun _=>0) (fun i=>C (-(144*S))*X i)

noncomputable def shiftedDatumPolynomial (S : ℝ) (p q : Axis→ℝ) : (Axis⊕Axis)→MvPolynomial Axis ℝ :=
  fun i=>C (Sum.elim p q i)+meanShiftPolynomial S i

theorem meanShiftPolynomial_degree (S : ℝ) (i : Axis⊕Axis) :
    (meanShiftPolynomial S i).totalDegree≤1 := by
  cases i with
  | inl j => simp [meanShiftPolynomial]
  | inr j =>
    change (C (-(144*S))*X j).totalDegree≤1
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,totalDegree_X,zero_add]

theorem shiftedDatumPolynomial_degree (S : ℝ) (p q : Axis→ℝ) (i : Axis⊕Axis) :
    (shiftedDatumPolynomial S p q i).totalDegree≤1 := by
  refine (totalDegree_add _ _).trans ?_
  rw [totalDegree_C,max_eq_right (Nat.zero_le _)]
  exact meanShiftPolynomial_degree S i

theorem coeffAbsSum_meanShiftPolynomial_le (S : ℝ) (hS : 100000000≤S) (i : Axis⊕Axis) :
    coeffAbsSum (meanShiftPolynomial S i)≤144*S := by
  cases i with
  | inl j => simp [meanShiftPolynomial,coeffAbsSum]; linarith
  | inr j =>
    simp only [meanShiftPolynomial,Sum.elim_inr,coeffAbsSum_C_mul,abs_neg,abs_of_nonneg (by linarith : 0≤144*S)]
    rw [MvPolynomial.X,coeffAbsSum_monomial,abs_one,mul_one]

theorem coeffAbsSum_shiftedDatumPolynomial_le (S : ℝ) (hS : 100000000≤S) (p q : Axis→ℝ)
    (hc : (∑ i,p i^2)+(∑ i,q i^2)≤1) (i : Axis⊕Axis) :
    coeffAbsSum (shiftedDatumPolynomial S p q i)≤S^2 := by
  have hp : ∑ i,p i^2≤1 := by linarith [Finset.sum_nonneg (s:=(Finset.univ:Finset Axis)) (fun i _=>sq_nonneg (q i))]
  have hq : ∑ i,q i^2≤1 := by linarith [Finset.sum_nonneg (s:=(Finset.univ:Finset Axis)) (fun i _=>sq_nonneg (p i))]
  have h (i : Axis⊕Axis) : |Sum.elim p q i|≤1 := by
    cases i with
    | inl i =>
      have hi := (Finset.single_le_sum (s:=Finset.univ) (f:=fun i=>p i^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)).trans hp
      simp only [Sum.elim_inl]
      nlinarith [sq_abs (p i),abs_nonneg (p i)]
    | inr i =>
      have hi := (Finset.single_le_sum (s:=Finset.univ) (f:=fun i=>q i^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)).trans hq
      simp only [Sum.elim_inr]
      nlinarith [sq_abs (q i),abs_nonneg (q i)]
  refine (coeffAbsSum_add_le _ _).trans ?_
  change coeffAbsSum (monomial 0 (Sum.elim p q i) : MvPolynomial Axis ℝ)+_≤_
  rw [coeffAbsSum_monomial]
  have h' := add_le_add (h i) (coeffAbsSum_meanShiftPolynomial_le S hS i)
  exact h'.trans (by nlinarith)
end OrientedLines
