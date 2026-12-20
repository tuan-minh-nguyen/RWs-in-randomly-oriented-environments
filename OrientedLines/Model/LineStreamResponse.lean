module

public import OrientedLines.Model.MultiplierCoefficients
public import OrientedLines.Model.StreamCoefficients
public import OrientedLines.Discrete.PlaquetteOperator
public import OrientedLines.Analysis.CountableSeries
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Line coefficients of the stationary stream

The coefficients of the actual finite-cell plaquette stream, their exact
second moments, and the verification of (Lb) for cutoff line streams.
-/

@[expose] public section
open MeasureTheory Set OrientedLines.Analysis
open scoped ENNReal NNReal RealInnerProductSpace

namespace OrientedLines
open Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]

/-- The Fourier multipliers for the entries on one oriented axis. -/
abbrev StreamMultipliers (dfix : ℕ) (T : ℝ) [Fact (0 < T)] :=
  ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)

noncomputable def streamEntryLineCoeffs (m : StreamMultipliers dfix T)
    (x : Site 3) (k l : Axis) : lp (fun _ : LineIndex dfix => ℝ) 2 :=
  if hk : (k : ℕ) < dfix then
    if hl : l ≠ k then
      multiplierLineCoeffs ⟨k,hk⟩ (charMul (transversePart k x) (m ⟨k,hk⟩ ⟨l,hl⟩))
    else 0
  else 0

noncomputable def streamLineCoeffs (m : StreamMultipliers dfix T)
    (x : Site 3) (k l : Axis) : lp (fun _ : LineIndex dfix => ℝ) 2 :=
  (2:ℝ) • (streamEntryLineCoeffs m x l k - streamEntryLineCoeffs m x k l)

theorem ae_lineField_streamEntryLineCoeffs (m : StreamMultipliers dfix T)
    (x : Site 3) (k l : Axis) :
    (lineField dfix (streamEntryLineCoeffs m x k l) : Environment dfix → ℝ) =ᵐ[environmentLaw dfix]
      fun ω => streamEntry' (fun i j => multiplierField i (m i j)) k l (translate x ω) := by
  by_cases hk : (k : ℕ) < dfix
  · by_cases hl : l ≠ k
    · rw [streamEntryLineCoeffs,dif_pos hk,dif_pos hl,lineField_multiplierLineCoeffs,
        ← translateLpC_multiplierField]
      filter_upwards [coeFn_realPartLp (translateLpC x (multiplierField ⟨k,hk⟩ (m ⟨k,hk⟩ ⟨l,hl⟩))),
        Lp.coeFn_compMeasurePreserving (multiplierField ⟨k,hk⟩ (m ⟨k,hk⟩ ⟨l,hl⟩))
          (measurePreserving_translate x)] with ω h₁ h₂
      rw [h₁,streamEntry',dif_pos hk,dif_pos hl]
      change translateLpC x (multiplierField ⟨k,hk⟩ (m ⟨k,hk⟩ ⟨l,hl⟩)) ω =
        multiplierField ⟨k,hk⟩ (m ⟨k,hk⟩ ⟨l,hl⟩) (translate x ω) at h₂
      rw [h₂]
    · rw [streamEntryLineCoeffs,dif_pos hk,dif_neg hl,map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 (environmentLaw dfix)] with ω hω
      rw [streamEntry',dif_pos hk,dif_neg hl]
      exact hω
  · rw [streamEntryLineCoeffs,dif_neg hk,map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (environmentLaw dfix)] with ω hω
    rw [streamEntry',dif_neg hk]
    exact hω

theorem ae_lineField_streamLineCoeffs (m : StreamMultipliers dfix T)
    (x : Site 3) (k l : Axis) :
    (lineField dfix (streamLineCoeffs m x k l) : Environment dfix → ℝ) =ᵐ[environmentLaw dfix]
      fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ω x k l := by
  rw [streamLineCoeffs,map_smul,map_sub]
  filter_upwards [Lp.coeFn_smul (2:ℝ) (lineField dfix (streamEntryLineCoeffs m x l k) -
      lineField dfix (streamEntryLineCoeffs m x k l)),
    Lp.coeFn_sub (lineField dfix (streamEntryLineCoeffs m x l k))
      (lineField dfix (streamEntryLineCoeffs m x k l)),
    ae_lineField_streamEntryLineCoeffs m x l k,ae_lineField_streamEntryLineCoeffs m x k l]
    with ω h₁ h₂ h₃ h₄
  rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄]
  rfl

theorem norm_sq_streamLineCoeffs_eq (m : StreamMultipliers dfix T)
    (x : Site 3) (k l : Axis) :
    ‖streamLineCoeffs m x k l‖^2 =
      ∫ ω, (streamCoeff (fun i j => multiplierField i (m i j)) k l ω)^2 ∂environmentLaw dfix := by
  let e : Environment dfix ≃ᵐ Environment dfix :=
    { toFun := translate x
      invFun := translate (-x)
      left_inv := translate_neg_translate x
      right_inv := fun ω => by simpa only [neg_neg] using translate_neg_translate (-x) ω
      measurable_toFun := measurable_translate x
      measurable_invFun := measurable_translate (-x) }
  rw [← (lineField dfix).norm_map, ← real_inner_self_eq_norm_sq, L2.inner_def]
  calc
    _ = ∫ ω, (stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ω x k l)^2
        ∂environmentLaw dfix := by
      apply integral_congr_ae
      filter_upwards [ae_lineField_streamLineCoeffs m x k l] with ω hω
      rw [hω]
      simp [pow_two]
    _ = _ := (measurePreserving_translate (dfix := dfix) x).integral_comp
      e.measurableEmbedding
      (fun ω => (streamCoeff (fun i j => multiplierField i (m i j)) k l ω)^2)

theorem sum_sq_lineCoeffs_le (a : lp (fun _ : LineIndex dfix => ℝ) 2)
    (s : Finset (LineIndex dfix)) : ∑ b ∈ s, (a b)^2 ≤ ‖a‖^2 := by
  have hs : HasSum (fun b => (a b)^2) (‖a‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      (lp.hasSum_norm (p := (2:ℝ≥0∞)) (by norm_num) a)
  exact hs.summable.sum_le_tsum s (fun _ _ => sq_nonneg _) |>.trans_eq hs.tsum_eq

theorem line_stream_operator_bound (m : StreamMultipliers dfix T) (U : Box 3)
    (hU : 0 < U.volume) {ν : ℝ} (hν : 1 ≤ ν) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ k l : Axis, ∫ ω, (streamCoeff (fun i j => multiplierField i (m i j)) k l ω)^2
      ∂environmentLaw dfix ≤ M)
    (s : Finset (LineIndex dfix)) (z : U.ResponseSpace) :
    let L := fun b => U.responseCoefficient ν (fun x k l => streamLineCoeffs m x k l b)
    ∑ b ∈ s, (‖L b z‖^2 + ‖ContinuousLinearMap.adjoint (L b) z‖^2) ≤ 144*M*‖z‖^2 := by
  dsimp only
  have hh := U.sum_norm_sq_responseCoefficient_le hU hν s
    (fun b x k l => streamLineCoeffs m x k l b) hM (fun p => by
      apply (sum_sq_lineCoeffs_le _ s).trans
      rw [norm_sq_streamLineCoeffs_eq]
      exact h _ _) z
  norm_num at hh
  exact hh

theorem hasSum_lineField (a : lp (fun _ : LineIndex dfix => ℝ) 2) :
    HasSum (fun b => a b • lineLp b) (lineField dfix a) := by
  simpa only [lineField, LinearIsometry.toSpanSingleton_apply] using
    (orthonormal_lineLp (dfix := dfix)).orthogonalFamily.hasSum_linearIsometry a

theorem hasSum_streamLineCoeffs (m : StreamMultipliers dfix T)
    (x : Site 3) (k l : Axis) :
    HasSum (fun b => streamLineCoeffs m x k l b • lineLp b)
      (lineField dfix (streamLineCoeffs m x k l)) := hasSum_lineField _

end OrientedLines

namespace OrientedLines
open Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)] (i : OrientedAxis dfix)

theorem ae_im_multiplierField_of_real_coeff
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (h : ∀ k, (torusCoeff m k).im = 0) :
    ∀ᵐ ω ∂environmentLaw dfix, (multiplierField i m ω).im = 0 :=
  ae_im_sliceField_eq_zero (torusCoeff m) h

theorem abs_multiplierLineCoeffs_le_of_support
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (hreal : ∀ k, (torusCoeff m k).im = 0)
    {S : Set ({j : Axis // j ≠ i.1} → AddCircle T)} (hS : MeasurableSet S)
    (hm : ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} T, θ ∉ S → m θ = 0)
    (b : LineIndex dfix) :
    |multiplierLineCoeffs i m b| ≤
      Real.sqrt ((torusMeasure {j : Axis // j ≠ i.1} T).real S) * ‖multiplierLineCoeffs i m‖ := by
  rw [norm_multiplierLineCoeffs, norm_realPartLp_eq _ (ae_im_multiplierField_of_real_coeff i m hreal),
    norm_multiplierField_eq]
  by_cases hb : b ∈ range (sliceIndex i)
  · obtain ⟨k,rfl⟩ := hb
    rw [multiplierLineCoeffs_slice]
    exact (Complex.abs_re_le_norm _).trans (torusCoeff_norm_le_of_support m hS hm k)
  · rw [multiplierLineCoeffs_off_slice i m hb, abs_zero]
    positivity

theorem inner_multiplierLineCoeffs_charMul_disjoint
    (m n : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (hm : ∀ k, (torusCoeff m k).im = 0)
    (hn : ∀ k, (torusCoeff n k).im = 0)
    (h : ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} T, m θ = 0 ∨ n θ = 0)
    (x : Site 3) :
    ⟪multiplierLineCoeffs i m,multiplierLineCoeffs i (charMul (transversePart i.1 x) n)⟫ = 0 := by
  apply inner_multiplierLineCoeffs_disjoint
  · exact ae_im_multiplierField_of_real_coeff i m hm
  · rw [← translateLpC_multiplierField]
    exact ae_im_translateLpC x _ (ae_im_multiplierField_of_real_coeff i n hn)
  · filter_upwards [h, coeFn_charMul (transversePart i.1 x) n] with θ hθ hmul
    rcases hθ with hθ | hθ
    · exact Or.inl hθ
    · exact Or.inr (by rw [hmul,hθ,mul_zero])

theorem inner_multiplierLineCoeffs_streamEntry_eq_zero
    (m : StreamMultipliers dfix T)
    (a : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (ha : ∀ k, (torusCoeff a k).im = 0)
    (hm : ∀ j k, (torusCoeff (m i j) k).im = 0)
    (h : ∀ j, ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} T, a θ = 0 ∨ m i j θ = 0)
    (x : Site 3) (k l : Axis) :
    ⟪multiplierLineCoeffs i a,streamEntryLineCoeffs m x k l⟫ = 0 := by
  unfold streamEntryLineCoeffs
  split_ifs with hk hl
  · let j : OrientedAxis dfix := ⟨k,hk⟩
    by_cases hij : i = j
    · subst i
      exact inner_multiplierLineCoeffs_charMul_disjoint j a (m j ⟨l,hl⟩) ha (hm _) (h _) x
    · exact inner_multiplierLineCoeffs_other_axis i j hij a _
  · exact inner_zero_right _
  · exact inner_zero_right _

theorem inner_multiplierLineCoeffs_stream_eq_zero
    (m : StreamMultipliers dfix T)
    (a : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (ha : ∀ k, (torusCoeff a k).im = 0)
    (hm : ∀ j k, (torusCoeff (m i j) k).im = 0)
    (h : ∀ j, ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} T, a θ = 0 ∨ m i j θ = 0)
    (x : Site 3) (k l : Axis) :
    ⟪multiplierLineCoeffs i a,streamLineCoeffs m x k l⟫ = 0 := by
  rw [streamLineCoeffs,real_inner_smul_right,inner_sub_right,
    inner_multiplierLineCoeffs_streamEntry_eq_zero i m a ha hm h,
    inner_multiplierLineCoeffs_streamEntry_eq_zero i m a ha hm h]
  ring

end OrientedLines

namespace OrientedLines
open Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]

theorem norm_streamEntryLineCoeffs_le (m : StreamMultipliers dfix T) {V : ℝ}
    (hV : 0 ≤ V) (h : ∀ i j, ‖m i j‖^2 ≤ V) (x : Site 3) (k l : Axis) :
    ‖streamEntryLineCoeffs m x k l‖ ≤ Real.sqrt V := by
  unfold streamEntryLineCoeffs
  split_ifs with hk hl
  · rw [norm_multiplierLineCoeffs, ← translateLpC_multiplierField]
    apply (norm_realPartLp_le _).trans
    rw [(translateLpC x).norm_map,norm_multiplierField_eq]
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt hV]; exact h _ _)
  · simp
  · simp

theorem norm_sq_streamLineCoeffs_le (m : StreamMultipliers dfix T) {V : ℝ}
    (hV : 0 ≤ V) (h : ∀ i j, ‖m i j‖^2 ≤ V) (x : Site 3) (k l : Axis) :
    ‖streamLineCoeffs m x k l‖^2 ≤ 16*V := by
  have hnorm : ‖streamLineCoeffs m x k l‖ ≤ 4*Real.sqrt V := by
    rw [streamLineCoeffs,norm_smul,show ‖(2:ℝ)‖ = 2 by norm_num]
    have h₁ := norm_sub_le (streamEntryLineCoeffs m x l k) (streamEntryLineCoeffs m x k l)
    linarith [norm_streamEntryLineCoeffs_le m hV h x l k, norm_streamEntryLineCoeffs_le m hV h x k l]
  have hh := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow,Real.sq_sqrt hV] at hh
  nlinarith only [hh]

theorem line_stream_operator_bound_of_norm (m : StreamMultipliers dfix T) (U : Box 3)
    (hU : 0 < U.volume) {ν : ℝ} (hν : 1 ≤ ν) {V : ℝ} (hV : 0 ≤ V)
    (h : ∀ i j, ‖m i j‖^2 ≤ V) (s : Finset (LineIndex dfix)) (z : U.ResponseSpace) :
    let L := fun b => U.responseCoefficient ν (fun x k l => streamLineCoeffs m x k l b)
    ∑ b ∈ s, (‖L b z‖^2 + ‖ContinuousLinearMap.adjoint (L b) z‖^2) ≤ 2304*V*‖z‖^2 := by
  have hh := line_stream_operator_bound m U hU hν (M := 16*V) (by positivity)
    (fun k l => by rw [← norm_sq_streamLineCoeffs_eq m 0 k l]; exact norm_sq_streamLineCoeffs_le m hV h 0 k l) s z
  simpa only [show 144*(16*V) = 2304*V by ring] using hh

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem cutoff_stream_operator_bound (U : Box 3) (hU : 0 < U.volume) {ν : ℝ}
    (hν : 1 ≤ ν) (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    {s a : ℝ} (hσ : ∀ i j, 1 ≤ σ i j) (hs : ∀ i j, σ i j ≤ s)
    (hs0 : 0 ≤ s) (ha : 0 < a) (ha1 : a ≤ 1) (S : Finset (LineIndex dfix)) (z : U.ResponseSpace) :
    let K := fun i => ballComplCutoff (T := 2*Real.pi)
      (fun j => zero_lt_one.trans_le (hσ i j)) (Real.sqrt_pos.2 ha)
    let m := fun i j => cutLp (K i) j
    let L := fun b => U.responseCoefficient ν (fun x k l => streamLineCoeffs m x k l b)
    ∑ b ∈ S, (‖L b z‖^2 + ‖ContinuousLinearMap.adjoint (L b) z‖^2) ≤
      2304*s*(Real.pi⁻¹ * Real.log (1/a) + Real.pi^2)*‖z‖^2 := by
  dsimp only
  let K := fun i => ballComplCutoff (T := 2*Real.pi)
    (fun j => zero_lt_one.trans_le (hσ i j)) (Real.sqrt_pos.2 ha)
  let V := s*(Real.pi⁻¹ * Real.log (1/a) + Real.pi^2)
  have hV : 0 ≤ V := by
    have hh := Real.log_nonneg (show 1 ≤ 1/a by rw [le_div_iff₀ ha]; linarith)
    dsimp [V]
    positivity
  have hnorm (i : OrientedAxis dfix) (j : {j : Axis // j ≠ i.1}) :
      ‖cutLp (K i) j‖^2 ≤ V := by
    have hc : Fintype.card {j : Axis // j ≠ i.1} = 2 := by
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
      decide
    exact norm_sq_cutLp_le hc (hσ i) (hs i) hs0 ha ha1 j
  have hh := line_stream_operator_bound_of_norm (fun i j => cutLp (K i) j) U hU hν hV hnorm S z
  convert hh using 1
  dsimp [V]
  ring

end OrientedLines

open Filter Finset
open scoped Topology

namespace OrientedLines
open Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]

theorem hasSum_line_stream_operator_covariance
    (U : Box 3) (hU : 0 < U.volume) (ν : ℝ) (i : OrientedAxis dfix)
    (m : StreamMultipliers dfix T)
    (a : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (ha : ∀ k, (torusCoeff a k).im = 0)
    (hm : ∀ j k, (torusCoeff (m i j) k).im = 0)
    (h : ∀ j, ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} T, a θ = 0 ∨ m i j θ = 0) :
    HasSum (fun b : LineIndex dfix => multiplierLineCoeffs i a b •
      U.responseCoefficient ν (fun x k l => streamLineCoeffs m x k l b)) 0 := by
  apply U.hasSum_responseCoefficient_of_covariance hU
  intro p
  have hinner := inner_multiplierLineCoeffs_stream_eq_zero i m a ha hm h p.val.1 p.val.2.1 p.val.2.2
  have hs := lp.hasSum_inner (𝕜 := ℝ) (multiplierLineCoeffs i a)
    (streamLineCoeffs m p.val.1 p.val.2.1 p.val.2.2)
  rw [hinner] at hs
  exact hs.congr_fun fun b => by simp [mul_comm]

theorem tendstoInMeasure_lineField_nat (e : ℕ ≃ LineIndex dfix)
    (a : lp (fun _ : LineIndex dfix => ℝ) 2) :
    TendstoInMeasure (environmentLaw dfix)
      (fun n ω => ∑ b ∈ range n, a (e b)*lineVar (e b) ω) atTop
      (lineField dfix a : Environment dfix → ℝ) := by
  let f : ℕ → EnvL2 dfix := fun n => ∑ b ∈ range n, a (e b) • lineLp (e b)
  have hs : HasSum (fun b : ℕ => a (e b) • lineLp (e b)) (lineField dfix a) :=
    (Equiv.hasSum_iff e).2 (hasSum_lineField a)
  have ht : Tendsto f atTop (𝓝 (lineField dfix a)) := hs.tendsto_sum_nat
  have hmeas : TendstoInMeasure (environmentLaw dfix) (fun n => (f n : Environment dfix → ℝ))
      atTop (lineField dfix a : Environment dfix → ℝ) :=
    tendstoInMeasure_of_tendsto_Lp ht
  apply hmeas.congr
  · intro n
    filter_upwards [Lp.coeFn_finsetSum (range n) (fun b => a (e b) • lineLp (e b)),
      ae_all_iff.2 (fun b : ℕ => Lp.coeFn_smul (a (e b)) (lineLp (e b))),
      ae_all_iff.2 (fun b : ℕ => (memLp_lineVar (e b) 2).coeFn_toLp)] with ω h₁ h₂ h₃
    rw [show f n ω = _ from h₁,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [h₂ b,Pi.smul_apply,lineLp,h₃ b]
    rfl
  · rfl

theorem tendstoInMeasure_streamEntry_nat (e : ℕ ≃ LineIndex dfix)
    (m : StreamMultipliers dfix T) (x : Site 3) (k l : Axis) :
    TendstoInMeasure (environmentLaw dfix)
      (fun n ω => ∑ b ∈ range n, streamLineCoeffs m x k l (e b)*lineVar (e b) ω) atTop
      (fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ω x k l) := by
  exact (tendstoInMeasure_lineField_nat e (streamLineCoeffs m x k l)).congr
    (fun _ => EventuallyEq.rfl) (ae_lineField_streamLineCoeffs m x k l)

theorem tendstoInMeasure_stream_operator_nat (e : ℕ ≃ LineIndex dfix)
    (m : StreamMultipliers dfix T) (U : Box 3) (hU : 0 < U.volume) (ν : ℝ) :
    TendstoInMeasure (environmentLaw dfix)
      (fun n ω => ∑ b ∈ range n, lineVar (e b) ω •
        U.responseCoefficient ν (fun x k l => streamLineCoeffs m x k l (e b))) atTop
      (fun ω => U.responseCoefficient ν
        (stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ω)) := by
  classical
  let f := fun n (ω : Environment dfix) (p : ↥U.plaquettes) =>
    ∑ b ∈ range n, streamLineCoeffs m p.val.1 p.val.2.1 p.val.2.2 (e b)*lineVar (e b) ω
  let g := fun (ω : Environment dfix) (p : ↥U.plaquettes) =>
    stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ω p.val.1 p.val.2.1 p.val.2.2
  have hpi : TendstoInMeasure (environmentLaw dfix) f atTop g :=
    tendstoInMeasure_pi (fun p => tendstoInMeasure_streamEntry_nat e m p.val.1 p.val.2.1 p.val.2.2)
  have hf (n : ℕ) : AEStronglyMeasurable (f n) (environmentLaw dfix) := by
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_pi_lambda
    intro p
    exact (Finset.measurable_sum _ fun b _ => measurable_const.mul (measurable_lineVar (e b))).aemeasurable
  let A := (U.responseCoefficientCLM ν).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ↥U.plaquettes => ℝ)).symm.toContinuousLinearMap
  have ht := tendstoInMeasure_continuous_comp hf hpi A A.continuous
  apply ht.congr
  · intro n
    filter_upwards [] with ω
    change A (f n ω) = _
    have he : f n ω = ∑ b ∈ range n, lineVar (e b) ω •
        (fun p : ↥U.plaquettes => streamLineCoeffs m p.val.1 p.val.2.1 p.val.2.2 (e b)) := by
      funext p
      simp [f,Finset.sum_apply,mul_comm]
    rw [he,map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul]
    apply congrArg (fun L : U.ResponseSpace →L[ℝ] U.ResponseSpace => lineVar (e b) ω • L)
    change U.responseCoefficientCLM ν (U.plaquetteRestrict (fun x k l => streamLineCoeffs m x k l (e b))) = _
    exact U.responseCoefficientCLM_apply hU ν (fun x k l => streamLineCoeffs m x k l (e b))
  · filter_upwards [] with ω
    change A (g ω) = _
    change U.responseCoefficientCLM ν (U.plaquetteRestrict
      (stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ω)) = _
    exact U.responseCoefficientCLM_apply hU ν (stationaryPlaquette
      (streamCoeff (fun i j => multiplierField i (m i j))) ω)

end OrientedLines

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis
variable {dfix : ℕ}
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem abs_lowFreq_multiplierLineCoeffs_le (i : OrientedAxis dfix) {R : ℝ} (hR : 1≤R)
    (a : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} (2*Real.pi)))
    (ha : ∀ k, (torusCoeff a k).im = 0)
    (hs : ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} (2*Real.pi),
      (R⁻¹)^2 ≤ ∑ j, ‖θ j‖^2 → a θ = 0)
    (b : LineIndex dfix) :
    |multiplierLineCoeffs i a b| ≤ ‖multiplierLineCoeffs i a‖/R := by
  let r := R⁻¹
  have hr : 0<r := inv_pos.mpr (zero_lt_one.trans_le hR)
  have hr1 : r≤1 := inv_le_one_of_one_le₀ hR
  let K := ballComplCutoff (T:=2*Real.pi) (σ:=fun _ : {j : Axis // j ≠ i.1} => (1/2:ℝ))
    (fun _ => by norm_num) hr
  have hsupport : ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} (2*Real.pi), θ ∉ K.setᶜ → a θ=0 := by
    filter_upwards [hs] with θ hθ hmem
    have hm : θ∈K.set := by simpa using hmem
    rw [show K.set={θ | r^2≤∑ j,‖θ j‖^2} from ballComplCutoff_set _ hr] at hm
    apply hθ
    change r^2 ≤ ∑ j, ‖θ j‖^2 at hm
    exact hm
  have hJ : Fintype.card {j : Axis // j ≠ i.1} = 2 := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    decide
  have hmass : (torusMeasure {j : Axis // j ≠ i.1} (2*Real.pi)).real K.setᶜ = r^2/(4*Real.pi) := by
    have hh := cutoff_compl_measure_real hJ (sq_pos_of_pos hr) (show r^2≤1 from pow_le_one₀ hr.le hr1)
    simpa only [Real.sqrt_sq hr.le,K] using hh
  have hroot : Real.sqrt (r^2/(4*Real.pi))≤r := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hr.le).mp
    rw [Real.sq_sqrt (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    have hp : 1≤4*Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hp)]
  have hh := abs_multiplierLineCoeffs_le_of_support i a ha K.measurableSet'.compl hsupport b
  rw [hmass] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right hroot (norm_nonneg _)).trans_eq ?_)
  dsimp [r]
  rw [div_eq_mul_inv,mul_comm]
end OrientedLines

open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]
variable (i : OrientedAxis dfix)

theorem inner_complex_realPart_right_real (f g : Lp ℂ 2 (environmentLaw dfix))
    (hg : ∀ᵐ ω ∂environmentLaw dfix, (g ω).im = 0) :
    inner ℝ (realPartLp f) (realPartLp g) = (inner ℂ f g).re := by
  rw [L2.inner_def, L2.inner_def]
  have h := integral_re (L2.integrable_inner (𝕜 := ℂ) f g)
  change (∫ ω, (inner ℂ (f ω) (g ω)).re ∂environmentLaw dfix) =
    (∫ ω, inner ℂ (f ω) (g ω) ∂environmentLaw dfix).re at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [coeFn_realPartLp f, coeFn_realPartLp g, hg] with ω h₁ h₂ h₄
  rw [Real.inner_apply, h₁, h₂]
  simp [RCLike.inner_apply, Complex.mul_re, h₄, mul_comm]

theorem inner_multiplierLineCoeffs_right_real_eq
    (m n : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (hn : ∀ᵐ ω ∂environmentLaw dfix, (multiplierField i n ω).im = 0) :
    ⟪multiplierLineCoeffs i m,multiplierLineCoeffs i n⟫ = (inner ℂ m n).re := by
  rw [← inner_lineField, lineField_multiplierLineCoeffs, lineField_multiplierLineCoeffs,
    inner_complex_realPart_right_real _ _ hn, inner_multiplierField, inner_torusCoeff_eq]

theorem inner_multiplierLineCoeffs_right_real_disjoint
    (m n : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (hn : ∀ᵐ ω ∂environmentLaw dfix, (multiplierField i n ω).im = 0)
    (h : ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} T, m θ = 0 ∨ n θ = 0) :
    ⟪multiplierLineCoeffs i m,multiplierLineCoeffs i n⟫ = 0 := by
  rw [inner_multiplierLineCoeffs_right_real_eq i m n hn, L2.inner_def]
  have hz : (∫ θ, inner ℂ (m θ) (n θ) ∂torusMeasure {j : Axis // j ≠ i.1} T) = 0 := by
    rw [integral_congr_ae (g := fun _ => 0) ?_, integral_zero]
    filter_upwards [h] with θ hθ
    rcases hθ with hθ | hθ <;> simp [hθ]
  rw [hz]
  rfl

theorem inner_multiplierLineCoeffs_charMul_right_real_disjoint
    (m n : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (hn : ∀ k, (torusCoeff n k).im = 0)
    (h : ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} T, m θ = 0 ∨ n θ = 0)
    (x : Site 3) :
    ⟪multiplierLineCoeffs i m,multiplierLineCoeffs i (charMul (transversePart i.1 x) n)⟫ = 0 := by
  apply inner_multiplierLineCoeffs_right_real_disjoint
  · rw [← translateLpC_multiplierField]
    exact ae_im_translateLpC x _ (ae_im_multiplierField_of_real_coeff i n hn)
  · filter_upwards [h, coeFn_charMul (transversePart i.1 x) n] with θ hθ hmul
    rcases hθ with hθ | hθ
    · exact Or.inl hθ
    · exact Or.inr (by rw [hmul,hθ,mul_zero])

theorem inner_multiplierLineCoeffs_streamEntry_right_real_eq_zero
    (m : StreamMultipliers dfix T)
    (a : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (hm : ∀ j k, (torusCoeff (m i j) k).im = 0)
    (h : ∀ j, ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} T, a θ = 0 ∨ m i j θ = 0)
    (x : Site 3) (k l : Axis) :
    ⟪multiplierLineCoeffs i a,streamEntryLineCoeffs m x k l⟫ = 0 := by
  unfold streamEntryLineCoeffs
  split_ifs with hk hl
  · let j : OrientedAxis dfix := ⟨k,hk⟩
    by_cases hij : i = j
    · subst i
      exact inner_multiplierLineCoeffs_charMul_right_real_disjoint j a (m j ⟨l,hl⟩) (hm _) (h _) x
    · exact inner_multiplierLineCoeffs_other_axis i j hij a _
  · exact inner_zero_right _
  · exact inner_zero_right _

theorem inner_multiplierLineCoeffs_stream_right_real_eq_zero
    (m : StreamMultipliers dfix T)
    (a : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (hm : ∀ j k, (torusCoeff (m i j) k).im = 0)
    (h : ∀ j, ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} T, a θ = 0 ∨ m i j θ = 0)
    (x : Site 3) (k l : Axis) :
    ⟪multiplierLineCoeffs i a,streamLineCoeffs m x k l⟫ = 0 := by
  rw [streamLineCoeffs,real_inner_smul_right,inner_sub_right,
    inner_multiplierLineCoeffs_streamEntry_right_real_eq_zero i m a hm h,
    inner_multiplierLineCoeffs_streamEntry_right_real_eq_zero i m a hm h]
  ring


end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem abs_lowFreq_multiplierLineCoeffs_le_multiplier_norm (i : OrientedAxis dfix) {R : ℝ} (hR : 1≤R)
    (a : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} (2*Real.pi)))
    (hs : ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} (2*Real.pi),
      (R⁻¹)^2 ≤ ∑ j, ‖θ j‖^2 → a θ = 0)
    (b : LineIndex dfix) :
    |multiplierLineCoeffs i a b| ≤ ‖a‖/R := by
  let r := R⁻¹
  have hr : 0<r := inv_pos.mpr (zero_lt_one.trans_le hR)
  have hr1 : r≤1 := inv_le_one_of_one_le₀ hR
  let K := ballComplCutoff (T:=2*Real.pi) (σ:=fun _ : {j : Axis // j ≠ i.1} => (1/2:ℝ))
    (fun _ => by norm_num) hr
  have hsupport : ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} (2*Real.pi), θ ∉ K.setᶜ → a θ=0 := by
    filter_upwards [hs] with θ hθ hmem
    have hm : θ∈K.set := by simpa using hmem
    rw [show K.set={θ | r^2≤∑ j,‖θ j‖^2} from ballComplCutoff_set _ hr] at hm
    apply hθ
    change r^2 ≤ ∑ j, ‖θ j‖^2 at hm
    exact hm
  have hJ : Fintype.card {j : Axis // j ≠ i.1} = 2 := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    decide
  have hmass : (torusMeasure {j : Axis // j ≠ i.1} (2*Real.pi)).real K.setᶜ = r^2/(4*Real.pi) := by
    have hh := cutoff_compl_measure_real hJ (sq_pos_of_pos hr) (show r^2≤1 from pow_le_one₀ hr.le hr1)
    simpa only [Real.sqrt_sq hr.le,K] using hh
  have hroot : Real.sqrt (r^2/(4*Real.pi))≤r := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hr.le).mp
    rw [Real.sq_sqrt (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    have hp : 1≤4*Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hp)]
  have hh : |multiplierLineCoeffs i a b| ≤ Real.sqrt ((torusMeasure {j : Axis // j ≠ i.1} (2*Real.pi)).real K.setᶜ)*‖a‖ := by
    by_cases hb : b ∈ Set.range (sliceIndex i)
    · obtain ⟨k,rfl⟩ := hb
      rw [multiplierLineCoeffs_slice]
      exact (Complex.abs_re_le_norm _).trans (torusCoeff_norm_le_of_support a K.measurableSet'.compl hsupport k)
    · rw [multiplierLineCoeffs_off_slice i a hb,abs_zero]
      positivity
  rw [hmass] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right hroot (norm_nonneg _)).trans_eq ?_)
  dsimp [r]
  rw [div_eq_mul_inv,mul_comm]

end OrientedLines
