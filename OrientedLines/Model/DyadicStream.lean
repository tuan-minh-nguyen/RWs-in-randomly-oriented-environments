module

public import OrientedLines.Model.CutoffMoments
public import OrientedLines.Analysis.RadialIntegral

/-! # Exact dyadic decomposition of the stationary line stream -/

@[expose] public section
namespace OrientedLines.Analysis
open MeasureTheory Set AddCircle Finset
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
/-- The boundary of each radial cutoff in the two-dimensional torus has zero Haar measure. -/
theorem torus_measure_sqRadius_eq_zero (hι : Fintype.card ι=2) (a : ℝ) :
    torusMeasure ι (2*Real.pi) {θ | ∑ j, ‖θ j‖^2=a}=0 := by
  let S : Set (ι → AddCircle (2*Real.pi)) := {θ | ∑ j, ‖θ j‖^2=a}
  let Q : Set (ι → ℝ) := univ.pi (fun _ => Ioc (-(2*Real.pi/2)) (2*Real.pi/2))
  let F := fun x : ι → ℝ => fun i => (x i : AddCircle (2*Real.pi))
  let A : Set (ι → ℝ) := {x | ∑ j, x j^2=a}
  have hcont : Continuous (fun θ : ι → AddCircle (2*Real.pi) => ∑ j, ‖θ j‖^2) :=
    continuous_finsetSum _ fun j _ => ((continuous_apply j).norm).pow 2
  have hSm : MeasurableSet S := (isClosed_eq hcont continuous_const).measurableSet
  have hA : volume A=0 := volume_sum_sq_eq_zero hι a
  have hsub : F ⁻¹' S ∩ Q ⊆ A := by
    intro x hx
    have hxS : ∑ j, ‖F x j‖^2=a := hx.1
    have hnorm (j : ι) : ‖F x j‖=|x j| := by
      have hmem := hx.2 j (mem_univ j)
      change -(2*Real.pi/2)<x j ∧ x j≤2*Real.pi/2 at hmem
      change ‖(x j : AddCircle (2*Real.pi))‖=|x j|
      apply (AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity : 0<2*Real.pi).ne').2
      simpa [abs_of_pos (by positivity : 0<2*Real.pi)] using (abs_le.mpr ⟨hmem.1.le,hmem.2⟩)
    change ∑ j,x j^2=a
    simpa only [hnorm,sq_abs] using hxS
  have hmp := measurePreserving_symmetricBox (ι:=ι) (P:=2*Real.pi)
  have h := congrArg (fun μ : Measure (ι→AddCircle (2*Real.pi)) => μ S) hmp.map_eq
  rw [Measure.map_apply hmp.measurable hSm,Measure.restrict_apply (hmp.measurable hSm),
    Measure.smul_apply,smul_eq_mul] at h
  have hz : volume (F ⁻¹' S ∩ Q)=0 := measure_mono_null hsub hA
  change volume (F ⁻¹' S ∩ Q) = _ at h
  rw [hz] at h
  have hpos : (ENNReal.ofReal (2*Real.pi))^Fintype.card ι≠0 := by positivity
  exact (mul_eq_zero.mp h.symm).resolve_left hpos
end OrientedLines.Analysis

namespace OrientedLines.Analysis
open MeasureTheory Set AddCircle Finset
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {σ : ι → ℝ}
/-- Splitting a full radial cutoff into an outer cutoff and one annulus. -/
theorem cutLp_ballCompl_eq_add_annulus (hι : Fintype.card ι=2)
    (hσ : ∀ j,0<σ j) {r R : ℝ} (hr : 0<r) (hrR : r≤R) (j : ι) :
    cutLp (ballComplCutoff (T:=2*Real.pi) hσ hr) j =
    cutLp (ballComplCutoff (T:=2*Real.pi) hσ (hr.trans_le hrR)) j +
      cutLp (annulusCutoff hσ hr R) j := by
  let K := ballComplCutoff (T:=2*Real.pi) hσ hr
  let K' := ballComplCutoff (T:=2*Real.pi) hσ (hr.trans_le hrR)
  let B := annulusCutoff hσ hr R
  let μ := torusMeasure ι (2*Real.pi)
  apply Lp.ext
  have hnull (a : ℝ) : ∀ᵐ θ ∂μ, ∑ j, ‖θ j‖^2≠a := by
    rw [ae_iff]
    simpa only [not_not] using torus_measure_sqRadius_eq_zero (ι:=ι) hι a
  change (cutLp K j : (ι → AddCircle (2*Real.pi)) → ℂ) =ᵐ[μ]
    (cutLp K' j+cutLp B j : Lp ℂ 2 μ)
  filter_upwards [Lp.coeFn_add (cutLp K' j) (cutLp B j),
    (memLp_cutMul σ K.measurableSet' K.bound_pos K.le_denom j 2).coeFn_toLp,
    (memLp_cutMul σ K'.measurableSet' K'.bound_pos K'.le_denom j 2).coeFn_toLp,
    (memLp_cutMul σ B.measurableSet' B.bound_pos B.le_denom j 2).coeFn_toLp,
    hnull (r^2),hnull (R^2)] with θ ha hk hk' hb hne hne'
  rw [ha,Pi.add_apply]
  change (cutLp K j) θ = (cutLp K' j) θ+(cutLp B j) θ
  rw [show (cutLp K j) θ=cutMul σ K.set j θ from hk,
      show (cutLp K' j) θ=cutMul σ K'.set j θ from hk',
      show (cutLp B j) θ=cutMul σ B.set j θ from hb]
  have hrs : r^2≤R^2 := pow_le_pow_left₀ hr.le hrR 2
  simp only [K,K',B,ballComplCutoff_set,annulusCutoff_set,cutMul]
  by_cases h : r^2≤∑ l,‖θ l‖^2
  · have hh : r^2<∑ l,‖θ l‖^2 := lt_of_le_of_ne h hne.symm
    by_cases h' : R^2≤∑ l,‖θ l‖^2
    · have hfalse : ¬ (∑ l,‖θ l‖^2)≤R^2 := not_le_of_gt (lt_of_le_of_ne h' hne'.symm)
      simp [h,h',hfalse]
    · simp [h,h',hh,le_of_lt (lt_of_not_ge h')]
  · have h' : ¬ R^2≤∑ l,‖θ l‖^2 := fun h' => h (hrs.trans h')
    have h'' : ¬ r^2<∑ l,‖θ l‖^2 := fun h' => h h'.le
    simp [h,h',h'']

/-- The exact finite dyadic decomposition of the cutoff multipliers. -/
theorem cutLp_dyadic_sum (hι : Fintype.card ι=2) (hσ : ∀ j,0<σ j) (n : ℕ) (j : ι) :
    cutLp (ballComplCutoff (T:=2*Real.pi) hσ (show 0<(2:ℝ)⁻¹^n by positivity)) j =
      cutLp (ballComplCutoff (T:=2*Real.pi) hσ (show 0<(1:ℝ) by norm_num)) j +
      ∑ k∈range n, cutLp (annulusCutoff hσ (show 0<(2:ℝ)⁻¹^(k+1) by positivity) ((2:ℝ)⁻¹^k)) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← add_assoc,← ih]
    exact cutLp_ballCompl_eq_add_annulus hι hσ (by positivity)
      (by rw [pow_succ]; nlinarith [show 0≤(2:ℝ)⁻¹^n by positivity]) j
end OrientedLines.Analysis

namespace OrientedLines
open MeasureTheory Finset Set Analysis Discrete
open scoped ENNReal RealInnerProductSpace
variable {dfix : ℕ} {T : ℝ} [Fact (0<T)]
theorem streamEntryLineCoeffs_add (m n : StreamMultipliers dfix T) (x : Site 3) (k l : Axis) :
    streamEntryLineCoeffs (m+n) x k l=streamEntryLineCoeffs m x k l+streamEntryLineCoeffs n x k l := by
  unfold streamEntryLineCoeffs
  split_ifs with hk hl
  · let i : OrientedAxis dfix := ⟨k,hk⟩
    let j : {j : Axis // j≠i.1} := ⟨l,hl⟩
    change multiplierLineCoeffs i (charMul (transversePart k x) (m i j+n i j)) =
      multiplierLineCoeffs i (charMul (transversePart k x) (m i j))+
        multiplierLineCoeffs i (charMul (transversePart k x) (n i j))
    ext b
    by_cases hb : b∈range (sliceIndex i)
    · obtain ⟨z,rfl⟩ := hb
      simp only [lp.coeFn_add,Pi.add_apply,multiplierLineCoeffs_slice,torusCoeff_charMul,torusCoeff_add]
      rfl
    · simp [multiplierLineCoeffs_off_slice i _ hb]
  · simp
  · simp

theorem streamLineCoeffs_add (m n : StreamMultipliers dfix T) (x : Site 3) (k l : Axis) :
    streamLineCoeffs (m+n) x k l=streamLineCoeffs m x k l+streamLineCoeffs n x k l := by
  simp only [streamLineCoeffs,streamEntryLineCoeffs_add,smul_sub,smul_add]
  abel

theorem streamLineCoeffs_zero (x : Site 3) (k l : Axis) :
    streamLineCoeffs (0 : StreamMultipliers dfix T) x k l=0 := by
  have h := streamLineCoeffs_add (0 : StreamMultipliers dfix T) 0 x k l
  rw [zero_add] at h
  exact add_left_cancel (show streamLineCoeffs (0 : StreamMultipliers dfix T) x k l +
    streamLineCoeffs 0 x k l = streamLineCoeffs 0 x k l + 0 by simpa using h.symm)

theorem streamLineCoeffs_sum {J : Type*} (s : Finset J) (m : J→StreamMultipliers dfix T) (x : Site 3) (k l : Axis) :
    streamLineCoeffs (∑ j∈s,m j) x k l=∑ j∈s,streamLineCoeffs (m j) x k l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [streamLineCoeffs_zero]
  | insert j s hj ih => simp [hj,streamLineCoeffs_add,ih]
end OrientedLines

namespace OrientedLines
open MeasureTheory Finset Set Analysis Discrete
open scoped ENNReal RealInnerProductSpace
variable {dfix : ℕ} {T : ℝ} [Fact (0<T)]
theorem inner_streamLineCoeffs_eq_zero_of_disjoint
    (m n : StreamMultipliers dfix T)
    (hn : ∀ i j z,(torusCoeff (n i j) z).im=0)
    (h : ∀ i j j', ∀ᵐ θ ∂torusMeasure {k : Axis // k≠i.1} T,m i j θ=0 ∨ n i j' θ=0)
    (x y : Site 3) (k l k' l' : Axis) :
    ⟪streamLineCoeffs m x k l,streamLineCoeffs n y k' l'⟫=0 := by
  have he (u v : Axis) : ⟪streamEntryLineCoeffs m x u v,streamLineCoeffs n y k' l'⟫=0 := by
    unfold streamEntryLineCoeffs
    split_ifs with hu hv
    · let i : OrientedAxis dfix := ⟨u,hu⟩
      let j : {j : Axis // j≠i.1} := ⟨v,hv⟩
      apply inner_multiplierLineCoeffs_stream_right_real_eq_zero i n _ (hn i)
      intro j'
      filter_upwards [h i j j',coeFn_charMul (transversePart u x) (m i j)] with θ hθ hmul
      rcases hθ with hθ|hθ
      · exact Or.inl (by rw [hmul,hθ,mul_zero])
      · exact Or.inr hθ
    · simp
    · simp
  rw [streamLineCoeffs,real_inner_smul_left,inner_sub_left,he,he]
  ring
end OrientedLines

namespace OrientedLines
open MeasureTheory Finset Set Analysis Discrete
open scoped ENNReal RealInnerProductSpace
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable (σ : (i : OrientedAxis dfix) → {j : Axis // j≠i.1} → ℝ)
variable (hσ : ∀ i j,0<σ i j)

/-- The line multipliers above a radial cutoff. -/
noncomputable def lineCutoffMultipliers {r : ℝ} (hr : 0<r) : StreamMultipliers dfix (2*Real.pi) :=
  fun i j => cutLp (ballComplCutoff (hσ i) hr) j
/-- The line multipliers in one annulus. -/
noncomputable def lineAnnulusMultipliers {r : ℝ} (hr : 0<r) (R : ℝ) : StreamMultipliers dfix (2*Real.pi) :=
  fun i j => cutLp (annulusCutoff (hσ i) hr R) j

theorem lineCutoffMultipliers_eq_add_annulus {r R : ℝ} (hr : 0<r) (h : r≤R) :
    lineCutoffMultipliers σ hσ hr =
      lineCutoffMultipliers σ hσ (hr.trans_le h)+lineAnnulusMultipliers σ hσ hr R := by
  funext i j
  exact cutLp_ballCompl_eq_add_annulus (card_transverse_axes i.1) (hσ i) hr h j

theorem inner_cutoff_annulus_stream_eq_zero {r R : ℝ} (hr : 0<r) (h : r≤R)
    (x : Site 3) (k l : Axis) :
    ⟪streamLineCoeffs (lineCutoffMultipliers σ hσ (hr.trans_le h)) x k l,
      streamLineCoeffs (lineAnnulusMultipliers σ hσ hr R) x k l⟫=0 := by
  apply inner_streamLineCoeffs_eq_zero_of_disjoint
  · intro i j z
    exact cutLp_coeff_real _ (fun θ => by simp [annulusCutoff_set,norm_neg]) j z
  · intro i j j'
    let K := ballComplCutoff (T:=2*Real.pi) (hσ i) (hr.trans_le h)
    let B := annulusCutoff (hσ i) hr R
    have hnull : ∀ᵐ θ ∂torusMeasure {k : Axis // k≠i.1} (2*Real.pi), ∑ q,‖θ q‖^2≠R^2 := by
      rw [ae_iff]
      simpa only [not_not] using torus_measure_sqRadius_eq_zero (card_transverse_axes i.1) (R^2)
    filter_upwards [(memLp_cutMul (σ i) K.measurableSet' K.bound_pos K.le_denom j 2).coeFn_toLp,
      (memLp_cutMul (σ i) B.measurableSet' B.bound_pos B.le_denom j' 2).coeFn_toLp,
      hnull] with θ hk hb hne
    change (cutLp K j) θ=0 ∨ (cutLp B j') θ=0
    rw [show (cutLp K j) θ=cutMul (σ i) K.set j θ from hk,
      show (cutLp B j') θ=cutMul (σ i) B.set j' θ from hb]
    simp only [K,B,ballComplCutoff_set,annulusCutoff_set,cutMul]
    by_cases hs : R^2≤∑ q,‖θ q‖^2
    · right
      simp [not_le_of_gt (lt_of_le_of_ne hs hne.symm)]
    · left
      simp [hs]

/-- Exact dyadic decomposition of the coefficients of the actual stream. -/
theorem streamLineCoeffs_dyadic_sum (n : ℕ) (x : Site 3) (k l : Axis) :
    streamLineCoeffs (lineCutoffMultipliers σ hσ (show 0<(2:ℝ)⁻¹^n by positivity)) x k l =
      streamLineCoeffs (lineCutoffMultipliers σ hσ (show 0<(1:ℝ) by norm_num)) x k l +
      ∑ b∈range n, streamLineCoeffs (lineAnnulusMultipliers σ hσ
        (show 0<(2:ℝ)⁻¹^(b+1) by positivity) ((2:ℝ)⁻¹^b)) x k l := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_zero,add_zero]
    congr 1
  | succ n ih =>
    rw [Finset.sum_range_succ,← add_assoc,← ih,← streamLineCoeffs_add]
    rw [lineCutoffMultipliers_eq_add_annulus σ hσ (show 0<(2:ℝ)⁻¹^(n+1) by positivity)
      (show (2:ℝ)⁻¹^(n+1)≤(2:ℝ)⁻¹^n by rw [pow_succ]; nlinarith [show 0≤(2:ℝ)⁻¹^n by positivity])]

/-- The norm-squared identity of the dyadic decomposition, using exact
orthogonality between the outer cutoff and the next annulus. -/
theorem norm_sq_streamLineCoeffs_dyadic_sum (n : ℕ) (x : Site 3) (k l : Axis) :
    ‖streamLineCoeffs (lineCutoffMultipliers σ hσ (show 0<(2:ℝ)⁻¹^n by positivity)) x k l‖^2 =
      ‖streamLineCoeffs (lineCutoffMultipliers σ hσ (show 0<(1:ℝ) by norm_num)) x k l‖^2 +
      ∑ b∈range n, ‖streamLineCoeffs (lineAnnulusMultipliers σ hσ
        (show 0<(2:ℝ)⁻¹^(b+1) by positivity) ((2:ℝ)⁻¹^b)) x k l‖^2 := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_zero,add_zero]
    congr 3
  | succ n ih =>
    rw [Finset.sum_range_succ,← add_assoc,← ih]
    have hr : 0<(2:ℝ)⁻¹^(n+1) := by positivity
    have hR : (2:ℝ)⁻¹^(n+1)≤(2:ℝ)⁻¹^n := by
      rw [pow_succ]
      nlinarith [show 0≤(2:ℝ)⁻¹^n by positivity]
    rw [lineCutoffMultipliers_eq_add_annulus σ hσ hr hR,streamLineCoeffs_add]
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real (inner_cutoff_annulus_stream_eq_zero σ hσ hr hR x k l)

/-- The second moment of the actual stationary plaquette equals the squared
norm of the corresponding line coefficients. -/
theorem integral_stationaryPlaquette_sq (m : StreamMultipliers dfix (2*Real.pi)) (x : Site 3) (k l : Axis) :
    (∫ ω, (stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ω x k l)^2
      ∂environmentLaw dfix) = ‖streamLineCoeffs m x k l‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← inner_lineField,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_lineField_streamLineCoeffs m x k l] with ω hω
  rw [hω]
  simp [pow_two]

/-- Exact variance decomposition in Section 3.1. -/
theorem integral_stationaryPlaquette_dyadic_sum (n : ℕ) (x : Site 3) (k l : Axis) :
    let m := lineCutoffMultipliers σ hσ (show 0<(2:ℝ)⁻¹^n by positivity)
    let m₀ := lineCutoffMultipliers σ hσ (show 0<(1:ℝ) by norm_num)
    let m₁ := fun b : ℕ => lineAnnulusMultipliers σ hσ
      (show 0<(2:ℝ)⁻¹^(b+1) by positivity) ((2:ℝ)⁻¹^b)
    (∫ ω, (stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ω x k l)^2
      ∂environmentLaw dfix) =
    (∫ ω, (stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j))) ω x k l)^2
      ∂environmentLaw dfix) +
    ∑ b∈range n, ∫ ω, (stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₁ b i j))) ω x k l)^2
      ∂environmentLaw dfix := by
  dsimp only
  simp only [integral_stationaryPlaquette_sq]
  exact norm_sq_streamLineCoeffs_dyadic_sum σ hσ n x k l
end OrientedLines

namespace OrientedLines
open MeasureTheory Finset Set Analysis Discrete
open scoped ENNReal RealInnerProductSpace
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable (σ : (i : OrientedAxis dfix) → {j : Axis // j≠i.1} → ℝ)
variable (hσ : ∀ i j,0<σ i j)
/-- The actual stationary plaquette is the sum of the dyadic plaquette fields,
up to a null set. -/
theorem ae_stationaryPlaquette_dyadic_sum (n : ℕ) (x : Site 3) (k l : Axis) :
    let m := lineCutoffMultipliers σ hσ (show 0<(2:ℝ)⁻¹^n by positivity)
    let m₀ := lineCutoffMultipliers σ hσ (show 0<(1:ℝ) by norm_num)
    let m₁ := fun b : ℕ => lineAnnulusMultipliers σ hσ
      (show 0<(2:ℝ)⁻¹^(b+1) by positivity) ((2:ℝ)⁻¹^b)
    ∀ᵐ ω ∂environmentLaw dfix,
      stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ω x k l =
      stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j))) ω x k l +
        ∑ b∈range n, stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₁ b i j))) ω x k l := by
  dsimp only
  let m := lineCutoffMultipliers σ hσ (show 0<(2:ℝ)⁻¹^n by positivity)
  let m₀ := lineCutoffMultipliers σ hσ (show 0<(1:ℝ) by norm_num)
  let m₁ := fun b : ℕ => lineAnnulusMultipliers σ hσ
      (show 0<(2:ℝ)⁻¹^(b+1) by positivity) ((2:ℝ)⁻¹^b)
  let f := lineField dfix (streamLineCoeffs m₀ x k l)
  let g := fun b => lineField dfix (streamLineCoeffs (m₁ b) x k l)
  have he : lineField dfix (streamLineCoeffs m x k l)=f+∑ b∈range n,g b := by
    dsimp [m,f,g,m₀,m₁]
    rw [streamLineCoeffs_dyadic_sum, map_add,map_sum]
  have hband : ∀ᵐ ω ∂environmentLaw dfix, ∀ b : ℕ,
      g b ω=stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₁ b i j))) ω x k l :=
    ae_all_iff.mpr (fun b => ae_lineField_streamLineCoeffs (m₁ b) x k l)
  have hsum : ∀ᵐ ω ∂environmentLaw dfix,
      (lineField dfix (streamLineCoeffs m x k l)) ω = f ω+∑ b∈range n,g b ω := by
    rw [he]
    filter_upwards [Lp.coeFn_add f (∑ b∈range n,g b),Lp.coeFn_finsetSum (range n) g] with ω h₁ h₂
    rw [h₁,Pi.add_apply,h₂]
    simp [Finset.sum_apply]
  filter_upwards [ae_lineField_streamLineCoeffs m x k l,ae_lineField_streamLineCoeffs m₀ x k l,
    hband,hsum] with ω h₁ h₂ h₃ h₄
  rw [h₁] at h₄
  change _ = f ω+_ at h₄
  rw [show f ω=stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j))) ω x k l from h₂] at h₄
  simpa only [h₃] using h₄
end OrientedLines

namespace OrientedLines.Analysis
open MeasureTheory Set AddCircle Finset
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {σ : ι → ℝ}
/-- No frequencies remain outside radius five in the two-dimensional torus,
apart from a null set. -/
theorem cutLp_radius_five_eq_zero (hι : Fintype.card ι=2) (hσ : ∀ j,0<σ j) (j : ι) :
    cutLp (ballComplCutoff (T:=2*Real.pi) hσ (show 0<(5:ℝ) by norm_num)) j=0 := by
  let K := ballComplCutoff (T:=2*Real.pi) hσ (show 0<(5:ℝ) by norm_num)
  have hnull : ∀ᵐ θ ∂torusMeasure ι (2*Real.pi), ∑ q,‖θ q‖^2≠(25:ℝ) := by
    rw [ae_iff]
    simpa only [not_not] using torus_measure_sqRadius_eq_zero hι 25
  apply Lp.ext
  filter_upwards [(memLp_cutMul σ K.measurableSet' K.bound_pos K.le_denom j 2).coeFn_toLp,
    Lp.coeFn_zero ℂ 2 (torusMeasure ι (2*Real.pi)),hnull] with θ h₁ h₂ hne
  rw [h₂]
  change cutLp K j θ=0
  rw [show cutLp K j θ=cutMul σ K.set j θ from h₁]
  have hlt := lt_of_le_of_ne (torus_sum_norm_sq_le_25 hι θ) hne
  have hn : θ∉K.set := by
    dsimp [K]
    rw [ballComplCutoff_set]
    change ¬ (5:ℝ)^2≤∑ q,‖θ q‖^2
    norm_num
    exact hlt
  rw [cutMul,indicator_of_notMem hn]

end OrientedLines.Analysis

namespace OrientedLines
open MeasureTheory Finset Set Analysis Discrete
open scoped ENNReal RealInnerProductSpace
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable (σ : (i : OrientedAxis dfix) → {j : Axis // j≠i.1} → ℝ)
variable (hσ : ∀ i j,0<σ i j)
/-- The initial band is the annulus between radii one and five. -/
theorem lineCutoffMultipliers_one_eq_annulus :
    lineCutoffMultipliers σ hσ (show 0<(1:ℝ) by norm_num) =
      lineAnnulusMultipliers σ hσ (show 0<(1:ℝ) by norm_num) 5 := by
  rw [lineCutoffMultipliers_eq_add_annulus σ hσ (show 0<(1:ℝ) by norm_num) (show (1:ℝ)≤5 by norm_num)]
  have hz : lineCutoffMultipliers σ hσ (show 0<(5:ℝ) by norm_num)=0 := by
    funext i j
    exact cutLp_radius_five_eq_zero (card_transverse_axes i.1) (hσ i) j
  rw [hz,zero_add]
end OrientedLines
