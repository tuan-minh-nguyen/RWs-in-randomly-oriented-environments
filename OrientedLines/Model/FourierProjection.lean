module

public import OrientedLines.Model.ProjectionSeries

/-! # Projection estimates for the actual Fourier drift bands -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines.Analysis
variable {J : Type*} [Fintype J] {T : ℝ} [Fact (0<T)]

theorem charMul_charMul (x y : J→ℤ) (m : Lp ℂ 2 (torusMeasure J T)) :
    charMul x (charMul y m)=charMul (x+y) m := by
  apply Lp.ext
  filter_upwards [coeFn_charMul x (charMul y m),coeFn_charMul y m,coeFn_charMul (x+y) m] with θ h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  simp [torusChar,Pi.add_apply,Finset.prod_mul_distrib,mul_assoc]

end OrientedLines.Analysis
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

/-- The coefficients in the Taylor expansion are common to all translated boxes. -/
noncomputable def lineProfileWeight (e : ℕ ≃ ℕ × ℕ × ℕ) (j : ℕ) : ℝ :=
  1 / (e j).1.factorial / (e j).2.1.factorial / (e j).2.2.factorial

theorem lineProfileWeight_pos (e : ℕ ≃ ℕ × ℕ × ℕ) (j : ℕ) :
    0 < lineProfileWeight e j := by
  unfold lineProfileWeight
  positivity

theorem hasSum_lineProfileWeight (e : ℕ ≃ ℕ × ℕ × ℕ) :
    HasSum (lineProfileWeight e) (Real.exp 3) :=
  (e.hasSum_iff).2 hasSum_profile_factorial

/-- Normalized Fourier profiles on a translated cell, with summable weights
and exact orthogonality to the fine plaquette coefficients. -/
theorem exists_global_line_profile_expansion_on_box
    (e₀ : ℕ ≃ ℕ × ℕ × ℕ)
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3)
    (R : ℝ) (hR : 1≤R) (hsize : ∀ j,(U.size j:ℝ)≤R)
    (i : OrientedAxis dfix) (e' : Fin 2≃{j : Axis // j≠i.1})
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi))) (hm : ‖m‖≤1)
    (hms : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi), (R⁻¹)^2≤∑ j,‖θ j‖^2 → m θ=0)
    (hreal : ∀ j k,(torusCoeff (m₀ i j) k).im=0)
    (hhigh : ∀ j,∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
      ∑ j,‖θ j‖^2<(R⁻¹)^2 → m₀ i j θ=0) :
    let t := lineProfileWeight e₀
    ∃ (a : ℕ→lp (fun _ : LineIndex dfix=>ℝ) 2) (w : ℕ→↥U.vertices→ℝ),
      (∀ j,‖a j‖^2≤1) ∧ (∀ j b,|a j b|≤1/R) ∧
      (∀ j x l r,⟪a j,streamLineCoeffs m₀ x l r⟫=0) ∧
      (∀ j x,|w j x|≤1) ∧
      (∀ x : ↥U.vertices, HasSum (fun j=>(t j*w j x) • lineField dfix (a j))
        (realPartLp (translateLpC x.val (multiplierField i m)))) := by
  let m' := charMul (transversePart i.1 U.corner) m
  have hm' : ‖m'‖≤1 := by
    rw [←norm_multiplierField_eq (i:=i),show multiplierField i m'=translateLpC U.corner (multiplierField i m) by rw [translateLpC_multiplierField],
      (translateLpC U.corner).norm_map,norm_multiplierField_eq]
    exact hm
  have hms' : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi), (R⁻¹)^2≤∑ j,‖θ j‖^2 → m' θ=0 := by
    filter_upwards [coeFn_charMul (transversePart i.1 U.corner) m,hms] with θ h₁ h₂ hθ
    rw [show m' θ = _ from h₁,h₂ hθ,mul_zero]
  obtain ⟨g,hgs,hg,hgn,hga,hSum⟩ := exists_line_profile_expansion i e' m' hR hms'
  let t : ℕ→ℝ := fun j=>1/(e₀ j).1.factorial/(e₀ j).2.1.factorial/(e₀ j).2.2.factorial
  have ht₀ (j : ℕ) : 0<t j := by dsimp [t]; positivity
  let a' := fun j=>(t j)⁻¹ • multiplierLineCoeffs i (g (e₀ j))
  have hnorm (j : ℕ) : ‖g (e₀ j)‖≤t j := by
    exact (hg (e₀ j)).trans (by dsimp [t,lineProfileWeight]; nlinarith [mul_le_mul_of_nonneg_left hm' (ht₀ j).le])
  have hA₂' (j : ℕ) : ‖a' j‖^2≤1 := by
    have h : ‖a' j‖≤1 := by
      dsimp only [a']
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ht₀ j))]
      exact (mul_le_mul_of_nonneg_left ((hgn (e₀ j)).trans (hnorm j)) (by positivity)).trans_eq (inv_mul_cancel₀ (ht₀ j).ne')
    nlinarith [norm_nonneg (a' j)]
  have hA' (j : ℕ) (b : LineIndex dfix) : |a' j b|≤1/R := by
    dsimp only [a']
    rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr (ht₀ j))]
    calc
      _ ≤ (t j)⁻¹*(‖g (e₀ j)‖/R) := mul_le_mul_of_nonneg_left (hga (e₀ j) b) (by positivity)
      _ ≤ (t j)⁻¹*(t j/R) := by gcongr; exact hnorm j
      _ = 1/R := by rw [←mul_div_assoc,inv_mul_cancel₀ (ht₀ j).ne']
  have hcan' (j : ℕ) (x : Site 3) (l r : Axis) : ⟪a' j,streamLineCoeffs m₀ x l r⟫=0 := by
    have hss : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
        (R⁻¹)^2≤∑ j,‖θ j‖^2 → (g (e₀ j)) θ=0 := by
      filter_upwards [hgs (e₀ j),hms'] with θ h₁ h₂ h₃
      exact h₁ (h₂ h₃)
    change ⟪(t j)⁻¹ • multiplierLineCoeffs i (g (e₀ j)),streamLineCoeffs m₀ x l r⟫=0
    rw [real_inner_smul_left,inner_lineProfile_stream_eq_zero i m₀ _ R hss hreal hhigh,mul_zero]
  let w := fun j (x : ↥U.vertices)=>(((x.val-U.corner) (e' 0).val:ℝ)/R)^(e₀ j).1*
    (((x.val-U.corner) (e' 1).val:ℝ)/R)^(e₀ j).2.1*(0:ℝ)^(e₀ j).2.2
  have hx (x : ↥U.vertices) (j : Axis) : |((x.val-U.corner) j:ℝ)|≤R := by
    have hv := U.mem_vertices.mp x.property j
    simp only [Pi.sub_apply,Int.cast_sub]
    have h₁ : (U.corner j:ℝ)≤x.val j := by exact_mod_cast hv.1
    have h₂ : (x.val j:ℝ)≤(U.corner j:ℝ)+(U.size j:ℝ) := by exact_mod_cast hv.2
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith [hsize j]
  have hw (j : ℕ) (x : ↥U.vertices) : |w j x|≤1 := by
    dsimp [w]
    simp only [abs_mul,abs_pow,abs_div,abs_zero,abs_of_nonneg (show 0≤R by linarith)]
    have h₀ : |((x.val-U.corner) (e' 0).val:ℝ)|/R≤1 := by rw [div_le_iff₀ (by linarith),one_mul]; exact hx x _
    have h₁ : |((x.val-U.corner) (e' 1).val:ℝ)|/R≤1 := by rw [div_le_iff₀ (by linarith),one_mul]; exact hx x _
    refine (mul_le_mul (mul_le_mul (pow_le_one₀ (by positivity) h₀) (pow_le_one₀ (by positivity) h₁) (by positivity) zero_le_one)
      (pow_le_one₀ (show (0:ℝ)≤0 by norm_num) zero_le_one) (by positivity) (by positivity)).trans_eq (by norm_num)
  let f := fun (x : ↥U.vertices)=>realPartLp (translateLpC x.val (multiplierField i m))
  have hf (x : ↥U.vertices) : HasSum (fun j=>(t j*w j x) • lineField dfix (a' j)) (f x) := by
    have h := (e₀.hasSum_iff).2 (hSum (x.val-U.corner) (hx x))
    have hshift : realPartLp (translateLpC (x.val-U.corner) (multiplierField i m'))=f x := by
      dsimp [f,m']
      simp only [translateLpC_multiplierField,charMul_charMul]
      congr 4
      funext j
      simp [transversePart]
    rw [hshift] at h
    apply h.congr_fun
    intro j
    change (t j*w j x) • lineField dfix ((t j)⁻¹ • multiplierLineCoeffs i (g (e₀ j)))=
      w j x • lineField dfix (multiplierLineCoeffs i (g (e₀ j)))
    rw [map_smul,smul_smul,show (t j*w j x)*(t j)⁻¹=w j x by field_simp [(ht₀ j).ne']]
  exact ⟨a',w,hA₂',hA',hcan',hw,hf⟩

/-- Normalized Fourier profiles on a translated cell, with summable weights
and exact orthogonality to the fine plaquette coefficients. -/
theorem exists_normalized_line_profile_expansion_on_box
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3)
    (R : ℝ) (hR : 1≤R) (hsize : ∀ j,(U.size j:ℝ)≤R)
    (i : OrientedAxis dfix) (e' : Fin 2≃{j : Axis // j≠i.1})
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi))) (hm : ‖m‖≤1)
    (hms : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi), (R⁻¹)^2≤∑ j,‖θ j‖^2 → m θ=0)
    (hreal : ∀ j k,(torusCoeff (m₀ i j) k).im=0)
    (hhigh : ∀ j,∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
      ∑ j,‖θ j‖^2<(R⁻¹)^2 → m₀ i j θ=0) :
    ∃ (a : ℕ→lp (fun _ : LineIndex dfix=>ℝ) 2) (t : ℕ→ℝ) (w : ℕ→↥U.vertices→ℝ),
      (∀ j,‖a j‖^2≤1) ∧ (∀ j b,|a j b|≤1/R) ∧
      (∀ j (q : ↥U.plaquettes),⟪a j,streamLineCoeffs m₀ q.val.1 q.val.2.1 q.val.2.2⟫=0) ∧
      Summable (fun j=>|t j|) ∧ (∑' j,|t j|)=Real.exp 3 ∧
      (∀ j x,|w j x|≤1) ∧
      (∀ x : ↥U.vertices, HasSum (fun j=>(t j*w j x) • lineField dfix (a j))
        (realPartLp (translateLpC x.val (multiplierField i m)))) := by
  let e₀ : ℕ ≃ ℕ × ℕ × ℕ := nonempty_equiv_of_countable.some
  obtain ⟨a,w,ha,ha',hc,hw,hf⟩ := exists_global_line_profile_expansion_on_box e₀
    m₀ U R hR hsize i e' m hm hms hreal hhigh
  have ht : HasSum (fun j => |lineProfileWeight e₀ j|) (Real.exp 3) := by
    simp_rw [abs_of_pos (lineProfileWeight_pos e₀ _)]
    exact hasSum_lineProfileWeight e₀
  exact ⟨a,lineProfileWeight e₀,w,ha,ha',fun j q => hc j q.val.1 q.val.2.1 q.val.2.2,
    ht.summable,ht.tsum_eq,hw,hf⟩

/-- The projection product estimate for an actual low-frequency Fourier
multiplier on an arbitrary translated cell. -/
theorem integral_lowFreq_multiplier_potential_sq_le (e : ℕ≃LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (hU : 0<U.volume)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    (s : Axis→ℝ) (a : K→lp (fun _ : LineIndex dfix=>ℝ) 2)
    (hA₂ : ∀ k,‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b,|a k b|≤η)
    (hcancel : ∀ k (p : ↥U.plaquettes),⟪a k,streamLineCoeffs m₀ p.val.1 p.val.2.1 p.val.2.2⟫=0)
    (R A S : ℝ) (hR : 1≤R) (hsize : ∀ j,(U.size j:ℝ)≤R) (hA₀ : 0≤A) (hηR : η≤A/R)
    (hηmin : 1/R≤η)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hAS : A≤S)
    (hs : ∀ i,1≤s i ∧ s i≤S)
    (p₀ q₀ : I→Axis→ℝ) (hc : ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1)
    (p : I→MvPolynomial K ℝ) (b₀ : ℕ) (hp : ∀ i,(p i).totalDegree≤2)
    (hcoeff : ∀ i,coeffAbsSum (p i)≤S^b₀)
    (i : OrientedAxis dfix) (e' : Fin 2≃{j : Axis // j≠i.1})
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi))) (hm : ‖m‖≤1)
    (hms : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi), (R⁻¹)^2≤∑ j,‖θ j‖^2 → m θ=0)
    (hreal : ∀ j k,(torusCoeff (m₀ i j) k).im=0)
    (hhigh : ∀ j,∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
      ∑ j,‖θ j‖^2<(R⁻¹)^2 → m₀ i j θ=0) :
    let μ := environmentLaw dfix
    let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
    let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
    let u := fun (ω : Environment dfix) l x=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
        (multiplierPlaquette m₀ ω) (P l) : Site 3→ℝ) x/R
    let W := fun (x : ↥U.vertices)=>U.vertexWeight x.val/(U.volume:ℝ)
    let f := fun (x : ↥U.vertices)=>realPartLp (translateLpC x.val (multiplierField i m))
    Integrable (fun ω=>∑ x:↥U.vertices,W x*(f x ω)^2*(∑ i,u ω i x.val*eval (Z ω) (p i))^2) μ ∧
    (∫ ω,∑ x:↥U.vertices,W x*(f x ω)^2*(∑ i,u ω i x.val*eval (Z ω) (p i))^2 ∂μ)≤
      405*(Real.exp 3)^2*
        ((∑ i,∫ ω,(eval (Z ω) (p i))^2 ∂μ)+(Fintype.card I:ℝ)*S^(b₀+b₀+19800)*R^(-(1:ℝ)/2))*
        (∫ ω,∑ x:↥U.vertices,W x*(∑ i,(u ω i x.val)^2) ∂μ)+
      ((Fintype.card I:ℝ)*Real.exp 3)^2*(4*S^(b₀+b₀+26400)*R^(-(1:ℝ)/2)) := by
  dsimp only
  obtain ⟨a',t,w,hA₂',hA',hcan',ht,ht',hw,hf⟩ :=
    exists_normalized_line_profile_expansion_on_box m₀ U R hR hsize i e' m hm hms hreal hhigh
  have hA'' (j : ℕ) (b : LineIndex dfix) : |a' j b|≤η := (hA' j b).trans hηmin
  have h := integral_series_profile_potential_sq_le e m₀ U hU hν hV hm₀ s a hA₂ hη hA hcancel R A S hR
    (hsize 0) hA₀ hηR hS hνS hVS hAS hs p₀ q₀ hc p b₀ hp hcoeff a' hA₂' hA'' hcan' t ht w hw
    (fun x=>realPartLp (translateLpC x.val (multiplierField i m))) hf
  simpa only [ht'] using h

end OrientedLines

namespace OrientedLines.Analysis
variable {J : Type*} [Fintype J]
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- The scaled drift multiplier of the difference of the two sharp cutoffs. -/
noncomputable def scaledBandDriftMultiplier (σ : J→ℝ) (hσ : ∀ j,0<σ j)
    {R L : ℝ} (hR : 0<R) (hL : 0<L) : Lp ℂ 2 (torusMeasure J (2*Real.pi)) :=
  (R:ℂ) • (indicatorLp (ballComplCutoff hσ (inv_pos.mpr hL))-
    indicatorLp (ballComplCutoff hσ (inv_pos.mpr hR)))

theorem ae_scaledBandDriftMultiplier (σ : J→ℝ) (hσ : ∀ j,0<σ j)
    {R L : ℝ} (hR : 0<R) (hL : 0<L) :
    ∀ᵐ θ ∂torusMeasure J (2*Real.pi),
      scaledBandDriftMultiplier σ hσ hR hL θ =
        (R:ℂ)*( (if (L⁻¹)^2≤∑ j,‖θ j‖^2 then 1 else 0) -
          (if (R⁻¹)^2≤∑ j,‖θ j‖^2 then 1 else 0)) := by
  let KR := ballComplCutoff (T:=2*Real.pi) hσ (inv_pos.mpr hR)
  let KL := ballComplCutoff (T:=2*Real.pi) hσ (inv_pos.mpr hL)
  have h₁ : indicatorLp KR =ᵐ[torusMeasure J (2*Real.pi)] KR.set.indicator (fun _=> (1:ℂ)) := MemLp.coeFn_toLp _
  have h₂ : indicatorLp KL =ᵐ[torusMeasure J (2*Real.pi)] KL.set.indicator (fun _=> (1:ℂ)) := MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_smul (R:ℂ) (indicatorLp KL-indicatorLp KR),Lp.coeFn_sub (indicatorLp KL) (indicatorLp KR),h₁,h₂] with θ hsm hsub h₁ h₂
  change ((R:ℂ) • (indicatorLp KL-indicatorLp KR)) θ=_
  rw [hsm,Pi.smul_apply,smul_eq_mul,hsub,Pi.sub_apply,h₁,h₂]
  simp [Set.indicator,KR,KL,ballComplCutoff_set]

theorem ae_scaledBandDriftMultiplier_support (σ : J→ℝ) (hσ : ∀ j,0<σ j)
    {R L : ℝ} (hR : 0<R) (hL : 0<L) (hRL : R≤L) :
    ∀ᵐ θ ∂torusMeasure J (2*Real.pi), (R⁻¹)^2≤∑ j,‖θ j‖^2 →
      scaledBandDriftMultiplier σ hσ hR hL θ=0 := by
  have h : L⁻¹≤R⁻¹ := (inv_le_inv₀ (show 0<L from hR.trans_le hRL) hR).2 hRL
  have h' : (L⁻¹)^2≤(R⁻¹)^2 := pow_le_pow_left₀ (by positivity) h 2
  filter_upwards [ae_scaledBandDriftMultiplier σ hσ hR hL] with θ hθ hRθ
  rw [hθ,if_pos hRθ,if_pos (h'.trans hRθ),sub_self,mul_zero]

theorem norm_scaledBandDriftMultiplier_le (hJ : Fintype.card J=2)
    (σ : J→ℝ) (hσ : ∀ j,0<σ j) {R L : ℝ} (hR : 1≤R) (hRL : R≤L) :
    ‖scaledBandDriftMultiplier σ hσ (show 0<R by linarith) (show 0<L by linarith)‖≤1 := by
  let m := scaledBandDriftMultiplier σ hσ (show 0<R by linarith) (show 0<L by linarith)
  let μ := torusMeasure J (2*Real.pi)
  let B := {θ : J→AddCircle (2*Real.pi) | ∑ j,‖θ j‖^2<(R⁻¹)^2}
  have hB : MeasurableSet B := measurableSet_lt (continuous_finsetSum _ (fun j _=>((continuous_apply j).norm).pow 2)).measurable measurable_const
  have hmass : μ.real B=(R⁻¹)^2/(4*Real.pi) := by
    have hh := cutoff_compl_measure_real hJ (sq_pos_of_pos (by positivity : 0<R⁻¹))
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR))
    dsimp only at hh
    simp only [ballComplCutoff_set,Real.sqrt_sq (by positivity : 0≤R⁻¹)] at hh
    simpa only [μ,B,Set.compl_ofPred,not_le] using hh
  have hi : Integrable (fun θ=>B.indicator (fun _=>R^2) θ) μ :=
    (integrable_const _).indicator hB
  have hm : Integrable (fun θ=>‖m θ‖^2) μ := (Lp.memLp m).integrable_norm_pow (by norm_num : 2≠0)
  have hpoint : ∀ᵐ θ ∂μ, ‖m θ‖^2≤B.indicator (fun _=>R^2) θ := by
    filter_upwards [ae_scaledBandDriftMultiplier σ hσ (show 0<R by linarith) (show 0<L by linarith),
      ae_scaledBandDriftMultiplier_support σ hσ (show 0<R by linarith) (show 0<L by linarith) hRL] with θ hθ hs
    by_cases hθB : θ∈B
    · rw [Set.indicator_of_mem hθB,hθ]
      have hθ' : ¬(R⁻¹)^2≤∑ j,‖θ j‖^2 := not_le_of_gt hθB
      rw [if_neg hθ',sub_zero]
      split <;> simp [Real.norm_eq_abs,abs_of_nonneg (show 0≤R by linarith),sq_nonneg]
    · rw [Set.indicator_of_notMem hθB,hs (le_of_not_gt hθB),norm_zero]
      norm_num
  have h := integral_mono_ae hm hi hpoint
  rw [integral_indicator hB,integral_const,measureReal_restrict_apply MeasurableSet.univ,
    Set.univ_inter,hmass] at h
  rw [←l2_norm_sq_eq_integral] at h
  have h' : ‖m‖^2≤1 := h.trans (by
    rw [smul_eq_mul]
    have hR₀ : R≠0 := by linarith
    have he : (R⁻¹)^2/(4*Real.pi)*R^2=(4*Real.pi)⁻¹ := by field_simp
    rw [he]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))
  nlinarith [norm_nonneg m]
end OrientedLines.Analysis

namespace OrientedLines
open Analysis
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem lineDrift_sub_lowFreqDrift_eq (i : OrientedAxis dfix)
    {σ : {j : Axis // j≠i.1}→ℝ} (K : Cutoff σ (2*Real.pi)) :
    lineDrift i-lowFreqDrift i K=multiplierField i (indicatorLp K) := by
  rw [lineDrift,lowFreqDrift,←multiplierField_torusCharLp_zero (T:=2*Real.pi) (i:=i),
    ←multiplierField_sub,sub_sub_cancel]

theorem ae_scaledBandDrift_eq (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) {R L : ℝ} (hR : 0<R) (hL : 0<L)
    (i : OrientedAxis dfix) (x : Lattice) :
    ∀ᵐ ω ∂environmentLaw dfix,
      realPartLp (translateLpC x (multiplierField i (scaledBandDriftMultiplier (σ i) (hσ i) hR hL))) ω =
        2*R*(cutoffFineDrift σ (fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hL)) i.val (translate x ω)-
          cutoffFineDrift σ (fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hR)) i.val (translate x ω)) := by
  let KR := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hR)
  let KL := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hL)
  let f := lineDrift i-lowFreqDrift i (KL i)
  let g := lineDrift i-lowFreqDrift i (KR i)
  have he : multiplierField i (scaledBandDriftMultiplier (σ i) (hσ i) hR hL)=(R:ℂ) • (f-g) := by
    rw [scaledBandDriftMultiplier,multiplierField_smul,multiplierField_sub]
    dsimp [f,g,KL,KR]
    rw [lineDrift_sub_lowFreqDrift_eq,lineDrift_sub_lowFreqDrift_eq]
  rw [he]
  filter_upwards [coeFn_realPartLp (translateLpC x ((R:ℂ) • (f-g))),
    coeFn_translateLpC x ((R:ℂ) • (f-g)),
    (measurePreserving_translate x).quasiMeasurePreserving.ae (Lp.coeFn_smul (R:ℂ) (f-g)),
    (measurePreserving_translate x).quasiMeasurePreserving.ae (Lp.coeFn_sub f g)] with ω h₁ h₂ h₃ h₄
  rw [h₁, h₂]
  change (((R:ℂ) • (f-g)) (translate x ω)).re=_
  rw [h₃]
  change ((R:ℂ)*((f-g) (translate x ω))).re=_
  rw [h₄]
  simp only [Pi.sub_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re]
  simp only [cutoffFineDrift,dif_pos i.property]
  change R*( (f (translate x ω)).re-(g (translate x ω)).re)=
    2*R*((f (translate x ω)).re/2-(g (translate x ω)).re/2)
  ring
end OrientedLines
