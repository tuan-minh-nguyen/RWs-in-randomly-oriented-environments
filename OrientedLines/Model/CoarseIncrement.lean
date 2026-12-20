module

public import OrientedLines.Model.DyadicProjection
public import OrientedLines.Model.StreamBand
public import OrientedLines.Model.StationaryFace
/-! # Spatial increments of the Fourier stream

The estimate (coarse.increments), its geometric sum, and its specialization
to the added stream at dyadic cutoffs.
-/

@[expose] public section

open Finset MeasureTheory Filter Set AddCircle
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines.Analysis
variable {ι : Type*} [Fintype ι]
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem norm_torusChar_sub_one_le_radius (z : ι→ℤ) (θ : ι→AddCircle (2*Real.pi)) :
    ‖torusChar z θ-1‖≤Real.sqrt (∑ j,(z j:ℝ)^2)*torusRadius θ := by
  have he : torusChar z θ = Complex.exp (((∑ j,profileRepresentative (θ j)*(z j:ℝ):ℝ):ℂ)*Complex.I) := by
    unfold torusChar
    simp_rw [fourier_profileRepresentative,←Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _=>by ring
  rw [he]
  refine (norm_exp_mul_I_sub_one_le _).trans ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j=>profileRepresentative (θ j)) (fun j=>(z j:ℝ))
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (torusRadius_nonneg _))).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity),torusRadius_sq]
  have hθ : (∑ j,(profileRepresentative (θ j))^2)=∑ j,‖θ j‖^2 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [←abs_profileRepresentative_eq_norm,sq_abs]
  rw [hθ] at h
  simpa only [mul_comm] using h

theorem norm_torusChar_sub_le_radius (x y : ι→ℤ) (θ : ι→AddCircle (2*Real.pi)) :
    ‖torusChar x θ-torusChar y θ‖≤Real.sqrt (∑ j,((x-y) j:ℝ)^2)*torusRadius θ := by
  rw [show x=y+(x-y) by abel,torusChar_add]
  -- Avoid rewriting the displacement on the right.
  have h := norm_torusChar_sub_one_le_radius (x-y) θ
  rw [show torusChar y θ*torusChar (x-y) θ-torusChar y θ=
    torusChar y θ*(torusChar (x-y) θ-1) by ring,norm_mul,norm_torusChar,one_mul]
  simpa only [add_sub_cancel_left] using h

theorem norm_charMul_sub_le_radius (m : Lp ℂ 2 (torusMeasure ι (2*Real.pi)))
    {A : ℝ} (hA : 0≤A)
    (hm : ∀ᵐ θ ∂torusMeasure ι (2*Real.pi), m θ≠0 → torusRadius θ≤A)
    (x y : ι→ℤ) :
    ‖charMul x m-charMul y m‖≤(Real.sqrt (∑ j,((x-y) j:ℝ)^2)*A)*‖m‖ := by
  let C := Real.sqrt (∑ j,((x-y) j:ℝ)^2)*A
  have hC : 0≤C := mul_nonneg (Real.sqrt_nonneg _) hA
  have h : ‖charMul x m-charMul y m‖≤‖(C:ℂ) • m‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (charMul x m) (charMul y m),coeFn_charMul x m,coeFn_charMul y m,
      Lp.coeFn_smul (C:ℂ) m,hm] with θ hxy hx hy hCθ hmθ
    rw [hxy,Pi.sub_apply,hx,hy,hCθ,Pi.smul_apply,smul_eq_mul,
      show torusChar x θ*m θ-torusChar y θ*m θ=(torusChar x θ-torusChar y θ)*m θ by ring]
    by_cases hz : m θ=0
    · simp [hz]
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_torusChar_sub_le_radius x y θ).trans (mul_le_mul_of_nonneg_left (hmθ hz) (Real.sqrt_nonneg _))
  simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC,C] using h
end OrientedLines.Analysis

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem norm_translate_complexStreamLp_sub_le (m : StreamMultipliers dfix (2*Real.pi))
    {ρ : ℝ} (hρ : 1<ρ) (hm : ∀ a j,supportedOnBand ρ (m a j))
    (x y : Lattice) (i j : Axis) :
    ‖translateLpC x (complexStreamLp m i j)-translateLpC y (complexStreamLp m i j)‖ ≤
      (Real.sqrt (∑ k,((x-y) k:ℝ)^2)*(2/ρ))*‖complexStreamLp m i j‖ := by
  unfold complexStreamLp
  rw [map_sum,map_sum,←Finset.sum_sub_distrib]
  simp_rw [translateLpC_multiplierField,←multiplierField_sub]
  apply norm_sum_multiplierField_le_of_norm_le _ _ _ (by positivity)
  intro a
  have hband : ∀ᵐ θ ∂torusMeasure {k : Axis // k≠a.1} (2*Real.pi),
      familyStreamCoeff m a i j θ≠0 → torusRadius θ≤2/ρ := by
    filter_upwards [supportedOnBand_familyStreamCoeff m hm a i j] with θ hθ hne
    exact (hθ hne).2.resolve_left (ne_of_gt hρ)
  refine (norm_charMul_sub_le_radius _ (by positivity : 0≤2/ρ) hband _ _).trans ?_
  gcongr
  classical
  let f : Axis → ℝ := fun k=>((x-y) k:ℝ)^2
  change (∑ k : {j : Axis // j≠a.1},f k.val)≤∑ k,f k
  rw [←Finset.sum_subtype (univ.erase a.1) (p:=fun j : Axis=>j≠a.1) (by simp) f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _=>sq_nonneg _

/-- (coarse.increments) for the actual finite-variance Fourier stream band. -/
theorem integral_multiplierPlaquette_band_increment_le (m : StreamMultipliers dfix (2*Real.pi))
    {ρ : ℝ} (hρ : 1<ρ) (hm : ∀ a j,supportedOnBand ρ (m a j))
    (hreal : ∀ a j,∀ᵐ ω ∂environmentLaw dfix,(multiplierField a (m a j) ω).im=0)
    (x y : Site 3) (i j : Axis) :
    (∫ ω,(multiplierPlaquette m ω x i j-multiplierPlaquette m ω y i j)^2 ∂environmentLaw dfix)≤
      (4/ρ^2)*(∑ k,((x-y) k:ℝ)^2)*(∫ ω,(multiplierPlaquette m ω 0 i j)^2 ∂environmentLaw dfix) := by
  let μ := environmentLaw dfix
  let H := complexStreamLp m i j
  have hx := ae_realPartLp_translate_complexStreamLp m x i j
  have hy := ae_realPartLp_translate_complexStreamLp m y i j
  have h0 := ae_realPartLp_complexStreamLp m i j
  have hxy : (∫ ω,(multiplierPlaquette m ω x i j-multiplierPlaquette m ω y i j)^2 ∂μ)=
      ‖transLp x (realPartLp H)-transLp y (realPartLp H)‖^2 := by
    rw [Analysis.l2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [hx,hy,Lp.coeFn_sub (transLp x (realPartLp H)) (transLp y (realPartLp H))] with ω h₁ h₂ h₃
    rw [h₃,Pi.sub_apply,h₁,h₂,Real.norm_eq_abs,sq_abs]
    rfl
  have hrealH := ae_im_complexStreamLp m hreal i j
  have hnorm0 : ‖H‖^2=(∫ ω,(multiplierPlaquette m ω 0 i j)^2 ∂μ) := by
    rw [←norm_realPartLp_eq _ hrealH,Analysis.l2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [h0] with ω hw
    rw [hw,Real.norm_eq_abs,sq_abs]
    simp [multiplierPlaquette,stationaryPlaquette]
  have h := norm_translate_complexStreamLp_sub_le m hρ hm x y i j
  have h' : ‖transLp x (realPartLp H)-transLp y (realPartLp H)‖≤
      (Real.sqrt (∑ k,((x-y) k:ℝ)^2)*(2/ρ))*‖H‖ := by
    rw [←realPartLp_translate,←realPartLp_translate,←map_sub]
    exact (norm_realPartLp_le _).trans h
  have h'' := pow_le_pow_left₀ (norm_nonneg _) h' 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),div_pow,hnorm0] at h''
  rw [hxy]
  exact h''.trans_eq (by ring)

end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem integral_multiplierPlaquette_increment_eq (m : StreamMultipliers dfix (2*Real.pi))
    (x y : Site 3) (i j : Axis) :
    (∫ ω,(multiplierPlaquette m ω x i j-multiplierPlaquette m ω y i j)^2 ∂environmentLaw dfix)=
      ‖streamLineCoeffs m x i j-streamLineCoeffs m y i j‖^2 := by
  rw [←(lineField dfix).norm_map,map_sub,Analysis.l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [ae_lineField_streamLineCoeffs m x i j,ae_lineField_streamLineCoeffs m y i j,
    Lp.coeFn_sub (lineField dfix (streamLineCoeffs m x i j)) (lineField dfix (streamLineCoeffs m y i j))] with ω hx hy hxy
  rw [hxy,Pi.sub_apply,hx,hy,Real.norm_eq_abs,sq_abs]
  rfl

theorem norm_streamLineCoeffs_band_increment_le (m : StreamMultipliers dfix (2*Real.pi))
    {ρ : ℝ} (hρ : 1<ρ) (hm : ∀ a j,supportedOnBand ρ (m a j))
    (hreal : ∀ a j,∀ᵐ ω ∂environmentLaw dfix,(multiplierField a (m a j) ω).im=0)
    (x y : Site 3) (i j : Axis) :
    ‖streamLineCoeffs m x i j-streamLineCoeffs m y i j‖ ≤
      (2/ρ)*Real.sqrt (∑ k,((x-y) k:ℝ)^2)*‖streamLineCoeffs m 0 i j‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [←integral_multiplierPlaquette_increment_eq,mul_pow,mul_pow,Real.sq_sqrt (by positivity),div_pow,
    ←integral_stationaryPlaquette_sq]
  simpa only [multiplierPlaquette,show (2:ℝ)^2=4 by norm_num] using integral_multiplierPlaquette_band_increment_le m hρ hm hreal x y i j

/-- Uniform increment bound for a sum of bands with radii increasing geometrically. -/
theorem norm_streamLineCoeffs_sum_band_increment_le
    (m : ℕ→StreamMultipliers dfix (2*Real.pi)) (n : ℕ)
    (R : ℝ) (hR : 1<R)
    (hm : ∀ b a j,supportedOnBand (R*2^b) (m b a j))
    (hreal : ∀ b a j,∀ᵐ ω ∂environmentLaw dfix,(multiplierField a (m b a j) ω).im=0)
    (x y : Site 3) (i j : Axis) (V : ℝ) (hV : 0≤V)
    (hvar : ∀ b∈range n,‖streamLineCoeffs (m b) 0 i j‖≤V) :
    ‖streamLineCoeffs (∑ b∈range n,m b) x i j-streamLineCoeffs (∑ b∈range n,m b) y i j‖≤
      4/R*Real.sqrt (∑ k,((x-y) k:ℝ)^2)*V := by
  rw [streamLineCoeffs_sum,streamLineCoeffs_sum,←Finset.sum_sub_distrib]
  let D := Real.sqrt (∑ k,((x-y) k:ℝ)^2)
  have hD : 0≤D := Real.sqrt_nonneg _
  calc
    _ ≤ ∑ b∈range n,‖streamLineCoeffs (m b) x i j-streamLineCoeffs (m b) y i j‖ := norm_sum_le _ _
    _ ≤ ∑ b∈range n,((2/R)*D*V)*(1/2:ℝ)^b := by
      apply Finset.sum_le_sum
      intro b hbmem
      have hb : 1<R*2^b := by
        have hp : (1:ℝ)≤2^b := one_le_pow₀ (by norm_num)
        nlinarith
      refine (norm_streamLineCoeffs_band_increment_le (m b) hb (hm b) (hreal b) x y i j).trans ?_
      calc
        _ ≤ (2/(R*2^b))*D*V := mul_le_mul_of_nonneg_left (hvar b hbmem) (by positivity)
        _ = _ := by rw [div_pow]; field_simp; simp
    _ = (2/R)*D*V*∑ b∈range n,(1/2:ℝ)^b := by rw [Finset.mul_sum]
    _ ≤ (2/R)*D*V*2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := sum_geometric_le (x:=(1/2:ℝ)) (by norm_num) (by norm_num) n
      norm_num at h ⊢
      exact h
    _ = _ := by ring

end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem streamLineCoeffs_dyadic_cutoff_sub_eq_sum
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) (N n : ℕ) (x : Site 3) (i j : Axis) :
    streamLineCoeffs (dyadicStreamCutoff σ hσ (N+n)-dyadicStreamCutoff σ hσ N) x i j=
      ∑ b∈range n,streamLineCoeffs (dyadicStreamBand σ hσ (N+b+1)) x i j := by
  rw [streamLineCoeffs_sub]
  unfold dyadicStreamCutoff
  rw [streamLineCoeffs_dyadic_sum,streamLineCoeffs_dyadic_sum,Finset.sum_range_add]
  simp only [dyadicStreamBand]
  abel

theorem norm_streamLineCoeffs_dyadic_cutoff_increment_le
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) (N n : ℕ) (x y : Site 3) (i j : Axis)
    (V : ℝ) (hV : 0≤V)
    (hvar : ∀ b∈range n,‖streamLineCoeffs (dyadicStreamBand σ hσ (N+b+1)) 0 i j‖≤V) :
    let m := dyadicStreamCutoff σ hσ (N+n)-dyadicStreamCutoff σ hσ N
    ‖streamLineCoeffs m x i j-streamLineCoeffs m y i j‖≤
      (2/(2:ℝ)^N)*Real.sqrt (∑ k,((x-y) k:ℝ)^2)*V := by
  dsimp only
  let m := fun b=>dyadicStreamBand σ hσ (N+b+1)
  have hband (b : ℕ) (a : OrientedAxis dfix) (j : {j : Axis // j≠a.1}) :
      supportedOnBand (((2:ℝ)^(N+1))*2^b) (m b a j) := by
    rw [←pow_add,show N+1+b=N+b+1 by omega]
    exact supportedOnBand_dyadicStreamBand σ hσ _ _ _
  have hR : (1:ℝ)<2^(N+1) := by
    rw [pow_succ]
    have h : (1:ℝ)≤2^N := one_le_pow₀ (by norm_num)
    linarith
  have h := norm_streamLineCoeffs_sum_band_increment_le m n (2^(N+1)) hR hband
    (fun b=>ae_im_dyadicStreamBand σ hσ _) x y i j V hV hvar
  rw [streamLineCoeffs_sum,streamLineCoeffs_sum] at h
  simp only [streamLineCoeffs_dyadic_cutoff_sub_eq_sum]
  refine h.trans_eq ?_
  rw [pow_succ]
  ring

/-- In a cube of side 2^N the normalized variance of the variation of the
added stream is bounded by a constant times the single-band normalized variance. -/
theorem norm_sq_streamLineCoeffs_dyadic_corner_increment_le
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) (N n : ℕ) (x y : Site 3) (i j : Axis)
    (hxy : ∀ k,|(x k-y k:ℤ)|≤(2:ℤ)^N)
    (s : Axis→ℝ) (hs : ∀ k,0<s k) {V : ℝ} (hV : 0≤V)
    (hvar : ∀ b∈range n,‖streamLineCoeffs (dyadicStreamBand σ hσ (N+b+1)) 0 i j‖^2/(s i*s j)≤V) :
    let m := dyadicStreamCutoff σ hσ (N+n)-dyadicStreamCutoff σ hσ N
    ‖streamLineCoeffs m x i j-streamLineCoeffs m y i j‖^2/(s i*s j)≤12*V := by
  dsimp only
  let A := Real.sqrt (V*(s i*s j))
  have hA : 0≤A := Real.sqrt_nonneg _
  have hp : 0<s i*s j := mul_pos (hs i) (hs j)
  have hv (b : ℕ) (hb : b∈range n) : ‖streamLineCoeffs (dyadicStreamBand σ hσ (N+b+1)) 0 i j‖≤A := by
    apply (sq_le_sq₀ (norm_nonneg _) hA).mp
    rw [Real.sq_sqrt (mul_nonneg hV hp.le)]
    exact (div_le_iff₀ hp).mp (hvar b hb)
  have hh := norm_streamLineCoeffs_dyadic_cutoff_increment_le σ hσ N n x y i j A hA hv
  dsimp only at hh
  have hh' := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),div_pow,show (2:ℝ)^2=4 by norm_num,
    Real.sq_sqrt (mul_nonneg hV hp.le)] at hh'
  have hsum : (∑ k : Axis,((x-y) k:ℝ)^2)≤3*((2:ℝ)^N)^2 := by
    calc
      _ ≤ ∑ k : Axis,((2:ℝ)^N)^2 := by
        apply Finset.sum_le_sum
        intro k _
        have hx : |((x-y) k:ℝ)|≤(2:ℝ)^N := by exact_mod_cast hxy k
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
      _ = _ := by simp
  refine (div_le_iff₀ hp).mpr (hh'.trans ?_)
  calc
    _ ≤ (4/((2:ℝ)^N)^2)*(3*((2:ℝ)^N)^2)*(V*(s i*s j)) := by gcongr
    _ = _ := by field_simp; ring

end OrientedLines
