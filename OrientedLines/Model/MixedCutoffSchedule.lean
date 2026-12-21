module
public import OrientedLines.Model.OccupationSummav
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The dyadic cutoff in the mixed-direction proof -/
@[expose] public section
open Filter MeasureTheory Set Finset
open scoped Topology ENNReal NNReal
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- The manuscript's dyadic exponent, for large T. The nonnegative
floor only changes irrelevant small values of T. -/
noncomputable def mixedCutoffIndex (A : ℕ) (T : ℝ) : ℕ :=
  ⌊Real.logb 2 (Real.sqrt T/(Real.log T)^A)⌋₊

theorem tendsto_mixedCutoffArgument (A : ℕ) :
    Tendsto (fun T : ℝ=>Real.sqrt T/(Real.log T)^A) atTop atTop := by
  have h := (isLittleO_log_rpow_rpow_atTop (A:ℝ) (s:=1/4) (by norm_num)).tendsto_div_nhds_zero
  have h' : ∀ᶠ T : ℝ in atTop,(Real.log T)^A≤T^(1/4:ℝ) := by
    filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_gt_atTop (0:ℝ)] with T hT hpos
    rw [Real.rpow_natCast] at hT
    exact (div_lt_iff₀ (Real.rpow_pos_of_pos hpos _)).1 hT |>.le.trans_eq (one_mul _)
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (show 0<(1/4:ℝ) by norm_num))
  filter_upwards [h',eventually_gt_atTop (1:ℝ)] with T hT hpos
  have hL : 0<Real.log T := Real.log_pos hpos
  have hT₀ : 0<T := by linarith
  rw [le_div_iff₀ (pow_pos hL _)]
  calc
    _ ≤ T^(1/4:ℝ)*T^(1/4:ℝ) := mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg hT₀.le _)
    _ = Real.sqrt T := by rw [←Real.rpow_add hT₀,Real.sqrt_eq_rpow]; norm_num

theorem tendsto_mixedCutoffIndex (A : ℕ) :
    Tendsto (mixedCutoffIndex A) atTop atTop := by
  have h : Tendsto (Real.logb 2) atTop atTop := by
    unfold Real.logb
    exact Real.tendsto_log_atTop.atTop_mul_const (inv_pos.2 (Real.log_pos (by norm_num)))
  exact tendsto_nat_floor_atTop.comp (h.comp (tendsto_mixedCutoffArgument A))

theorem eventually_mixedCutoff_bounds (A : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      let R := (2:ℝ)^(mixedCutoffIndex A T)
      Real.sqrt T/(2*(Real.log T)^A) < R ∧ R≤Real.sqrt T/(Real.log T)^A := by
  filter_upwards [(tendsto_mixedCutoffArgument A).eventually_ge_atTop 1,eventually_gt_atTop (1:ℝ)] with T harg hT
  dsimp only
  let x := Real.sqrt T/(Real.log T)^A
  have hx : 0<x := zero_lt_one.trans_le harg
  have hy : 0≤Real.logb 2 x := Real.logb_nonneg (by norm_num) harg
  let n := mixedCutoffIndex A T
  have hn : (n:ℝ)≤Real.logb 2 x := Nat.floor_le hy
  have hn' : Real.logb 2 x<(n:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) hn
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) hn'
  rw [Real.rpow_natCast,Real.rpow_logb (by norm_num) (by norm_num) hx] at h₁
  rw [Real.rpow_logb (by norm_num) (by norm_num) hx,Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_one] at h₂
  have h₃ : x/2<(2:ℝ)^n := (div_lt_iff₀ (by norm_num)).2 h₂
  exact ⟨by dsimp [x] at h₃;convert h₃ using 1 <;> ring,h₁⟩

/-- A strong enough separation for all occupation estimates. The
integer A may be taken arbitrarily large; A≥107 already suffices. -/
theorem eventually_mixedCutoff_occupation_scale {dfix : ℕ} (hd : 0<dfix)
    (A : ℕ) (hA : 107≤A) :
    ∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let s := dyadicDiffusivity hd zero_lt_one l
      ((2:ℝ)^l)^2/T≤(s^204)⁻¹ := by
  let B := 1+12288*Real.pi
  have hB : 0<B := by dsimp [B];positivity
  filter_upwards [eventually_mixedCutoff_bounds A,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (B^204))] with T hR hT hL
  dsimp only at hR ⊢
  let l := mixedCutoffIndex A T
  let R := (2:ℝ)^l
  let s := dyadicDiffusivity hd zero_lt_one l
  let L := Real.log T
  have hL₁ : 1≤L := (le_max_left _ _).trans hL
  have hL₂ : B^204≤L := (le_max_right _ _).trans hL
  have hL₀ : 0<L := by linarith
  have hT₀ : 0<T := by linarith
  have hR₀ : 0<R := by positivity
  have hs : 0<s := dyadicDiffusivity_pos _ _ _
  have hpow : 1≤L^A := one_le_pow₀ hL₁
  have hRT : R≤T := by
    refine hR.2.trans ((div_le_self (Real.sqrt_nonneg _) hpow).trans ?_)
    have hh : 1≤Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT.le
    nlinarith only [Real.sq_sqrt hT₀.le, mul_nonneg (Real.sqrt_nonneg T) (sub_nonneg.mpr hh)]
  have hlog : Real.log R≤L := Real.log_le_log hR₀ hRT
  have hsB : s≤B*L := by
    have hh := dyadicDiffusivity_initial_bound hd zero_lt_one l
    change s≤1+6144*Real.pi*(1+Real.log R)/1 at hh
    dsimp [B]
    have hp := Real.pi_pos
    nlinarith only [hh,hL₁,mul_le_mul_of_nonneg_left hlog (show 0≤6144*Real.pi by positivity),
      mul_le_mul_of_nonneg_left hL₁ (show 0≤6144*Real.pi by positivity)]
  have hS : s^204≤L^(2*A) := by
    calc
      _ ≤ (B*L)^204 := pow_le_pow_left₀ hs.le hsB _
      _ = B^204*L^204 := by rw [mul_pow]
      _ ≤ L*L^204 := mul_le_mul_of_nonneg_right hL₂ (by positivity)
      _ = L^205 := by ring
      _ ≤ _ := pow_le_pow_right₀ hL₁ (by omega)
  have hR2 : R^2/T≤(L^(2*A))⁻¹ := by
    calc
      _ ≤ (Real.sqrt T/L^A)^2/T := div_le_div_of_nonneg_right (pow_le_pow_left₀ hR₀.le hR.2 _) hT₀.le
      _ = _ := by rw [div_pow,Real.sq_sqrt hT₀.le,Nat.mul_comm 2 A,pow_mul];field_simp
  exact hR2.trans (inv_anti₀ (by positivity) hS)

theorem exists_mixed_energy_summav {dfix : ℕ} (hd : dfix=2∨dfix=3) (A : ℕ) (hA : 107≤A) :
    ∃ C>0, ∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let U := dyadicBox l
      let hU := dyadicBox_pos l
      let ν := shiftedEnvironmentLaw R dfix
      ∀ (p q : Axis→ℝ), CorrectorDatum dfix s p q →
        let f := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumDensity hU (κ ω) (p,q))
        ∀ (m : ℝ≥0),1≤m → ∀ β : ℝ,β≤1 →
        shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
          T*s^(-β) < |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))-
            (∫ w,f w ∂ν)) t z.1.2|}≤
          ENNReal.ofReal (C*(m:ℝ)*(964224*(1+2*Real.sqrt (1+(m:ℝ)))+648+3)*(s^12)⁻¹) := by
  obtain ⟨C,hC,h⟩ := exists_dyadic_energy_summav hd
  refine ⟨C,hC,?_⟩
  filter_upwards [(tendsto_mixedCutoffIndex A).eventually h,
    eventually_mixedCutoff_occupation_scale (show 0<dfix by omega) A hA,
    eventually_gt_atTop (0:ℝ)] with T hT hscale hT₀
  dsimp only at hT hscale ⊢
  have hpos : 0<T.toNNReal := Real.toNNReal_pos.2 hT₀
  have hreal : (T.toNNReal:ℝ)=T := Real.coe_toNNReal T hT₀.le
  have hs : (((2:ℕ)^(mixedCutoffIndex A T):ℕ):ℝ)^2/(T.toNNReal:ℝ)≤
      (dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)^204)⁻¹ := by
    push_cast
    rwa [hreal]
  intro p q hp m hm β hβ
  simpa only [hreal] using hT p q hp T.toNNReal m hpos hm hs β hβ

theorem exists_mixed_defect_summav {dfix : ℕ} (hd : dfix=2∨dfix=3) (A : ℕ) (hA : 107≤A) :
    ∃ C>0, ∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let U := dyadicBox l
      let hU := dyadicBox_pos l
      let ν := shiftedEnvironmentLaw R dfix
        let f := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
        ∀ (m : ℝ≥0),1≤m → ∀ β : ℝ,β≤1 →
        shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
          T*s^(-β) < |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))-
            (∫ w,f w ∂ν)) t z.1.2|}≤
          ENNReal.ofReal (C*(m:ℝ)*(964224*(1+2*Real.sqrt (1+(m:ℝ)))+648+3)*(s^12)⁻¹) := by
  obtain ⟨C,hC,h⟩ := exists_dyadic_defect_summav hd
  refine ⟨C,hC,?_⟩
  filter_upwards [(tendsto_mixedCutoffIndex A).eventually h,
    eventually_mixedCutoff_occupation_scale (show 0<dfix by omega) A hA,
    eventually_gt_atTop (0:ℝ)] with T hT hscale hT₀
  dsimp only at hT hscale ⊢
  have hpos : 0<T.toNNReal := Real.toNNReal_pos.2 hT₀
  have hreal : (T.toNNReal:ℝ)=T := Real.coe_toNNReal T hT₀.le
  have hs : (((2:ℕ)^(mixedCutoffIndex A T):ℕ):ℝ)^2/(T.toNNReal:ℝ)≤
      (dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)^204)⁻¹ := by
    push_cast
    rwa [hreal]
  intro m hm β hβ
  simpa only [hreal] using hT T.toNNReal m hpos hm hs β hβ

theorem exists_mixed_transport_summav {dfix : ℕ} (hd : dfix=2∨dfix=3) (A : ℕ) (hA : 107≤A) :
    ∃ C>0, ∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let σ := lineStreamDiagonal dfix s 1
      let K := fun i : OrientedAxis dfix=>ballComplCutoff (T:=2*Real.pi)
        (lineStreamDiagonal_pos (dfix:=dfix) (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one i)
        (inv_pos.mpr (show 0<(2:ℝ)^l by positivity))
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let ν := shiftedEnvironmentLaw R dfix
      ∀ i : Axis,i.val<dfix →
        let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
        let f := shiftedTransportDensity (cutoffLowDrift σ K) (shiftedCorrector (R:=R) κ P)
        ∀ (m : ℝ≥0),1≤m → ∀ β : ℝ,β≤1 →
        shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
          T*s^(-β) < |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))-
            (∫ w,f w ∂ν)) t z.1.2|}≤
          ENNReal.ofReal (C*(m:ℝ)*(964224*(1+2*Real.sqrt (1+(m:ℝ)))+648+3)*(s^12)⁻¹) := by
  obtain ⟨C,hC,h⟩ := exists_dyadic_transport_summav hd
  refine ⟨C,hC,?_⟩
  filter_upwards [(tendsto_mixedCutoffIndex A).eventually h,
    eventually_mixedCutoff_occupation_scale (show 0<dfix by omega) A hA,
    eventually_gt_atTop (0:ℝ)] with T hT hscale hT₀
  dsimp only at hT hscale ⊢
  have hpos : 0<T.toNNReal := Real.toNNReal_pos.2 hT₀
  have hreal : (T.toNNReal:ℝ)=T := Real.coe_toNNReal T hT₀.le
  have hs : (((2:ℕ)^(mixedCutoffIndex A T):ℕ):ℝ)^2/(T.toNNReal:ℝ)≤
      (dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)^204)⁻¹ := by
    push_cast
    rwa [hreal]
  intro i hi m hm β hβ
  simpa only [hreal] using hT i hi T.toNNReal m hpos hm hs β hβ

end OrientedLines
