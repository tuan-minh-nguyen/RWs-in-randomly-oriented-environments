module
public import OrientedLines.Model.OccupationScale

/-! # The summable occupation probability in Lemma 6.2 -/
@[expose] public section
open MeasureTheory Set Finset Filter
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {dfix R : ℕ} [NeZero R]

theorem occupation_summav_of_bound
    (f : ShiftedEnvironment dfix R→ℝ) {s C : ℝ} (hs : 2≤s) (hC : 0≤C)
    (T m : ℝ≥0) (hT : 0<T) (hm : 1≤m)
    (hscale : (R:ℝ)^2/(T:ℝ)≤(s^204)⁻¹)
    {β : ℝ} (hβ : β≤1)
    (hbound : let D := (R:ℝ)*s^82
      let a := (T:ℝ)/(3*s)
      shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R | ∃ t≤T*m,
        3*a < |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))-
          (∫ w,f w ∂shiftedEnvironmentLaw R dfix)) t z.1.2|} ≤
      ENNReal.ofReal (107136*((T:ℝ)*(m:ℝ))*D^2*(1+Real.log (1+(T:ℝ)*(m:ℝ)/D^2))*(C*s^6)/a^2+
        72*((T:ℝ)*(m:ℝ))*(C*(R:ℝ)^2*s^10)/a^2+
        ((T:ℝ)*(m:ℝ))*(C*s^16*Real.sqrt ((R:ℝ)/D))/a)) :
    shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R | ∃ t≤T*m,
      (T:ℝ)*s^(-β) < |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))-
        (∫ w,f w ∂shiftedEnvironmentLaw R dfix)) t z.1.2|}≤
      ENNReal.ofReal (C*(m:ℝ)*(964224*(1+2*Real.sqrt (1+(m:ℝ)))+648+3)*(s^12)⁻¹) := by
  dsimp only at hbound
  have hR : 0<(R:ℝ) := by exact_mod_cast NeZero.pos R
  have hs₁ : 1≤s := by linarith
  have hs₀ : 0<s := by linarith
  let D := (R:ℝ)*s^82
  have hD : 0<D := by dsimp [D];positivity
  obtain ⟨_,hDscale,hRscale,hEscale⟩ := occupation_scales_of_radius hR (show (0:ℝ)<T from hT) hs hscale
  have hβ' : s⁻¹≤s^(-β) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hs₁ (by linarith)
  have ha : 3*((T:ℝ)/(3*s))≤(T:ℝ)*s^(-β) := by
    calc
      _ = (T:ℝ)*s⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hβ' T.coe_nonneg
  refine (measure_mono (t:={z : ShiftedWalkSpace dfix R | ∃ t≤T*m,
    3*((T:ℝ)/(3*s)) < |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))-
          (∫ w,f w ∂shiftedEnvironmentLaw R dfix)) t z.1.2|}) ?_).trans (hbound.trans ?_)
  · rintro z ⟨t,ht,h⟩
    exact ⟨t,ht,ha.trans_lt h⟩
  · exact ENNReal.ofReal_le_ofReal (occupation_three_term_scale_le (show (0:ℝ)<T from hT)
      m.coe_nonneg hR hD hs₁ hC hDscale hRscale hEscale)

omit [NeZero R] in
theorem exists_dyadic_energy_summav (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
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
        ∀ (T m : ℝ≥0),0<T → 1≤m → (R:ℝ)^2/(T:ℝ)≤(s^204)⁻¹ → ∀ β : ℝ,β≤1 →
        shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R | ∃ t≤T*m,
          (T:ℝ)*s^(-β) < |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))-
            (∫ w,f w ∂ν)) t z.1.2|}≤
          ENNReal.ofReal (C*(m:ℝ)*(964224*(1+2*Real.sqrt (1+(m:ℝ)))+648+3)*(s^12)⁻¹) := by
  obtain ⟨C,hC,h⟩ := exists_dyadic_energy_occupation hd
  refine ⟨C,hC,?_⟩
  filter_upwards [h,tendsto_atTop.1 (tendsto_dyadicDiffusivity_atTop hd) 2] with l hl hs
  dsimp only at hl ⊢
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let κ := multiplierPlaquette (dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  let U := dyadicBox l
  let hU := dyadicBox_pos l
  intro p q hp
  let f := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumDensity hU (κ ω) (p,q))
  intro T m hT hm hscale β hβ
  have hR : 0<(R:ℝ) := by positivity
  have hR' : (R:ℝ)=(2:ℝ)^l := by simp [R]
  have hs' : 2≤s := hs
  obtain ⟨hD,_,_,_⟩ := occupation_scales_of_radius hR (show (0:ℝ)<T from hT) hs' hscale
  let D := (R:ℝ)*s^82
  have hD' : 4*(2:ℝ)^l≤D := by rw [←hR'];exact hD
  have hm₀ : 0<m := zero_lt_one.trans_le hm
  let a := (T:ℝ)/(3*s)
  have ha : 0<a := by dsimp [a];positivity
  have hh := hl p q hp D hD' (T*m) (mul_pos hT hm₀) a ha
  refine occupation_summav_of_bound f hs' hC.le T m hT hm hscale hβ ?_
  dsimp only
  have hR2 : (2:ℝ)^(2*l)=(R:ℝ)^2 := by rw [hR',Nat.mul_comm 2 l,pow_mul]
  rw [hR2] at hh
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  push_cast
  have hpow : s^11≤s^16 := pow_le_pow_right₀ (by linarith) (by decide)
  have hfac : C*s^11*Real.sqrt ((2:ℝ)^l/D)≤C*s^16*Real.sqrt ((R:ℝ)/D) := by rw [hR'];gcongr
  gcongr

omit [NeZero R] in
theorem exists_dyadic_defect_summav (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let U := dyadicBox l
      let hU := dyadicBox_pos l
      let ν := shiftedEnvironmentLaw R dfix
        let f := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
        ∀ (T m : ℝ≥0),0<T → 1≤m → (R:ℝ)^2/(T:ℝ)≤(s^204)⁻¹ → ∀ β : ℝ,β≤1 →
        shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R | ∃ t≤T*m,
          (T:ℝ)*s^(-β) < |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))-
            (∫ w,f w ∂ν)) t z.1.2|}≤
          ENNReal.ofReal (C*(m:ℝ)*(964224*(1+2*Real.sqrt (1+(m:ℝ)))+648+3)*(s^12)⁻¹) := by
  obtain ⟨C,hC,h⟩ := exists_dyadic_defect_occupation hd
  refine ⟨C,hC,?_⟩
  filter_upwards [h,tendsto_atTop.1 (tendsto_dyadicDiffusivity_atTop hd) 2] with l hl hs
  dsimp only at hl ⊢
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let κ := multiplierPlaquette (dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  let U := dyadicBox l
  let hU := dyadicBox_pos l
  let f := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
  intro T m hT hm hscale β hβ
  have hR : 0<(R:ℝ) := by positivity
  have hR' : (R:ℝ)=(2:ℝ)^l := by simp [R]
  have hs' : 2≤s := hs
  obtain ⟨hD,_,_,_⟩ := occupation_scales_of_radius hR (show (0:ℝ)<T from hT) hs' hscale
  let D := (R:ℝ)*s^82
  have hD' : 4*(2:ℝ)^l≤D := by rw [←hR'];exact hD
  have hm₀ : 0<m := zero_lt_one.trans_le hm
  let a := (T:ℝ)/(3*s)
  have ha : 0<a := by dsimp [a];positivity
  have hh := hl D hD' (T*m) (mul_pos hT hm₀) a ha
  refine occupation_summav_of_bound f hs' hC.le T m hT hm hscale hβ ?_
  dsimp only
  have hR2 : (2:ℝ)^(2*l)=(R:ℝ)^2 := by rw [hR',Nat.mul_comm 2 l,pow_mul]
  rw [hR2] at hh
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  push_cast
  have hpow : s^11≤s^16 := pow_le_pow_right₀ (by linarith) (by decide)
  have hfac : C*s^11*Real.sqrt ((2:ℝ)^l/D)≤C*s^16*Real.sqrt ((R:ℝ)/D) := by rw [hR'];gcongr
  gcongr

omit [NeZero R] in
theorem exists_dyadic_transport_summav (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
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
        ∀ (T m : ℝ≥0),0<T → 1≤m → (R:ℝ)^2/(T:ℝ)≤(s^204)⁻¹ → ∀ β : ℝ,β≤1 →
        shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R | ∃ t≤T*m,
          (T:ℝ)*s^(-β) < |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))-
            (∫ w,f w ∂ν)) t z.1.2|}≤
          ENNReal.ofReal (C*(m:ℝ)*(964224*(1+2*Real.sqrt (1+(m:ℝ)))+648+3)*(s^12)⁻¹) := by
  obtain ⟨C,hC,h⟩ := exists_dyadic_transport_occupation hd
  refine ⟨C,hC,?_⟩
  filter_upwards [h,tendsto_atTop.1 (tendsto_dyadicDiffusivity_atTop hd) 2] with l hl hs
  dsimp only at hl ⊢
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let σ := lineStreamDiagonal dfix s 1
  let K := fun i : OrientedAxis dfix=>ballComplCutoff (T:=2*Real.pi)
    (lineStreamDiagonal_pos (dfix:=dfix) (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one i)
    (inv_pos.mpr (show 0<(2:ℝ)^l by positivity))
  let κ := multiplierPlaquette (dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  intro i hi
  let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
  let f := shiftedTransportDensity (cutoffLowDrift σ K) (shiftedCorrector (R:=R) κ P)
  intro T m hT hm hscale β hβ
  have hR : 0<(R:ℝ) := by positivity
  have hR' : (R:ℝ)=(2:ℝ)^l := by simp [R]
  have hs' : 2≤s := hs
  obtain ⟨hD,_,_,_⟩ := occupation_scales_of_radius hR (show (0:ℝ)<T from hT) hs' hscale
  let D := (R:ℝ)*s^82
  have hD' : 4*(2:ℝ)^l≤D := by rw [←hR'];exact hD
  have hm₀ : 0<m := zero_lt_one.trans_le hm
  let a := (T:ℝ)/(3*s)
  have ha : 0<a := by dsimp [a];positivity
  have hh := hl i hi D hD' (T*m) (mul_pos hT hm₀) a ha
  refine occupation_summav_of_bound f hs' hC.le T m hT hm hscale hβ ?_
  dsimp only
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  push_cast
  have hpow : s^4≤s^6 := pow_le_pow_right₀ (by linarith) (by decide)
  have hL : 0≤Real.log (1+(T:ℝ)*(m:ℝ)/D^2) :=
    Real.log_nonneg (by linarith [show 0≤(T:ℝ)*(m:ℝ)/D^2 by positivity])
  have hJ : 0≤72*((T:ℝ)*(m:ℝ))*(C*(R:ℝ)^2*s^10)/a^2 := by positivity
  rw [←hR']
  calc
    _ ≤ 107136*((T:ℝ)*(m:ℝ))*D^2*(1+Real.log (1+(T:ℝ)*(m:ℝ)/D^2))*(C*s^6)/a^2+
      ((T:ℝ)*(m:ℝ))*(C*s^16*Real.sqrt ((R:ℝ)/D))/a := by gcongr
    _ ≤ _ := by dsimp [D,a] at hJ ⊢;linarith

end OrientedLines
