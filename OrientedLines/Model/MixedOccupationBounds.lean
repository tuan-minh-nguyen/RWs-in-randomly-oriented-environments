module
public import OrientedLines.Model.MixedDefectDecay
public import OrientedLines.Model.MixedMeanEnergy
public import OrientedLines.Model.MixedBracketEstimates

/-! # Occupation bounds on the high-probability event in Section 6.2 -/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem walkOccupation_centered (f : Lattice→ℝ) (b : ℝ) (t : ℝ≥0) (z : WalkSpace) :
    walkOccupation (fun x=>f x-b) t z=walkOccupation f t z-(t:ℝ)*b := by
  change walkOccupation (fun x=>f x+(-b)) t z=_
  rw [walkOccupation_add_fun]
  have hc : walkOccupation (fun _=>-b) t z=-(t:ℝ)*b := by
    unfold walkOccupation
    rw [intervalIntegral.integral_const]
    simp
  rw [hc]
  ring

variable {dfix R : ℕ} [NeZero R]

/-- An upper bound at the end of the interval from the centered
occupation event, retaining the exact expectation. -/
theorem measure_shifted_occupation_upper_le_centered (f : ShiftedEnvironment dfix R→ℝ)
    (b a : ℝ) (S : ℝ≥0) :
    shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R |
      (S:ℝ)*b+a < walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))) S z.1.2}≤
    shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R | ∃ t≤S,
      a < |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))-b) t z.1.2|} := by
  apply measure_mono
  intro z hz
  change (S:ℝ)*b+a<walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))) S z.1.2 at hz
  refine ⟨S,le_rfl,?_⟩
  rw [walkOccupation_centered]
  exact (show a<walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))) S z.1.2-(S:ℝ)*b by
      linarith only [hz]).trans_le (le_abs_self _)

omit [NeZero R] in
theorem exists_mixed_defect_occupation_upper {dfix : ℕ} (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) :
    ∃ β C D : ℝ,0<β ∧ β<1/4 ∧ 0<C ∧ 0<D ∧ ∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let U := dyadicBox l
      let hU := dyadicBox_pos l
      let g := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
      ∀ m : ℝ≥0, 1≤m →
        shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R |
          (C*(m:ℝ)+1)*T*s^(-β) <
            walkOccupation (fun x=>g (shiftedTranslate x (z.1.1,z.2))) (T.toNNReal*m) z.1.2} ≤
          ENNReal.ofReal (D*(m:ℝ)*(964224*(1+2*Real.sqrt (1+(m:ℝ)))+648+3)*(s^12)⁻¹) := by
  obtain ⟨β,C,hβ,hβ',hC,hdec⟩ := exists_mixed_defect_power_decay hd A
  obtain ⟨D,hD,hocc⟩ := exists_mixed_defect_summav hd A hA
  obtain ⟨_,_,hmean⟩ := exists_stationary_dyadic_defect hd
  refine ⟨β,C,D,hβ,hβ',hC,hD,?_⟩
  filter_upwards [hdec,hocc,(tendsto_mixedCutoffIndex A).eventually hmean,eventually_gt_atTop (0:ℝ)] with T hδ hT hmean hT₀
  dsimp only at hT hmean ⊢
  let l := mixedCutoffIndex A T
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let κ := multiplierPlaquette (dyadicMultipliers dfix
    (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  let U := dyadicBox l
  let hU := dyadicBox_pos l
  let g := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
  let b := ∫ w,g w ∂shiftedEnvironmentLaw R dfix
  have hb : b≤C*s^(-β) := by
    have hmean' : b=dyadicDefect (show 0<dfix by omega) zero_lt_one l := hmean.2.2.2.2.2.2
    rw [hmean']
    exact hδ
  intro m hm
  refine (measure_mono (t:={z | ((T.toNNReal*m:ℝ≥0):ℝ)*b+T*s^(-β)<
      walkOccupation (fun x=>g (shiftedTranslate x (z.1.1,z.2))) (T.toNNReal*m) z.1.2}) ?_).trans
      ((measure_shifted_occupation_upper_le_centered g b (T*s^(-β)) (T.toNNReal*m)).trans
        (hT m hm β (by linarith)))
  intro z hz
  have he := mul_le_mul_of_nonneg_left hb (show 0≤(T:ℝ)*(m:ℝ) by positivity)
  rw [NNReal.coe_mul,Real.coe_toNNReal T hT₀.le]
  exact (show T*(m:ℝ)*b+T*s^(-β)≤(C*(m:ℝ)+1)*T*s^(-β) by nlinarith only [he]).trans_lt hz

omit [NeZero R] in
theorem exists_mixed_energy_occupation_upper {dfix : ℕ} (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) :
    ∃ C D : ℝ,0<C ∧ 0<D ∧ ∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let U := dyadicBox l
      let hU := dyadicBox_pos l
      ∀ p : Axis→ℝ,(∑ i,p i^2)≤4 → (∀ i : Axis,dfix ≤ i.val → p i=0) →
        let d := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumDensity hU (κ ω) (p,s • p))
        ∀ m : ℝ≥0, 1≤m → ∀ β : ℝ,0≤β → β≤1 →
          shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R |
            (C*(m:ℝ)+1)*T*s <
              walkOccupation (fun x=>d (shiftedTranslate x (z.1.1,z.2))) (T.toNNReal*m) z.1.2} ≤
            ENNReal.ofReal (D*(m:ℝ)*(964224*(1+2*Real.sqrt (1+(m:ℝ)))+648+3)*(s^12)⁻¹) := by
  obtain ⟨b,C,hb,hb',hC,hdec⟩ := exists_mixed_defect_power_decay hd A
  obtain ⟨D,hD,hocc⟩ := exists_mixed_energy_summav hd A hA
  obtain ⟨_,_,hmean⟩ := exists_stationary_dyadic_energy hd
  refine ⟨4*(2+C),D,by positivity,hD,?_⟩
  filter_upwards [hdec,hocc,(tendsto_mixedCutoffIndex A).eventually hmean,eventually_gt_atTop (0:ℝ)] with T hδ hT hmean hT₀
  dsimp only at hT hmean ⊢
  let l := mixedCutoffIndex A T
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let κ := multiplierPlaquette (dyadicMultipliers dfix
    (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  let U := dyadicBox l
  let hU := dyadicBox_pos l
  have hs : 1≤s := dyadicDiffusivity_ge _ _ _
  have hδC : dyadicDefect (show 0<dfix by omega) zero_lt_one l≤C :=
    hδ.trans (mul_le_of_le_one_right hC.le (Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)))
  intro p hp hp₀
  let d := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumDensity hU (κ ω) (p,s • p))
  let E := ∫ w,d w ∂shiftedEnvironmentLaw R dfix
  have hP : CorrectorDatum dfix s p (s • p) := Or.inl ⟨hp,hp₀,rfl⟩
  have hEeq := (hmean p (s • p) hP).2.2.2.2.2.2
  have hE : E≤4*(2+C)*s := by
    have hphys := (dyadic_physical_mean_bounds (show 0<dfix by omega) l p hp₀).2
    change E= _ at hEeq
    rw [←hEeq] at hphys
    have hp₀' : 0≤∑ i,p i^2 := Finset.sum_nonneg fun i _=>sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hδC (show 0≤s*(∑ i,p i^2) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hp (show 0≤(2+C)*s by positivity)
    nlinarith only [hphys,h1,h2]
  intro m hm β hβ hβ₁
  refine (measure_mono (t:={z | ((T.toNNReal*m:ℝ≥0):ℝ)*E+T*s^(-β)<
      walkOccupation (fun x=>d (shiftedTranslate x (z.1.1,z.2))) (T.toNNReal*m) z.1.2}) ?_).trans
      ((measure_shifted_occupation_upper_le_centered d E (T*s^(-β)) (T.toNNReal*m)).trans
        (hT p (s • p) hP m hm β hβ₁))
  intro z hz
  have he := mul_le_mul_of_nonneg_left hE (show 0≤T*(m:ℝ) by positivity)
  have hsmall : s^(-β)≤s := (Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)).trans hs
  rw [NNReal.coe_mul,Real.coe_toNNReal T hT₀.le]
  exact (show T*(m:ℝ)*E+T*s^(-β)≤(4*(2+C)*(m:ℝ)+1)*T*s by
    nlinarith only [he,mul_le_mul_of_nonneg_left hsmall hT₀.le]).trans_lt hz

omit [NeZero R] in
theorem exists_mixed_transport_occupation_upper {dfix : ℕ} (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) :
    ∃ β C D : ℝ,0<β ∧ β<1/4 ∧ 0<C ∧ 0<D ∧ ∀ᶠ T : ℝ in atTop,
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
      ∀ i : Axis,i.val<dfix →
        let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
        let a := shiftedTransportDensity (cutoffLowDrift σ K) (shiftedCorrector (R:=R) κ P)
        ∀ m : ℝ≥0, 1≤m →
          shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R |
            (C*(m:ℝ)+1)*T*s^(1-β) <
              walkOccupation (fun x=>a (shiftedTranslate x (z.1.1,z.2))) (T.toNNReal*m) z.1.2} ≤
            ENNReal.ofReal (D*(m:ℝ)*(964224*(1+2*Real.sqrt (1+(m:ℝ)))+648+3)*(s^12)⁻¹) := by
  obtain ⟨β,B,hβ,hβ',hB,hdec⟩ := exists_mixed_defect_power_decay hd A
  obtain ⟨D,hD,hocc⟩ := exists_mixed_transport_summav hd A hA
  obtain ⟨C,hC,hmean⟩ := exists_dyadic_transport_moments hd
  refine ⟨β,C*(1+B),D,hβ,hβ',by positivity,hD,?_⟩
  filter_upwards [hdec,hocc,(tendsto_mixedCutoffIndex A).eventually hmean,eventually_gt_atTop (0:ℝ)] with T hδ hT hmean hT₀
  dsimp only at hT hmean ⊢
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
  have hs : 1≤s := dyadicDiffusivity_ge _ _ _
  have hs₀ : 0<s := by linarith
  have hpow : s*s^(-β)=s^(1-β) := by
    nth_rw 1 [←Real.rpow_one s]
    rw [←Real.rpow_add hs₀]
    congr 1
  have hS : 1≤s^(1-β) := Real.one_le_rpow hs (by linarith)
  have hsmall : s^(-β)≤s^(1-β) := (Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)).trans hS
  intro i hi
  let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
  let u := shiftedCorrector (R:=R) κ P
  let a := shiftedTransportDensity (cutoffLowDrift σ K) u
  let E := ∫ w,a w ∂shiftedEnvironmentLaw R dfix
  have hE : E≤C*(1+B)*s^(1-β) := by
    have hh := (hmean i hi).2.2.1
    change (∫ w,u w^2 ∂shiftedEnvironmentLaw R dfix)/(R:ℝ)^2+E≤_ at hh
    have hnon : 0≤(∫ w,u w^2 ∂shiftedEnvironmentLaw R dfix)/(R:ℝ)^2 := by
      exact div_nonneg (integral_nonneg fun _=>sq_nonneg _) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hδ hs₀.le
    have h1' : s*dyadicDefect (show 0<dfix by omega) zero_lt_one l≤B*s^(1-β) := by
      nlinarith only [h1,congrArg (fun q=>B*q) hpow]
    have h2 := mul_le_mul_of_nonneg_left (add_le_add hS h1') hC.le
    nlinarith only [hh,hnon,h2]
  intro m hm
  refine (measure_mono (t:={z | ((T.toNNReal*m:ℝ≥0):ℝ)*E+T*s^(-β)<
      walkOccupation (fun x=>a (shiftedTranslate x (z.1.1,z.2))) (T.toNNReal*m) z.1.2}) ?_).trans
      ((measure_shifted_occupation_upper_le_centered a E (T*s^(-β)) (T.toNNReal*m)).trans
        (hT i hi m hm β (by linarith)))
  intro z hz
  have he := mul_le_mul_of_nonneg_left hE (show 0≤T*(m:ℝ) by positivity)
  rw [NNReal.coe_mul,Real.coe_toNNReal T hT₀.le]
  exact (show T*(m:ℝ)*E+T*s^(-β)≤(C*(1+B)*(m:ℝ)+1)*T*s^(1-β) by
    nlinarith only [he,mul_le_mul_of_nonneg_left hsmall hT₀.le]).trans_lt hz

end OrientedLines
