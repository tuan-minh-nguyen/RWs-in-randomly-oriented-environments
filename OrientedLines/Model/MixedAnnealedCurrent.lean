module
public import OrientedLines.Model.MixedCurrentOccupation
public import OrientedLines.Model.MixedDriftMoments

/-! # Annealed second moments of the potential and corrected drift current -/
@[expose] public section
open MeasureTheory Filter Finset
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem exists_mixed_annealed_current_moments {dfix : ℕ} (hd : dfix=2∨dfix=3) :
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
      let U := Box.originCube R
      let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
      let δ := dyadicDefect (show 0<dfix by omega) zero_lt_one l
      ∀ i : Axis,i.val<dfix →
        let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
        let r := shiftedEdgeField (R:=R) (fun ω=>U.correctorDifference hU (κ ω) P)
        let u := shiftedCorrector (R:=R) κ P
        let c := shiftedTransportCurrent (cutoffLowDrift σ K) u
        let V := fun j w=>-r w j/2+c w j
        let ν := shiftedEnvironmentLaw R dfix
        Measurable u ∧ MemLp u 2 ν ∧
        (∀ j,Measurable (V j) ∧ MemLp (V j) 2 ν) ∧
        (∫⁻ w,ENNReal.ofReal (u w^2) ∂ν)≤ENNReal.ofReal (C*(R:ℝ)^2*(1+s*δ)) ∧
        (∑ j : Axis,∫⁻ w,ENNReal.ofReal (V j w^2) ∂ν)≤ENNReal.ofReal (C*(1+s*δ)) := by
  obtain ⟨B,hB,htrans⟩ := exists_dyadic_transport_moments hd
  obtain ⟨_,_,hdef⟩ := exists_stationary_dyadic_defect hd
  obtain ⟨_,_,hfour⟩ := exists_mixed_dyadic_current_four hd
  refine ⟨2*(B+1),by positivity,?_⟩
  filter_upwards [htrans,hdef,hfour] with l htrans hdef hfour
  dsimp only at htrans hdef hfour ⊢
  let R := 2^l
  let : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let σ := lineStreamDiagonal dfix s 1
  let K := fun i : OrientedAxis dfix=>ballComplCutoff (T:=2*Real.pi)
    (lineStreamDiagonal_pos (dfix:=dfix) (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one i)
    (inv_pos.mpr (show 0<(2:ℝ)^l by positivity))
  let k := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l
  let κ := multiplierPlaquette k
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  let δ := dyadicDefect (show 0<dfix by omega) zero_lt_one l
  let ν := shiftedEnvironmentLaw R dfix
  let v := cutoffLowDrift σ K
  have hs : 0<s := dyadicDiffusivity_pos _ _ _
  have hR : 0<(R:ℝ) := by positivity
  have hδ : 0≤δ := dyadicDefect_nonneg _ _ _
  intro i hi
  let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
  let r := shiftedEdgeField (R:=R) (fun ω=>U.correctorDifference hU (κ ω) P)
  let u := shiftedCorrector (R:=R) κ P
  let c := shiftedTransportCurrent v u
  let V := fun j w=>-r w j/2+c w j
  let g := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
  let a := shiftedTransportDensity v u
  have hum : Measurable u := measurable_shiftedCorrector κ (measurable_multiplierPlaquette k) P
  have hu : MemLp u 2 ν := (htrans i hi).1
  have huI := (memLp_two_iff_integrable_sq hum.aestronglyMeasurable).1 hu
  have ha : MemLp a 2 ν := (htrans i hi).2.1
  have haI : Integrable a ν := ha.integrable (by norm_num)
  have hgI : Integrable g ν := hdef.2.1
  have hga : (∫ w,g w ∂ν)=δ := hdef.2.2.2.2.2.2
  have ha₀ (w : ShiftedEnvironment dfix R) : 0≤a w := Finset.sum_nonneg fun _ _=>add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hg₀ (w : ShiftedEnvironment dfix R) : 0≤g w := shiftedVertexDensity_nonneg _ (fun ω x j _=>U.localDefectDensity_nonneg hU (κ ω) _ x j) w
  have hmoment : (∫ w,u w^2 ∂ν)/(R:ℝ)^2+(∫ w,a w ∂ν)≤B*(1+s*δ) := (htrans i hi).2.2.1
  have haMean : (∫ w,a w ∂ν)≤B*(1+s*δ) := by
    have hu₀ : 0≤(∫ w,u w^2 ∂ν)/(R:ℝ)^2 := div_nonneg (integral_nonneg fun _=>sq_nonneg _) (by positivity)
    linarith only [hmoment,hu₀]
  have huMean : (∫ w,u w^2 ∂ν)≤2*(B+1)*(R:ℝ)^2*(1+s*δ) := by
    have ha' : 0≤(∫ w,a w ∂ν) := integral_nonneg (fun w=>ha₀ w)
    have hh := (div_le_iff₀ (sq_pos_of_pos hR)).1 (show (∫ w,u w^2 ∂ν)/(R:ℝ)^2≤B*(1+s*δ) by linarith only [hmoment,ha'])
    nlinarith only [hh,show 0≤(B+2)*(R:ℝ)^2*(1+s*δ) by positivity]
  refine ⟨hum,hu,(hfour i hi).1,?_,?_⟩
  · rw [←ofReal_integral_eq_lintegral_ofReal huI (Eventually.of_forall fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal huMean
  · have hVm (j : Axis) : Measurable (V j) := ((hfour i hi).1 j).1
    rw [←lintegral_finsetSum (μ:=ν) univ (f:=fun j w=>ENNReal.ofReal (V j w^2)) (fun j _=>ENNReal.measurable_ofReal.comp ((hVm j).pow_const 2))]
    have he (w : ShiftedEnvironment dfix R) : (∑ j : Axis,V j w^2)≤2*s*g w+2*a w := by
      refine le_trans ?_ (shifted_correctedDrift_currentDensity_le κ hs v i hi w)
      exact sum_le_sum fun _ _=>le_add_of_nonneg_right (sq_nonneg _)
    have hI : Integrable (fun w=>2*s*g w+2*a w) ν := (hgI.const_mul _).add (haI.const_mul _)
    calc
      _ ≤ ∫⁻ w,ENNReal.ofReal (2*s*g w+2*a w) ∂ν := by
        apply lintegral_mono
        intro w
        change (∑ j : Axis,ENNReal.ofReal (V j w^2))≤_
        rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg (V j w))]
        exact ENNReal.ofReal_le_ofReal (he w)
      _ = ENNReal.ofReal (2*s*δ+2*(∫ w,a w ∂ν)) := by
        rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun w=>by positivity [hg₀ w,ha₀ w]),
          integral_add (hgI.const_mul _) (haI.const_mul _),integral_const_mul,integral_const_mul,hga]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith only [haMean])
end OrientedLines
