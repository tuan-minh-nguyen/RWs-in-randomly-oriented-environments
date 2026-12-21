module
public import OrientedLines.Model.OccupationConditional
public import OrientedLines.Model.DyadicTransportRestriction

/-! # Occupation estimates for the corrector fields -/
@[expose] public section
open MeasureTheory Set Finset Filter
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

variable {dfix R : ℕ} [NeZero R]

/-- Quantitative form of the occupation decomposition with prescribed
moment bounds, to be applied to the fields of Propositions 5.2 and 5.3. -/
theorem measure_shifted_centered_occupation_of_bounds
    (f b : ShiftedEnvironment dfix R→ℝ) (V : Axis→ShiftedEnvironment dfix R→ℝ)
    (h : ∀ w,f w=b w+shiftedCurrentDivergence V w)
    (D : ℝ) (hD : (R:ℝ)≤D) (hb : Measurable b)
    (hb₂ : MemLp b 2 (shiftedEnvironmentLaw R dfix))
    (hV : ∀ j,Measurable (V j)) (hV₂ : ∀ j,MemLp (V j) 2 (shiftedEnvironmentLaw R dfix))
    {B J E : ℝ}
    (hB : (∫ w,((shiftedEnvironmentLaw R dfix)[b | finiteLineSigma dfix R D] w)^2
       ∂shiftedEnvironmentLaw R dfix)≤B)
    (hJ : (∫ w,∑ j : Axis,(V j w)^2 ∂shiftedEnvironmentLaw R dfix)≤J)
    (hE : lpNorm (b-(shiftedEnvironmentLaw R dfix)[b | finiteLineSigma dfix R D]) 1
      (shiftedEnvironmentLaw R dfix)≤E)
    (S : ℝ≥0) (hS : 0<S) {a : ℝ} (ha : 0<a) :
    shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤S,
      3*a < |walkOccupation (fun x=>f (shiftedTranslate x (q.1.1,q.2))-
        (∫ w,f w ∂shiftedEnvironmentLaw R dfix)) t q.1.2|} ≤
    ENNReal.ofReal (107136*(S:ℝ)*D^2*(1+Real.log (1+(S:ℝ)/D^2))*B/a^2+
      72*(S:ℝ)*J/a^2+(S:ℝ)*E/a) := by
  refine (measure_shifted_centered_occupation_conditional_le f b V h D hD hb hb₂ hV hV₂ S hS ha).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hL : 0≤Real.log (1+(S:ℝ)/D^2) := Real.log_nonneg (by linarith [show 0≤(S:ℝ)/D^2 by positivity])
  gcongr

omit [NeZero R] in
theorem exists_dyadic_energy_occupation (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers (dfix:=dfix)
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let U := dyadicBox l
      let hU := dyadicBox_pos l
      let ν := shiftedEnvironmentLaw R dfix
      ∀ (p q : Axis→ℝ),CorrectorDatum dfix s p q →
        let f := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumDensity hU (κ ω) (p,q))
        ∀ (D : ℝ),4*(2:ℝ)^l≤D → ∀ (S : ℝ≥0),0<S → ∀ a : ℝ,0<a →
        shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R | ∃ t≤S,
          3*a < |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))-
            (∫ w,f w ∂ν)) t z.1.2|} ≤
        ENNReal.ofReal (107136*(S:ℝ)*D^2*(1+Real.log (1+(S:ℝ)/D^2))*(C*s^6)/a^2+
          72*(S:ℝ)*(C*(2:ℝ)^(2*l)*s^10)/a^2+
          (S:ℝ)*(C*s^11*Real.sqrt ((2:ℝ)^l/D))/a) := by
  obtain ⟨C₀,hC₀,h₀⟩ := exists_stationary_dyadic_energy hd
  obtain ⟨C₁,hC₁,h₁⟩ := exists_stationary_dyadic_restriction hd
  let C := C₀+C₁
  refine ⟨C,by dsimp [C];positivity,?_⟩
  filter_upwards [h₀,h₁] with l h₀ h₁
  dsimp only at h₀ h₁ ⊢
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let m := dyadicMultipliers (dfix:=dfix) (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l
  let κ := multiplierPlaquette m
  let U := dyadicBox l
  let hU := dyadicBox_pos l
  let ν := shiftedEnvironmentLaw R dfix
  intro p q hp
  let f := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumDensity hU (κ ω) (p,q))
  let b := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumBulk hU (κ ω) (p,q))
  let V := fun j w=>shiftedEdgeField (R:=R) (fun ω=>U.localDatumCurrent hU (κ ω) (p,q)) w j
  have hb : Measurable b := measurable_shiftedVertexDensity _ (U.measurable_localDatumBulk hU (measurable_multiplierPlaquette m) (p,q)) (R:=R)
  have hV j : Measurable (V j) := measurable_shiftedEdgeField _ (U.measurable_localDatumCurrent hU (measurable_multiplierPlaquette m) (p,q)) j (R:=R)
  obtain ⟨hf,_,hb₂,hV₂,_,hJ,_⟩ := h₀ p q hp
  have hh (w : ShiftedEnvironment dfix R) : f w=b w+shiftedCurrentDivergence V w := hf w
  intro D hD S hS a ha
  have hD' : (R:ℝ)≤D := by dsimp [R];push_cast; linarith [show 0≤(2:ℝ)^l by positivity]
  obtain ⟨hE,hB⟩ := (h₁ D hD).2 p q hp
  have hC₀' : C₀≤C := by dsimp [C];linarith
  have hC₁' : C₁≤C := by dsimp [C];linarith
  have hsp : 0<s := dyadicDiffusivity_pos _ _ _
  have hJ' : (∫ w,∑ j : Axis,(V j w)^2 ∂ν)≤C*(2:ℝ)^(2*l)*s^10 := by
    refine hJ.trans ?_
    have he : (R:ℝ)^2=(2:ℝ)^(2*l) := by dsimp [R];push_cast;rw [Nat.mul_comm 2 l,pow_mul]
    rw [he]
    gcongr
  exact measure_shifted_centered_occupation_of_bounds f b V hh D hD' hb hb₂ hV hV₂
    (hB.trans (by gcongr)) hJ' (hE.trans (by gcongr)) S hS ha

omit [NeZero R] in
theorem exists_dyadic_defect_occupation (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers (dfix:=dfix)
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let U := dyadicBox l
      let hU := dyadicBox_pos l
      let ν := shiftedEnvironmentLaw R dfix
        let f := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
        ∀ (D : ℝ),4*(2:ℝ)^l≤D → ∀ (S : ℝ≥0),0<S → ∀ a : ℝ,0<a →
        shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R | ∃ t≤S,
          3*a < |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))-
            (∫ w,f w ∂ν)) t z.1.2|} ≤
        ENNReal.ofReal (107136*(S:ℝ)*D^2*(1+Real.log (1+(S:ℝ)/D^2))*(C*s^6)/a^2+
          72*(S:ℝ)*(C*(2:ℝ)^(2*l)*s^10)/a^2+
          (S:ℝ)*(C*s^11*Real.sqrt ((2:ℝ)^l/D))/a) := by
  obtain ⟨C₀,hC₀,h₀⟩ := exists_stationary_dyadic_defect hd
  obtain ⟨C₁,hC₁,h₁⟩ := exists_stationary_dyadic_restriction hd
  let C := C₀+C₁
  refine ⟨C,by dsimp [C];positivity,?_⟩
  filter_upwards [h₀,h₁] with l h₀ h₁
  dsimp only at h₀ h₁ ⊢
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let m := dyadicMultipliers (dfix:=dfix) (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l
  let κ := multiplierPlaquette m
  let U := dyadicBox l
  let hU := dyadicBox_pos l
  let ν := shiftedEnvironmentLaw R dfix
  let f := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
  let b := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectBulk hU (κ ω) (lineWeights dfix s 1))
  let V := fun j w=>shiftedEdgeField (R:=R) (fun ω=>U.localDefectCurrent hU (κ ω) (lineWeights dfix s 1)) w j
  have hb : Measurable b := measurable_shiftedVertexDensity _ (U.measurable_localDefectBulk hU (measurable_multiplierPlaquette m) (lineWeights dfix s 1)) (R:=R)
  have hV j : Measurable (V j) := measurable_shiftedEdgeField _ (U.measurable_localDefectCurrent hU (measurable_multiplierPlaquette m) (lineWeights dfix s 1)) j (R:=R)
  obtain ⟨hf,_,hb₂,hV₂,_,hJ,_⟩ := h₀
  have hh (w : ShiftedEnvironment dfix R) : f w=b w+shiftedCurrentDivergence V w := hf w
  intro D hD S hS a ha
  have hD' : (R:ℝ)≤D := by dsimp [R];push_cast; linarith [show 0≤(2:ℝ)^l by positivity]
  obtain ⟨hE,hB⟩ := (h₁ D hD).1
  have hC₀' : C₀≤C := by dsimp [C];linarith
  have hC₁' : C₁≤C := by dsimp [C];linarith
  have hsp : 0<s := dyadicDiffusivity_pos _ _ _
  have hJ' : (∫ w,∑ j : Axis,(V j w)^2 ∂ν)≤C*(2:ℝ)^(2*l)*s^10 := by
    refine hJ.trans ?_
    have he : (R:ℝ)^2=(2:ℝ)^(2*l) := by dsimp [R];push_cast;rw [Nat.mul_comm 2 l,pow_mul]
    rw [he]
    gcongr
  exact measure_shifted_centered_occupation_of_bounds f b V hh D hD' hb hb₂ hV hV₂
    (hB.trans (by gcongr)) hJ' (hE.trans (by gcongr)) S hS ha

omit [NeZero R] in
theorem exists_dyadic_transport_occupation (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let σ := lineStreamDiagonal dfix s 1
      let K := fun i : OrientedAxis dfix=>ballComplCutoff (T:=2*Real.pi)
        (lineStreamDiagonal_pos (dfix:=dfix) (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one i)
        (inv_pos.mpr (show 0<(2:ℝ)^l by positivity))
      let κ := multiplierPlaquette (dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let ν := shiftedEnvironmentLaw R dfix
      ∀ i : Axis,i.val<dfix →
        let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
        let f := shiftedTransportDensity (cutoffLowDrift σ K) (shiftedCorrector (R:=R) κ P)
        ∀ D : ℝ,4*(2:ℝ)^l≤D → ∀ (S : ℝ≥0),0<S → ∀ a : ℝ,0<a →
        shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R | ∃ t≤S,
          3*a < |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))-
            (∫ w,f w ∂ν)) t z.1.2|} ≤
        ENNReal.ofReal (107136*(S:ℝ)*D^2*(1+Real.log (1+(S:ℝ)/D^2))*(C*s^4)/a^2+
          (S:ℝ)*(C*s^16*Real.sqrt ((2:ℝ)^l/D))/a) := by
  obtain ⟨C₀,hC₀,h₀⟩ := exists_dyadic_transport_moments hd
  obtain ⟨C,hC,h₁⟩ := exists_dyadic_transport_restriction hd
  refine ⟨C,hC,?_⟩
  filter_upwards [h₀,h₁] with l h₀ h₁
  dsimp only at h₀ h₁ ⊢
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let σ := lineStreamDiagonal dfix s 1
  let K := fun i : OrientedAxis dfix=>ballComplCutoff (T:=2*Real.pi)
    (lineStreamDiagonal_pos (dfix:=dfix) (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one i)
    (inv_pos.mpr (show 0<(2:ℝ)^l by positivity))
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l
  let κ := multiplierPlaquette m
  let ν := shiftedEnvironmentLaw R dfix
  let U := dyadicBox l
  let hU := dyadicBox_pos l
  intro i hi
  let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
  let v := cutoffLowDrift σ K
  let u := fun ω=>(U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ ω) P : Site 3→ℝ)
  let f := shiftedTransportDensity v (shiftedCorrector (R:=R) κ P)
  have hf₂ : MemLp f 2 ν := (h₀ i hi).2.1
  have hvm (j : Axis) : Measurable fun ω=>v ω j := by
    by_cases hj : j.val<dfix
    · simp only [v,cutoffLowDrift,dif_pos hj]
      exact (Lp.stronglyMeasurable _).measurable
    · simp only [v,cutoffLowDrift,dif_neg hj]
      exact measurable_const
  have hum := U.measurable_minimisingPotential_apply hU (fun _ _=>zero_lt_one) (measurable_multiplierPlaquette m) P
  have hu (ω) : u ω∈U.zeroBoundary := (U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ ω) P).property
  have hf : Measurable f := by
    have hM : Measurable (shiftedVertexDensity (R:=R) (fun ω x j=>cellTransportCurrent v u ω x j^2)) :=
      measurable_shiftedVertexDensity _ (fun x j=>(((hvm j).comp (measurable_translate x)).neg.mul
        (Box.measurable_edgeAvg_family hum x j)).pow_const 2)
    have he : f=fun w=>2*shiftedVertexDensity (R:=R) (fun ω x j=>cellTransportCurrent v u ω x j^2) w := by
      funext w
      exact shiftedTransportDensity_eq v u hu w
    rw [he]
    exact hM.const_mul _
  let V : Axis→ShiftedEnvironment dfix R→ℝ := fun _ _=>0
  have hsplit (w : ShiftedEnvironment dfix R) : f w=f w+shiftedCurrentDivergence V w := by simp [V,shiftedCurrentDivergence]
  intro D hD S hS a ha
  have hD' : (R:ℝ)≤D := by dsimp [R];push_cast;linarith [show 0≤(2:ℝ)^l by positivity]
  obtain ⟨hE,hB⟩ := h₁ D hD i hi
  have hJ : (∫ w,∑ j : Axis,(V j w)^2 ∂ν)≤0 := by simp [V]
  have hh := measure_shifted_centered_occupation_of_bounds f f V hsplit D hD' hf hf₂
    (fun _=>measurable_const) (fun _=>memLp_const _) hB hJ hE S hS ha
  simpa only [mul_zero,zero_div,add_zero] using hh

end OrientedLines
