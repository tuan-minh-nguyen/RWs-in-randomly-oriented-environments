module
public import OrientedLines.Model.MixedDriftCurrent
public import OrientedLines.Model.ShiftedRewardCompensation
public import OrientedLines.Model.DyadicTransportMoments

/-! # Fourth moments of the current in the corrected-walk drift -/
@[expose] public section
open MeasureTheory Filter Finset
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

private theorem current_four_le (r c : ℝ) : (-r/2+c)^4≤8*(r^4+c^4) := by
  have h₁ : (-r/2+c)^2≤2*(r^2+c^2) := by
    nlinarith only [sq_nonneg (r/2+c),sq_nonneg r]
  have h₂ := pow_le_pow_left₀ (sq_nonneg (-r/2+c)) h₁ 2
  nlinarith only [h₂,sq_nonneg (r^2-c^2)]

theorem exists_mixed_dyadic_current_four {dfix : ℕ} (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let σ := lineStreamDiagonal dfix s 1
      let K := fun i : OrientedAxis dfix=>ballComplCutoff (T:=2*Real.pi)
        (lineStreamDiagonal_pos (dfix:=dfix) (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one i)
        (inv_pos.mpr (show 0<(2:ℝ)^l by positivity))
      let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l
      let κ := multiplierPlaquette m
      let U := Box.originCube R
      let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
      ∀ i : Axis,i.val<dfix →
        let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
        let r := shiftedEdgeField (R:=R) (fun ω=>U.correctorDifference hU (κ ω) P)
        let u := shiftedCorrector (R:=R) κ P
        let c := shiftedTransportCurrent (cutoffLowDrift σ K) u
        let V := fun j w=>-r w j/2+c w j
        let ν := shiftedEnvironmentLaw R dfix
        (∀ j,Measurable (V j) ∧ MemLp (V j) 2 ν) ∧
        Integrable (fun w=>∑ j : Axis,V j w^4) ν ∧
        (∫ w,∑ j : Axis,V j w^4 ∂ν)≤C*(R:ℝ)^2*s^6 := by
  obtain ⟨C,hC,h⟩ := exists_shifted_corrected_gradient_and_residual_four hd
  obtain ⟨D,hD,h'⟩ := exists_dyadic_transport_moments hd
  refine ⟨8*(C+D),by positivity,?_⟩
  filter_upwards [h,h'] with l hl ht
  dsimp only at hl ht ⊢
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let σ := lineStreamDiagonal dfix s 1
  let K := fun i : OrientedAxis dfix=>ballComplCutoff (T:=2*Real.pi)
        (lineStreamDiagonal_pos (dfix:=dfix) (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one i)
        (inv_pos.mpr (show 0<(2:ℝ)^l by positivity))
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l
  let κ := multiplierPlaquette m
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  intro i hi
  let p : Axis→ℝ := Pi.single i 1
  let P : Datum 3 := (p,s • p)
  let r := shiftedEdgeField (R:=R) (fun ω=>U.correctorDifference hU (κ ω) P)
  let u := shiftedCorrector (R:=R) κ P
  let v := cutoffLowDrift σ K
  let c := shiftedTransportCurrent v u
  let V := fun j w=>-r w j/2+c w j
  let a := shiftedTransportDensity v u
  let ν := shiftedEnvironmentLaw R dfix
  have hp (j : Axis) (hj : dfix ≤ j.val) : p j=0 := by
    apply Pi.single_eq_of_ne
    intro he
    subst j
    omega
  have hp₂ : (∑ j,p j^2)=1 := by
    classical
    rw [Finset.sum_eq_single i]
    · simp [p]
    · intro j _ hj
      simp [p,Pi.single_eq_of_ne hj]
    · simp
  have hr := (hl p (by rw [hp₂];norm_num) hp).2
  have hrI : Integrable (fun w=>∑ j : Axis,r w j^4) ν := hr.1
  have haI : Integrable (fun w=>a w^2) ν := (ht i hi).2.1.integrable_sq
  have hbm (x : Site 3) (j : Axis) : Measurable fun ω=>U.correctorDifference hU (κ ω) P x j := by
    change Measurable ((fun ω=>(U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) P).1 x j) -
      (fun ω=>U.residualHom (κ ω) (U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) P) x j))
    simpa only [Box.residualHom_apply,Box.residual,Box.mulHom_apply,inv_one,one_mul] using
      (U.measurable_minimiser_fst_apply hU (measurable_multiplierPlaquette m) P x j).sub
        (U.measurable_minimiser_residual_apply hU zero_lt_one (measurable_multiplierPlaquette m) P x j)
  have hrm j : Measurable (fun w=>r w j) := measurable_shiftedEdgeField _ hbm j
  have hum : Measurable u := measurable_shiftedCorrector κ (measurable_multiplierPlaquette m) P
  have hvm (j : Axis) : Measurable (fun ω=>v ω j) := by
    by_cases hj : j.val<dfix
    · simp only [v,cutoffLowDrift,dif_pos hj]
      exact (Lp.stronglyMeasurable _).measurable
    · simp [v,cutoffLowDrift,hj]
  have hcm j : Measurable (fun w=>c w j) :=
    (((hvm j).comp measurable_fst).neg.mul (hum.add (hum.comp (measurePreserving_shiftedTranslate _).measurable))).div_const _
  have hVm j : Measurable (V j) := ((hrm j).neg.div_const _).add (hcm j)
  have hle w : (∑ j : Axis,V j w^4)≤8*((∑ j : Axis,r w j^4)+a w^2) := by
    have hca : (∑ j : Axis,c w j^2)≤a w := by
      unfold a shiftedTransportDensity
      exact Finset.sum_le_sum fun j _=>le_add_of_nonneg_right (sq_nonneg _)
    have ha₀ : 0≤(∑ j : Axis,c w j^2) := Finset.sum_nonneg fun j _=>sq_nonneg _
    have hh : (∑ j : Axis,c w j^4)≤a w^2 := by
      have he := Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (f:=fun j : Axis=>c w j^2) (fun _ _=>sq_nonneg _)
      exact (by simpa only [←pow_mul,show (2:ℕ)*2=4 by decide] using he : (∑ j : Axis,c w j^4)≤(∑ j : Axis,c w j^2)^2).trans
        (pow_le_pow_left₀ ha₀ hca 2)
    calc
      _ ≤ ∑ j : Axis,8*(r w j^4+c w j^4) := Finset.sum_le_sum fun j _=>current_four_le _ _
      _ = 8*(∑ j : Axis,r w j^4) + 8*(∑ j : Axis,c w j^4) := by rw [←Finset.mul_sum,Finset.sum_add_distrib];ring
      _ ≤ _ := by linarith only [hh]
  have hU' : Integrable (fun w=>8*((∑ j : Axis,r w j^4)+a w^2)) ν := (hrI.add haI).const_mul _
  have hVI : Integrable (fun w=>∑ j : Axis,V j w^4) ν := hU'.mono'
    (Finset.measurable_sum _ (fun j _=>(hVm j).pow_const 4)).aestronglyMeasurable
    (Eventually.of_forall fun w=>by rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _=>by positivity)];exact hle w)
  refine ⟨fun j=>⟨hVm j,?_⟩,hVI,?_⟩
  · apply (memLp_two_iff_integrable_sq (hVm j).aestronglyMeasurable).2
    have hH : Integrable (fun w=>1+∑ j : Axis,V j w^4) ν := (integrable_const _).add hVI
    apply hH.mono' ((hVm j).pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun w=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hJ := Finset.single_le_sum (f:=fun j=>V j w^4) (fun _ _=>by positivity) (Finset.mem_univ j)
      nlinarith only [hJ,sq_nonneg (V j w^2-1)]
  · have h := integral_mono hVI hU' hle
    rw [integral_const_mul,integral_add hrI haI] at h
    have hR : 1≤(R:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (show 0<R by dsimp [R];positivity))
    have hs : 1≤s := dyadicDiffusivity_ge _ _ _
    have hS : s^4≤(R:ℝ)^2*s^6 := by
      calc
        _ ≤ s^6 := pow_le_pow_right₀ hs (by decide)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hR)
    have hA := (ht i hi).2.2.2
    change (∫ w,a w^2 ∂ν)≤D*s^4 at hA
    have hB := hr.2
    change (∫ w,∑ j : Axis,r w j^4 ∂ν)≤C*(R:ℝ)^2*s^6 at hB
    nlinarith only [h,hA,hB,mul_le_mul_of_nonneg_left hS hD.le]

end OrientedLines
