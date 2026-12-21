module
public import OrientedLines.Model.MixedMartingalePaths
public import OrientedLines.Model.MixedMeanSquare

/-! # Uniform approximation of the dyadic walk by the compensated path -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Finset WithLp
open scoped ENNReal NNReal Topology OrientedLines
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

variable {dfix : ℕ}

noncomputable def dyadicMixedWalk (dfix n : ℕ) (z : WalkSpace) : SkorokhodSpace (EuclideanSpace ℝ Axis) :=
  scaledPath (spatialScale dfix (1/iterationPower dfix) ((2:ℝ)^n)) (((2:ℝ)^n).toNNReal) z

noncomputable def dyadicDriftEvent (hd : dfix=2∨dfix=3) (A n : ℕ) (ω : Environment dfix)
    (θ : DyadicShiftFamily) (i : Axis) (m : ℝ≥0) (ε : ℝ) : Set WalkSpace :=
  let T := (2:ℝ)^n
  let l := mixedCutoffIndex A T
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let κ := multiplierPlaquette (dyadicMultipliers dfix
    (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  let u := mixedCoordinatePotential (R:=R) κ s i
  {z | ∃ t≤T.toNNReal*m,ε*a< |walkOccupation (fun x=>(drift (shiftedTranslate x (ω,θ l)).1 0 i:ℝ)+
    shiftedGenerator u (shiftedTranslate x (ω,θ l))) t z|}

noncomputable def dyadicSpatialEvent (hd : dfix=2∨dfix=3) (A n : ℕ) (ω : Environment dfix)
    (θ : DyadicShiftFamily) (i : Axis) (L ε : ℝ) : Prop :=
  let T := (2:ℝ)^n
  let l := mixedCutoffIndex A T
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let κ := multiplierPlaquette (dyadicMultipliers dfix
    (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  let u := mixedCoordinatePotential (R:=R) κ s i
  ∃ x : Lattice,(∀ j : Axis, |(x j:ℝ)|≤L*a+1) ∧ ε*a< |u (shiftedTranslate x (ω,θ l))|

theorem ae_dyadicDriftEvent_zero (hd : dfix=2∨dfix=3) (A : ℕ) (hA : 107≤A)
    (i : Axis) (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,
      Tendsto (fun n=>(quenchedLaw ω 0) (dyadicDriftEvent hd A n ω θ i m ε)) atTop (𝓝 0) := by
  by_cases hi : i.val<dfix
  · simpa [dyadicDriftEvent,mixedCoordinatePotential,hi] using
      ae_shiftFamily_mixed_corrected_drift_tail_zero hd A hA m hm he i hi
  · filter_upwards with ω
    filter_upwards with θ
    refine tendsto_const_nhds.congr fun n=>?_
    have h : dyadicDriftEvent hd A n ω θ i m ε=∅ := by
      unfold dyadicDriftEvent
      simp only [mixedCoordinatePotential,if_neg hi]
      have hzero (w : ShiftedEnvironment dfix (2^mixedCutoffIndex A ((2:ℝ)^n))) :
          (drift w.1 0 i:ℝ)+shiftedGenerator (fun _=>0) w=0 := by simp [drift,hi,shiftedGenerator]
      simp_rw [hzero]
      ext z
      simp [walkOccupation]
      intro t ht
      positivity
    rw [h,measure_empty]

theorem ae_dyadicSpatialEvent_eventually_not (hd : dfix=2∨dfix=3) (A : ℕ) (hA : 107≤A)
    (i : Axis) {L ε : ℝ} (hL : 0<L) (he : 0<ε) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,
      ∀ᶠ n in atTop,¬dyadicSpatialEvent hd A n ω θ i L ε := by
  by_cases hi : i.val<dfix
  · have hp : (∑ j,(Pi.single i 1 : Axis→ℝ) j^2)≤4 := by rw [sum_single_axis_sq];norm_num
    have hp₀ : ∀ j : Axis,dfix ≤ j.val→(Pi.single i 1 : Axis→ℝ) j=0 :=
      fun j hj=>Pi.single_eq_of_ne (by intro h;subst j;omega) 1
    simpa [dyadicSpatialEvent,mixedCoordinatePotential,hi] using
      ae_shiftFamily_mixed_spatial_eventually hd A hA hL he (Pi.single i 1) hp hp₀
  · filter_upwards with ω
    filter_upwards with θ
    filter_upwards with n
    simp [dyadicSpatialEvent,mixedCoordinatePotential,hi]
    intro x hx
    positivity

/-- The first-exit argument on the physical time interval, in the
normalization used by Theorem 1.1. -/
theorem dyadicMixedWalk_error_le (hd : dfix=2∨dfix=3) (A n : ℕ)
    (ω : Environment dfix) (θ : DyadicShiftFamily) (z : WalkSpace)
    (m : ℝ≥0) (L ε : ℝ) (hL : 0≤L) (he : 0≤ε)
    (ha : 0<Real.sqrt ((2:ℝ)^n*(Real.log ((2:ℝ)^n))^(1/iterationPower dfix)))
    (has : Real.sqrt ((2:ℝ)^n)≤Real.sqrt ((2:ℝ)^n*(Real.log ((2:ℝ)^n))^(1/iterationPower dfix)))
    (hsp : ∀ i,¬dyadicSpatialEvent hd A n ω θ i L ε)
    (hdr : ∀ i,z∉dyadicDriftEvent hd A n ω θ i m ε)
    (hm : ∀ i t,t≤m→ |dyadicMixedMartingale hd A n ω θ i (((2:ℝ)^n).toNNReal*t) z|≤L-3*ε)
    (hLe : 0≤L-3*ε) :
    ∀ i t,t≤m→ |dyadicMixedWalk dfix n z t i-dyadicMixedMartingale hd A n ω θ i (((2:ℝ)^n).toNNReal*t) z|≤3*ε := by
  let T := (2:ℝ)^n
  let l := mixedCutoffIndex A T
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let κ := multiplierPlaquette (dyadicMultipliers dfix
    (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  let b := fun i : Axis=>if i.val<dfix then a else Real.sqrt T
  have hb (i : Axis) : 0<b i := by unfold b; split_ifs; exact ha; positivity
  have hba (i : Axis) : b i≤a := by unfold b; split_ifs; exact le_rfl; exact has
  let u := fun i x=>mixedCoordinatePotential (R:=R) κ s i (shiftedTranslate x (ω,θ l))
  let D := fun i t=>walkOccupation (fun x=> (drift (shiftedTranslate x (ω,θ l)).1 0 i:ℝ)+
    shiftedGenerator (mixedCoordinatePotential (R:=R) κ s i) (shiftedTranslate x (ω,θ l))) t z
  let M := fun i t=>b i*dyadicMixedMartingale hd A n ω θ i t z
  have hM (i : Axis) (t : ℝ≥0) : M i t=(continuousPath 0 z t i:ℝ)+u i (continuousPath 0 z t)-u i 0-D i t := by
    dsimp only [M,dyadicMixedMartingale]
    rw [mixedMartingale_eq]
    simp only [u,D,shiftedTranslate_zero]
    change b i*(_/b i)=_
    field_simp [(hb i).ne']
    rfl
  have hu (i : Axis) (x : Lattice) (hx : ∀ j : Axis, |(x j:ℝ)|≤L*a+1) : |u i x|≤ε*a :=
    le_of_not_gt fun h=>hsp i ⟨x,hx,h⟩
  have hD (i : Axis) (t : ℝ≥0) (ht : t≤T.toNNReal*m) : |D i t|≤ε*a :=
    le_of_not_gt fun h=>hdr i ⟨t,ht,h⟩
  have hsmall (i : Axis) (t : ℝ≥0) (ht : t≤T.toNNReal*m) : |M i t|≤(L-3*ε)*a := by
    have hT : 0<T.toNNReal := Real.toNNReal_pos.2 (by positivity)
    have ht' : t/T.toNNReal≤m := (div_le_iff₀ hT).2 (by simpa [mul_comm] using ht)
    have h := hm i (t/T.toNNReal) ht'
    have heq : T.toNNReal*(t/T.toNNReal)=t := by field_simp
    change |dyadicMixedMartingale hd A n ω θ i (T.toNNReal*(t/T.toNNReal)) z|≤_ at h
    rw [heq] at h
    dsimp only [M]
    rw [abs_mul,abs_of_pos (hb i)]
    exact (mul_le_mul_of_nonneg_left h (hb i).le).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hba i) hLe)
  have hstop := correctedPath_uniform_error_of_cube z _ a ha L ε hL he M u D hM hu hD hsmall
  intro i t ht
  let v := T.toNNReal*t
  have hwalk : dyadicMixedWalk dfix n z t i=(continuousPath 0 z v i:ℝ)/b i := by
    rw [dyadicMixedWalk,scaledPath_apply]
    change (b i)⁻¹*(continuousPath 0 z ((T.toNNReal:ℝ)*(t:ℝ)) i:ℝ)=_
    rw [show ((v:ℝ))=(T.toNNReal:ℝ)*(t:ℝ) by rfl]
    ring
  rw [hwalk]
  by_cases hi : i.val<dfix
  · have hh := hstop i v (mul_le_mul_of_nonneg_left ht (by positivity))
    have hb' : b i=a := if_pos hi
    change |(continuousPath 0 z v i:ℝ)/b i-dyadicMixedMartingale hd A n ω θ i v z|≤_
    have heq : (continuousPath 0 z v i:ℝ)/b i-dyadicMixedMartingale hd A n ω θ i v z =
        ((continuousPath 0 z v i:ℝ)-M i v)/b i := by
      dsimp only [M];field_simp [(hb i).ne']
    rw [heq,abs_div,abs_of_pos (hb i),div_le_iff₀ (hb i),hb']
    exact hh
  · have hz : (continuousPath 0 z v i:ℝ)=M i v := by
      rw [hM]
      have hu0 (x : Lattice) : u i x=0 := by simp [u,mixedCoordinatePotential,hi]
      have hD0 : D i v=0 := by simp [D,mixedCoordinatePotential,hi,drift,shiftedGenerator,walkOccupation]
      rw [hu0,hu0,hD0]
      ring
    change |(continuousPath 0 z v i:ℝ)/b i-dyadicMixedMartingale hd A n ω θ i v z|≤_
    rw [hz]
    dsimp only [M]
    rw [mul_div_cancel_left₀ _ (hb i).ne',sub_self,abs_zero]
    positivity

end OrientedLines
