module
public import OrientedLines.Model.QuenchedJumps
public import OrientedLines.Model.QuenchedBracket
public import OrientedLines.Model.QuenchedSpatial
public import OrientedLines.Model.FreeCovariation
public import OrientedLines.Model.MixedAnnealedCurrent

/-! # The joint normalized martingale and its predictable covariations -/
@[expose] public section
open MeasureTheory Filter Set Finset ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

variable {dfix R : ℕ} [NeZero R]

theorem walkOccupation_rewardRate_polarization (ω : Environment dfix)
    (r s : Lattice→Choice→ℝ) (t : ℝ≥0) (z : WalkSpace) :
    walkOccupation (rewardRate ω (fun x c=>(r x c-s x c)^2)) t z =
      walkOccupation (rewardRate ω (fun x c=>(r x c)^2)) t z+
      walkOccupation (rewardRate ω (fun x c=>(s x c)^2)) t z-
      2*walkOccupation (rewardRate ω (fun x c=>r x c*s x c)) t z := by
  have he : rewardRate ω (fun x c=>(r x c-s x c)^2)=
      fun x=>rewardRate ω (fun x c=>(r x c)^2) x+
        rewardRate ω (fun x c=>(s x c)^2) x+(-2)*rewardRate ω (fun x c=>r x c*s x c) x := by
    funext x
    simp only [rewardRate,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [he,walkOccupation_add_fun,walkOccupation_add_fun,walkOccupation_const_mul_fun]
  ring

/-- Compensated products of two square-integrable rewards, by polarization. -/
theorem ae_shiftedReward_cross_martingale (r s : ShiftedEnvironment dfix R→Choice→ℝ)
    (hr : ∀ c,Measurable (fun w=>r w c)) (hs : ∀ c,Measurable (fun w=>s w c))
    (hrI : ∀ c,MemLp (fun w=>r w c) 2 (shiftedEnvironmentLaw R dfix))
    (hsI : ∀ c,MemLp (fun w=>s w c) 2 (shiftedEnvironmentLaw R dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ θ : CellShift R,
      let p := fun x c=>r (shiftedTranslate x (ω,θ)) c
      let q := fun x c=>s (shiftedTranslate x (ω,θ)) c
      Martingale (fun t z=>compensatedReward ω p t z*compensatedReward ω q t z-
        walkOccupation (rewardRate ω (fun x c=>p x c*q x c)) t z)
        walkHistoryFiltration (quenchedLaw ω 0) := by
  filter_upwards [ae_shiftedReward_martingales r hr hrI,ae_shiftedReward_martingales s hs hsI,
    ae_shiftedReward_martingales (fun w c=>r w c-s w c)
      (fun c=>(hr c).sub (hs c)) (fun c=>(hrI c).sub (hsI c))] with ω hωr hωs hωd
  intro θ
  let p := fun x c=>r (shiftedTranslate x (ω,θ)) c
  let q := fun x c=>s (shiftedTranslate x (ω,θ)) c
  have h := ((((hωr θ).2.2.2).add ((hωs θ).2.2.2)).sub ((hωd θ).2.2.2)).smul (1/2:ℝ)
  convert h using 1
  funext t z
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  rw [compensatedReward_sub,Pi.sub_apply,Pi.sub_apply,
    walkOccupation_rewardRate_polarization]
  ring

theorem stronglyPredictable_rewardCross (ω : Environment dfix) (r s : Lattice→Choice→ℝ) :
    IsStronglyPredictable walkHistoryFiltration
      (walkOccupation (rewardRate ω (fun x c=>r x c*s x c))) := by
  have h := (show StronglyMeasurable[walkHistoryFiltration.predictable] (fun _ : ℝ≥0×WalkSpace => (1/2:ℝ)) from stronglyMeasurable_const).smul
    (((stronglyPredictable_rewardBracket ω r).add
    (stronglyPredictable_rewardBracket ω s)).sub
    (stronglyPredictable_rewardBracket ω (fun x c=>r x c-s x c)))
  unfold IsStronglyPredictable
  convert h using 1
  funext p
  rcases p with ⟨t,z⟩
  simp only [Function.uncurry_apply_pair,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,Pi.mul_apply]
  change _ = (1/2:ℝ)*(walkOccupation _ t z+walkOccupation _ t z-walkOccupation _ t z)
  rw [walkOccupation_rewardRate_polarization]
  ring

noncomputable def mixedMartingale (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (s a T : ℝ) (w : ShiftedEnvironment dfix R) (i : Axis) (t : ℝ≥0) (z : WalkSpace) : ℝ :=
  compensatedReward w.1 (fun x c=>mixedNormalizedReward κ s a T (shiftedTranslate x w) c i) t z

noncomputable def mixedCovariation (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (s a T : ℝ) (w : ShiftedEnvironment dfix R) (i j : Axis) (t : ℝ≥0) (z : WalkSpace) : ℝ :=
  walkOccupation (rewardRate w.1 (fun x c=>mixedNormalizedReward κ s a T (shiftedTranslate x w) c i*
    mixedNormalizedReward κ s a T (shiftedTranslate x w) c j)) t z

theorem memLp_mixedNormalizedReward (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (s a T : ℝ) (h : ∀ i,MemLp (mixedCoordinatePotential (R:=R) κ s i) 2 (shiftedEnvironmentLaw R dfix))
    (i : Axis) (c : Choice) :
    MemLp (fun w : ShiftedEnvironment dfix R=>mixedNormalizedReward κ s a T w c i) 2 (shiftedEnvironmentLaw R dfix) :=
  by
    unfold mixedNormalizedReward
    simp_rw [div_eq_mul_inv]
    exact (memLp_shiftedProjectedCorrectedReward _ _ (h i) c).const_mul _ |> fun hp=> by
      simpa only [mul_comm] using hp

theorem ae_mixedMartingale_covariations (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (hκ : ∀ x i j,Measurable (fun ω=>κ ω x i j)) (s a T : ℝ)
    (h : ∀ i,MemLp (mixedCoordinatePotential (R:=R) κ s i) 2 (shiftedEnvironmentLaw R dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ θ : CellShift R,
      (∀ i,Martingale (mixedMartingale κ s a T (ω,θ) i) walkHistoryFiltration (quenchedLaw ω 0) ∧
        (∀ t,MemLp (mixedMartingale κ s a T (ω,θ) i t) 2 (quenchedLaw ω 0)) ∧
        (∀ z,mixedMartingale κ s a T (ω,θ) i 0 z=0)) ∧
      (∀ i j,IsStronglyPredictable walkHistoryFiltration (mixedCovariation κ s a T (ω,θ) i j) ∧
        (∀ z,Continuous (fun t=>mixedCovariation κ s a T (ω,θ) i j t z)) ∧
        Martingale (fun t z=>mixedMartingale κ s a T (ω,θ) i t z*mixedMartingale κ s a T (ω,θ) j t z-
          mixedCovariation κ s a T (ω,θ) i j t z) walkHistoryFiltration (quenchedLaw ω 0)) := by
  let r (i : Axis) := fun (w : ShiftedEnvironment dfix R) c=>mixedNormalizedReward κ s a T w c i
  have hr (i : Axis) := fun c=>measurable_mixedNormalizedReward (R:=R) κ hκ s a T c i
  have hI (i : Axis) := fun c=>memLp_mixedNormalizedReward κ s a T h i c
  have hM := ae_all_iff.2 (fun i=>ae_shiftedReward_martingales (r i) (hr i) (hI i))
  have hC := ae_all_iff.2 (fun i=>ae_all_iff.2 (fun j=>ae_shiftedReward_cross_martingale (r i) (r j) (hr i) (hr j) (hI i) (hI j)))
  filter_upwards [hM,hC] with ω hωM hωC
  intro θ
  constructor
  · intro i
    refine ⟨(hωM i θ).1,(hωM i θ).2.1,?_⟩
    intro z
    simp [mixedMartingale,compensatedReward,walkRewardSum_zero,walkOccupation_zero]
  · intro i j
    exact ⟨stronglyPredictable_rewardCross _ _ _,fun z=>continuous_walkOccupation _ z,hωC i j θ⟩

omit [NeZero R] in
theorem eventually_mixedCoordinatePotential_memLp (hd : dfix=2∨dfix=3) :
    ∀ᶠ l : ℕ in atTop,
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      ∀ i,MemLp (mixedCoordinatePotential (R:=R) κ s i) 2 (shiftedEnvironmentLaw R dfix) := by
  obtain ⟨_,_,h⟩ := exists_mixed_annealed_current_moments hd
  filter_upwards [h] with l hl
  dsimp only at hl ⊢
  intro i
  unfold mixedCoordinatePotential
  split_ifs with hi
  · exact (hl i hi).2.1
  · exact memLp_const _


theorem compensatedReward_const_mul (ω : Environment dfix) (r : Lattice→Choice→ℝ)
    (a : ℝ) (t : ℝ≥0) (z : WalkSpace) :
    compensatedReward ω (fun x c=>a*r x c) t z=a*compensatedReward ω r t z := by
  have hr : rewardRate ω (fun x c=>a*r x c)=fun x=>a*rewardRate ω r x := by
    funext x
    simp only [rewardRate,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  unfold compensatedReward
  rw [hr,walkOccupation_const_mul_fun]
  unfold walkRewardSum
  change (∑ n ∈ Finset.range ((realizedJumpClock z.1).count t), a*r (walkState 0 z.2 n) (z.2 n))-a*walkOccupation (rewardRate ω r) t z = _
  rw [←Finset.mul_sum]
  ring

theorem mixedMartingale_eq (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (s a T : ℝ) (w : ShiftedEnvironment dfix R) (i : Axis) (t : ℝ≥0) (z : WalkSpace) :
    let u := mixedCoordinatePotential κ s i
    mixedMartingale κ s a T w i t z=
      ((continuousPath 0 z t i:ℝ)+u (shiftedTranslate (continuousPath 0 z t) w)-u w-
        walkOccupation (fun x=>(drift (shiftedTranslate x w).1 0 i:ℝ)+shiftedGenerator u (shiftedTranslate x w)) t z)/
        (if i.val<dfix then a else Real.sqrt T) := by
  let u := mixedCoordinatePotential κ s i (R:=R)
  unfold mixedMartingale
  simp_rw [mixedNormalizedReward,div_eq_inv_mul,compensatedReward_const_mul,
    compensatedReward_shiftedProjectedCorrected]
  have hsum (f : Axis→ℝ) : (∑ j, (Pi.single i 1 : Axis→ℝ) j*f j)=f i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  simp only [projectedDisplacement,hsum]

theorem mixedCovariation_eq (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (s a T : ℝ) (w : ShiftedEnvironment dfix R) (i j : Axis) (t : ℝ≥0) (z : WalkSpace) :
    let u := mixedCoordinatePotential κ s i
    let v := mixedCoordinatePotential κ s j
    let f := shiftedRewardRate (fun η c=>shiftedProjectedCorrectedReward (Pi.single i 1) u η c*
      shiftedProjectedCorrectedReward (Pi.single j 1) v η c)
    mixedCovariation κ s a T w i j t z=walkOccupation (fun x=>f (shiftedTranslate x w)) t z /
      ((if i.val<dfix then a else Real.sqrt T)*(if j.val<dfix then a else Real.sqrt T)) := by
  dsimp only
  let d := (if i.val<dfix then a else Real.sqrt T)*(if j.val<dfix then a else Real.sqrt T)
  let f := shiftedRewardRate (R:=R) (fun η c=>shiftedProjectedCorrectedReward (Pi.single i 1)
    (mixedCoordinatePotential κ s i) η c*shiftedProjectedCorrectedReward (Pi.single j 1) (mixedCoordinatePotential κ s j) η c)
  have hR : rewardRate w.1 (fun x c=>mixedNormalizedReward κ s a T (shiftedTranslate x w) c i*
      mixedNormalizedReward κ s a T (shiftedTranslate x w) c j)=
      fun x=>d⁻¹*f (shiftedTranslate x w) := by
    funext x
    dsimp only [f]
    rw [←shiftedRewardRate_translate]
    simp only [rewardRate,Finset.mul_sum,mixedNormalizedReward,div_eq_mul_inv,d,mul_inv_rev]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [mixedCovariation,hR,walkOccupation_const_mul_fun]
  ring

theorem mixedCovariation_comm (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (s a T : ℝ) (w : ShiftedEnvironment dfix R) (i j : Axis) (t : ℝ≥0) (z : WalkSpace) :
    mixedCovariation κ s a T w i j t z=mixedCovariation κ s a T w j i t z := by
  simp only [mixedCovariation,mul_comm (mixedNormalizedReward κ s a T _ _ i)]

theorem mixedCovariation_free (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (s a T : ℝ) (w : ShiftedEnvironment dfix R) (i j : Axis) (hi : dfix ≤ i.val)
    (hj : dfix ≤ j.val) (hT : 0<T) (t : ℝ≥0) (z : WalkSpace) :
    mixedCovariation κ s a T w i j t z=if i=j then (t:ℝ)/T else 0 := by
  rw [mixedCovariation_eq]
  simp only [mixedCoordinatePotential,if_neg (not_lt.mpr hi),if_neg (not_lt.mpr hj),
    shiftedRewardRate_free_eq i j hi,Real.mul_self_sqrt hT.le]
  by_cases hij : i=j <;> simp [hij,walkOccupation,intervalIntegral.integral_const]

end OrientedLines
