module
public import OrientedLines.Model.ShiftedMartingaleIsometry
public import OrientedLines.Model.MixedAnnealedApproximation
public import OrientedLines.Model.MeanSquareDisplacement

/-! # Transfer of the mixed-direction martingale second moments to the walk -/
@[expose] public section
open MeasureTheory Filter Finset Asymptotics
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem norm_toLp_two_eq_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω→ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖=Real.sqrt (∫ w,f w^2 ∂μ) := by
  rw [Lp.norm_toLp,eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by finiteness),
    ←ENNReal.toReal_rpow,Real.sqrt_eq_rpow]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _=>sq_nonneg _) hf.integrable_sq.aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro w
  rw [show (2:ℝ)=(2:ℕ) by norm_num,ENNReal.rpow_natCast,Real.enorm_eq_ofReal_abs,
    ←ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

theorem abs_sqrt_integral_sq_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω→ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |Real.sqrt (∫ w,f w^2 ∂μ)-Real.sqrt (∫ w,g w^2 ∂μ)|≤
      Real.sqrt (∫ w,(f w-g w)^2 ∂μ) := by
  have hh := abs_norm_sub_norm_le (hf.toLp f) (hg.toLp g)
  rw [←MemLp.toLp_sub hf hg,norm_toLp_two_eq_sqrt_integral hf,norm_toLp_two_eq_sqrt_integral hg,
    norm_toLp_two_eq_sqrt_integral] at hh
  exact hh

theorem tendsto_mixed_normalized_walk_coordinate_sq {dfix : ℕ} (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (i : Axis) (hi : i.val<dfix) :
    Tendsto (fun T : ℝ=>(∫ z : Environment dfix×WalkSpace,(continuousPath 0 z.2 T i:ℝ)^2 ∂annealedLaw dfix 0)/
      (T*(Real.log T)^(1/iterationPower dfix))) atTop
      (𝓝 (if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi))) := by
  let b := if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)
  have hb : 0<b := by dsimp [b];split <;> positivity
  let p : Axis→ℝ := Pi.single i 1
  have hp : (∑ j,p j^2)=1 := by
    rw [sum_eq_single i]
    · simp [p]
    · intro j _ hj; simp [p,Pi.single_eq_of_ne hj]
    · simp
  have hp₀ (j : Axis) (hj : dfix ≤ j.val) : p j=0 := by
    have hji : j≠i := by intro he;subst j;omega
    simp [p,Pi.single_eq_of_ne hji]
  let Q (T : ℝ) : ℝ :=
    let l := mixedCutoffIndex A T
    let R := 2^l
    letI : NeZero R := ⟨by dsimp [R];positivity⟩
    let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
    let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
    let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
    (∫ w,shiftedBracketDensity (R:=R) κ (p,s • p) w ∂shiftedEnvironmentLaw R dfix)*T/a^2
  let X (T : ℝ) : ℝ := (∫ z : Environment dfix×WalkSpace,(continuousPath 0 z.2 T i:ℝ)^2 ∂annealedLaw dfix 0)/
      (T*(Real.log T)^(1/iterationPower dfix))
  let E (T : ℝ) : ℝ≥0∞ :=
    let l := mixedCutoffIndex A T
    let R := 2^l
    letI : NeZero R := ⟨by dsimp [R];positivity⟩
    let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
    let κ := multiplierPlaquette (dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
    let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
    let u := shiftedCorrector (R:=R) κ (p,s • p)
    ∫⁻ q : ShiftedWalkSpace dfix R,ENNReal.ofReal ((((continuousPath 0 q.1.2 T i:ℝ)-
      compensatedReward q.1.1 (fun x c=>shiftedProjectedCorrectedReward p u
        (shiftedTranslate x (q.1.1,q.2)) c) T.toNNReal q.1.2)/a)^2) ∂shiftedAnnealedLaw dfix R
  have hQ : Tendsto Q atTop (𝓝 b) := by
    simpa only [Q,b,hp,mul_one] using tendsto_mixed_annealed_bracket_density hd A p (by rw [hp];norm_num) hp₀
  have hE : Tendsto E atTop (𝓝 0) := tendsto_mixed_annealed_approximation hd A hA i hi
  have hEs : Tendsto (fun T=>Real.sqrt (E T).toReal) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp ((ENNReal.tendsto_toReal (a:=0) (by simp)).comp hE)
    change Tendsto (fun T=>Real.sqrt (E T).toReal) atTop (𝓝 (Real.sqrt (0:ℝ))) at hh
    simpa only [Real.sqrt_zero] using hh
  obtain ⟨_,_,hcur⟩ := exists_mixed_annealed_current_moments hd
  have hnear : ∀ᶠ T : ℝ in atTop,|Real.sqrt (X T)-Real.sqrt (Q T)|≤Real.sqrt (E T).toReal := by
    filter_upwards [(tendsto_mixedCutoffIndex A).eventually hcur,eventually_gt_atTop (1:ℝ)] with T hcur hT
    dsimp only [X,Q,E] at *
    let l := mixedCutoffIndex A T
    let R := 2^l
    let : NeZero R := ⟨by dsimp [R];positivity⟩
    let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
    let κ := multiplierPlaquette (dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
    let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
    let u := shiftedCorrector (R:=R) κ (p,s • p)
    let r := shiftedProjectedCorrectedReward p u
    let ν := shiftedAnnealedLaw dfix R
    let W := fun z : ShiftedWalkSpace dfix R=>(continuousPath 0 z.1.2 T i:ℝ)/a
    let M := fun z : ShiftedWalkSpace dfix R=>compensatedReward z.1.1
      (fun x c=>r (shiftedTranslate x (z.1.1,z.2)) c) T.toNNReal z.1.2/a
    have hT₀ : 0<T := by linarith
    have ha : 0<a := Real.sqrt_pos.2 (mul_pos hT₀ (Real.rpow_pos_of_pos (Real.log_pos hT) _))
    have ha2 : a^2=T*(Real.log T)^(1/iterationPower dfix) := Real.sq_sqrt (mul_nonneg hT₀.le (Real.rpow_nonneg (Real.log_pos hT).le _))
    have hW : MemLp W 2 ν := by
      have hh : MemLp (fun z : ShiftedWalkSpace dfix R=>(continuousPath 0 z.1.2 T i:ℝ)) 2 ν :=
        (memLp_two_continuousPath (dfix:=dfix) 0 hT₀.le i).comp_measurePreserving
          (measurePreserving_fst (μ:=annealedLaw dfix 0) (ν:=cellShiftLaw R))
      simpa only [W,div_eq_mul_inv,mul_comm] using hh.const_mul a⁻¹
    have hu : Measurable u := (hcur i hi).1
    have huI : MemLp u 2 (shiftedEnvironmentLaw R dfix) := (hcur i hi).2.1
    obtain ⟨hMI,hMmean⟩ := integral_shifted_compensatedReward_sq_eq r
      (measurable_shiftedProjectedCorrectedReward p u hu) (memLp_shiftedProjectedCorrectedReward p u huI) T.toNNReal
    have hM : MemLp M 2 ν := by
      have hMI' : MemLp (fun z : ShiftedWalkSpace dfix R=>compensatedReward z.1.1
        (fun x c=>r (shiftedTranslate x (z.1.1,z.2)) c) T.toNNReal z.1.2) 2 ν := hMI
      simpa only [M,div_eq_mul_inv,mul_comm] using hMI'.const_mul a⁻¹
    have hWM := abs_sqrt_integral_sq_sub_le hW hM
    have hWmean : (∫ z,W z^2 ∂ν)=(∫ z : Environment dfix×WalkSpace,(continuousPath 0 z.2 T i:ℝ)^2 ∂annealedLaw dfix 0)/a^2 := by
      change (∫ z : ShiftedWalkSpace dfix R,((continuousPath 0 z.1.2 T i:ℝ)/a)^2 ∂ν)=_
      simp_rw [div_pow]
      rw [integral_div]
      congr 1
      have hmp := measurePreserving_fst (μ:=annealedLaw dfix 0) (ν:=cellShiftLaw R)
      have hh : AEStronglyMeasurable (fun z : Environment dfix×WalkSpace=>(continuousPath 0 z.2 T i:ℝ)^2) (ν.map Prod.fst) := by
        rw [show ν.map Prod.fst=annealedLaw dfix 0 from hmp.map_eq]
        exact (memLp_two_continuousPath (dfix:=dfix) 0 hT₀.le i).integrable_sq.aestronglyMeasurable
      exact (integral_map hmp.measurable.aemeasurable hh).symm.trans (by rw [show ν.map Prod.fst=annealedLaw dfix 0 from hmp.map_eq])
    have hMmean' : (∫ z,M z^2 ∂ν)=(∫ w,shiftedBracketDensity (R:=R) κ (p,s • p) w ∂shiftedEnvironmentLaw R dfix)*T/a^2 := by
      dsimp only [M]
      simp_rw [div_pow]
      rw [integral_div,hMmean,Real.coe_toNNReal T hT₀.le]
      have he (w : ShiftedEnvironment dfix R) : shiftedRewardRate (fun w c=>r w c^2) w=shiftedBracketDensity κ (p,s • p) w :=
        shiftedRewardRate_corrector_bracket κ (p,s • p) w
      simp_rw [he,mul_comm T]
    have hErr : (∫ z,(W z-M z)^2 ∂ν)=
        (∫⁻ z,ENNReal.ofReal ((((continuousPath 0 z.1.2 T i:ℝ)-
          compensatedReward z.1.1 (fun x c=>r (shiftedTranslate x (z.1.1,z.2)) c) T.toNNReal z.1.2)/a)^2) ∂ν).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (f:=fun z=>(W z-M z)^2) (Eventually.of_forall fun _=>sq_nonneg _) (hW.sub hM).integrable_sq.aestronglyMeasurable]
      congr 1
      apply lintegral_congr
      intro z
      dsimp only [W,M]
      rw [sub_div]
    rw [hWmean,hMmean',hErr,ha2] at hWM
    simpa only [Real.sq_sqrt (mul_nonneg hT₀.le (Real.rpow_nonneg (Real.log_pos hT).le _))] using hWM
  have hsqrtQ := Real.continuous_sqrt.continuousAt.tendsto.comp hQ
  have hsub : Tendsto (fun T=>Real.sqrt (X T)-Real.sqrt (Q T)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hnear,(tendsto_order.1 hEs).2 ε hε] with T hT hεT
    rw [Real.dist_eq,sub_zero]
    exact hT.trans_lt hεT
  have hsqrtX : Tendsto (fun T=>Real.sqrt (X T)) atTop (𝓝 (Real.sqrt b)) := by
    have hh := hsub.add hsqrtQ
    simp only [zero_add,Function.comp_apply] at hh
    exact hh.congr (fun T=>sub_add_cancel _ _)
  have hX := hsqrtX.pow 2
  rw [Real.sq_sqrt hb.le] at hX
  refine hX.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  exact Real.sq_sqrt (div_nonneg (integral_nonneg fun _=>sq_nonneg _) (mul_nonneg (show 0≤T by linarith) (Real.rpow_nonneg (Real.log_pos hT).le _)))


theorem integral_freeCoordinate_sq {dfix : ℕ} (i : Axis) (hi : dfix ≤ i.val)
    {T : ℝ} (hT : 0≤T) :
    (∫ z : Environment dfix×WalkSpace,(continuousPath 0 z.2 T i:ℝ)^2 ∂annealedLaw dfix 0)=T := by
  let R := 1
  let : NeZero R := ⟨by decide⟩
  let p : Axis→ℝ := Pi.single i 1
  let u : ShiftedEnvironment dfix R→ℝ := fun _=>0
  let r := shiftedProjectedCorrectedReward p u
  have hu : Measurable u := measurable_const
  have hI : MemLp u 2 (shiftedEnvironmentLaw R dfix) := memLp_const 0
  obtain ⟨_,h⟩ := integral_shifted_compensatedReward_sq_eq r
    (measurable_shiftedProjectedCorrectedReward p u hu) (memLp_shiftedProjectedCorrectedReward p u hI) T.toNNReal
  have hf (w : ShiftedEnvironment dfix R) : shiftedRewardRate (fun w c=>r w c^2) w=1 := by
    simp only [pow_two]
    simpa only [r,p,u,if_pos rfl,if_true] using shiftedRewardRate_free_eq (R:=R) i i hi w
  have he (z : ShiftedWalkSpace dfix R) : compensatedReward z.1.1
      (fun x c=>r (shiftedTranslate x (z.1.1,z.2)) c) T.toNNReal z.1.2=(continuousPath 0 z.1.2 T i:ℝ) := by
    rw [show r=shiftedProjectedCorrectedReward (Pi.single i 1) u from rfl,
      compensatedReward_shiftedProjectedCorrected (Pi.single i 1) u (z.1.1,z.2) T.toNNReal z.1.2,
      projectedDisplacement_single,Real.coe_toNNReal T hT]
    have hd (x : Lattice) : (∑ j : Axis,(Pi.single i 1 : Axis→ℝ) j*(drift (shiftedTranslate x (z.1.1,z.2)).1 0 j:ℝ))=0 := by
      rw [sum_eq_single i]
      · simp [drift,not_lt.mpr hi]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
    simp_rw [hd]
    simp [u,shiftedGenerator,walkOccupation]
  simp_rw [hf,he,integral_const,probReal_univ,smul_eq_mul,one_mul,mul_one,Real.coe_toNNReal T hT] at h
  let μ := annealedLaw dfix 0
  let ν := shiftedAnnealedLaw dfix R
  have hmp : MeasurePreserving (Prod.fst : ShiftedWalkSpace dfix R→Environment dfix×WalkSpace) ν μ := measurePreserving_fst
  have hm : AEStronglyMeasurable (fun z : Environment dfix×WalkSpace=>(continuousPath 0 z.2 T i:ℝ)^2) (ν.map Prod.fst) := by
    rw [hmp.map_eq]
    exact (memLp_two_continuousPath (dfix:=dfix) 0 hT i).integrable_sq.aestronglyMeasurable
  have hh := integral_map hmp.measurable.aemeasurable hm
  rw [hmp.map_eq] at hh
  exact hh.trans h

theorem tendsto_mixed_annealedMeanSquare_normalized {dfix : ℕ} (hd : dfix=2∨dfix=3) :
    Tendsto (fun T : ℝ=>annealedMeanSquare dfix T/(T*(Real.log T)^(1/iterationPower dfix))) atTop
      (𝓝 (if dfix=2 then 2*(3/(2*Real.pi))^(2/3:ℝ) else 3*Real.sqrt (2/Real.pi))) := by
  let b := if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)
  let L := fun i : Axis=>if i.val<dfix then b else 0
  let F := fun (i : Axis) (T : ℝ)=>(∫ z : Environment dfix×WalkSpace,(continuousPath 0 z.2 T i:ℝ)^2 ∂annealedLaw dfix 0)/
      (T*(Real.log T)^(1/iterationPower dfix))
  have hF (i : Axis) : Tendsto (F i) atTop (𝓝 (L i)) := by
    by_cases hi : i.val<dfix
    · simpa only [L,if_pos hi,b,F] using tendsto_mixed_normalized_walk_coordinate_sq hd 107 le_rfl i hi
    · rw [show L i=0 by simp [L,hi]]
      have hγ : 0<1/iterationPower dfix := by rcases hd with rfl|rfl <;> norm_num [iterationPower]
      have h := (tendsto_rpow_neg_atTop hγ).comp Real.tendsto_log_atTop
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
      have hT₀ : 0<T := by linarith
      have hL : 0<(Real.log T)^(1/iterationPower dfix) := Real.rpow_pos_of_pos (Real.log_pos hT) _
      dsimp only [F,Function.comp_apply]
      rw [integral_freeCoordinate_sq i (Nat.le_of_not_gt hi) hT₀.le,Real.rpow_neg (Real.log_pos hT).le]
      field_simp
  have he : (∑ i,L i)=(if dfix=2 then 2*(3/(2*Real.pi))^(2/3:ℝ) else 3*Real.sqrt (2/Real.pi)) := by
    rcases hd with rfl|rfl <;> norm_num [L,b,Fin.sum_univ_three,Axis]
    all_goals ring
  have hh := tendsto_finsetSum (s:=univ) fun i _=>hF i
  rw [he] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  rw [annealedMeanSquare_eq_sum dfix (by linarith),Finset.sum_div]

theorem annealedMeanSquare_mixed_asymptotic {dfix : ℕ} (hd : dfix=2∨dfix=3) :
    annealedMeanSquare dfix ~[atTop] (fun T : ℝ=>
      (if dfix=2 then 2*(3/(2*Real.pi))^(2/3:ℝ) else 3*Real.sqrt (2/Real.pi))*T*(Real.log T)^(1/iterationPower dfix)) := by
  let C := if dfix=2 then 2*(3/(2*Real.pi))^(2/3:ℝ) else 3*Real.sqrt (2/Real.pi)
  have hC : 0<C := by dsimp [C];split <;> positivity
  apply isEquivalent_of_tendsto_one
  have h := (tendsto_mixed_annealedMeanSquare_normalized hd).div_const C
  change Tendsto _ atTop (𝓝 (C/C)) at h
  rw [div_self hC.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  change annealedMeanSquare dfix T/(T*(Real.log T)^(1/iterationPower dfix))/C=
    annealedMeanSquare dfix T/(C*T*(Real.log T)^(1/iterationPower dfix))
  rw [div_div,mul_comm _ C,mul_assoc]


theorem annealedMeanSquare_two_asymptotic :
    annealedMeanSquare 2 ~[atTop] (fun T : ℝ=>2*(3/(2*Real.pi))^(2/3:ℝ)*T*(Real.log T)^(2/3:ℝ)) := by
  simpa only [if_true,iterationPower,show (1:ℝ)/(3/2)=2/3 by norm_num] using
    (annealedMeanSquare_mixed_asymptotic (dfix:=2) (Or.inl rfl))

theorem annealedMeanSquare_three_asymptotic :
    annealedMeanSquare 3 ~[atTop] (fun T : ℝ=>3*Real.sqrt (2/Real.pi)*T*Real.sqrt (Real.log T)) := by
  simpa only [show ¬(3:ℕ)=2 by decide,if_false,iterationPower,←Real.sqrt_eq_rpow] using
    (annealedMeanSquare_mixed_asymptotic (dfix:=3) (Or.inr rfl))

end OrientedLines
