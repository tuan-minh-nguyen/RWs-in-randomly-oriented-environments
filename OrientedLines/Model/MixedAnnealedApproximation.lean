module
public import OrientedLines.Model.MixedAnnealedCurrent
public import OrientedLines.Model.MixedDriftTail
public import OrientedLines.Model.ShiftedTimeStationarity
public import OrientedLines.Model.ShiftedLowFrequencyL2

/-! # Mean-square approximation of the walk by its corrected martingale -/
@[expose] public section
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Analysis Discrete
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {dfix R : ℕ} [NeZero R]

theorem ae_shifted_occupation_add (f g h : ShiftedEnvironment dfix R→ℝ)
    (heq : f=ᵐ[shiftedEnvironmentLaw R dfix]fun w=>g w+h w) :
    ∀ᵐ q : ShiftedWalkSpace dfix R ∂shiftedAnnealedLaw dfix R,∀ t : ℝ≥0,
      walkOccupation (fun z=>f (shiftedTranslate z (q.1.1,q.2))) t q.1.2=
      walkOccupation (fun z=>g (shiftedTranslate z (q.1.1,q.2))) t q.1.2+
      walkOccupation (fun z=>h (shiftedTranslate z (q.1.1,q.2))) t q.1.2 := by
  have ha : ∀ᵐ q : ShiftedWalkSpace dfix R ∂shiftedAnnealedLaw dfix R,
      ∀ n,f (shiftedEnvAtJump n q)=g (shiftedEnvAtJump n q)+h (shiftedEnvAtJump n q) :=
    ae_all_iff.2 fun n =>
      (show MeasurePreserving (shiftedEnvAtJump n) (shiftedAnnealedLaw dfix R)
        (shiftedEnvironmentLaw R dfix) from
          ⟨measurable_shiftedEnvAtJump n,map_shiftedEnvAtJump n⟩).quasiMeasurePreserving.ae heq
  filter_upwards [ha] with q hq
  intro t
  rw [←walkOccupation_add_fun]
  unfold walkOccupation
  apply intervalIntegral.integral_congr
  intro s hs
  exact hq ((realizedJumpClock q.1.2.1).count s)

theorem measurable_shiftedEnvAtTime (t : ℝ) :
    Measurable (fun q : ShiftedWalkSpace dfix R=>
      shiftedTranslate (continuousPath 0 q.1.2 t) (q.1.1,q.2)) := by
  have hp : Measurable (fun q : ShiftedWalkSpace dfix R => continuousPath 0 q.1.2 t) :=
    (measurable_continuousPath 0 t).comp (measurable_snd.comp measurable_fst)
  have ht : Measurable (fun p : Lattice × ShiftedEnvironment dfix R => shiftedTranslate p.1 p.2) :=
    measurable_from_prod_countable_right fun x=>(measurePreserving_shiftedTranslate x).measurable
  exact ht.comp (hp.prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

theorem projectedDisplacement_single (i : Axis) (x : Lattice) :
    projectedDisplacement (Pi.single i 1) x=(x i:ℝ) := by
  classical
  unfold projectedDisplacement
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji; simp [Pi.single_eq_of_ne hji]
  · simp

theorem lintegral_shifted_corrected_approximation_le
    (i : Axis) (u g h : ShiftedEnvironment dfix R→ℝ)
    (hu : Measurable u) (hg : Measurable g) (hh : Measurable h)
    (heq : (fun w : ShiftedEnvironment dfix R=>(drift w.1 0 i:ℝ)+shiftedGenerator u w)
      =ᵐ[shiftedEnvironmentLaw R dfix]fun w=>g w+h w)
    (S : ℝ≥0) :
    (∫⁻ q : ShiftedWalkSpace dfix R,ENNReal.ofReal (((continuousPath 0 q.1.2 S i:ℝ)-
      compensatedReward q.1.1 (fun x c=>shiftedProjectedCorrectedReward (Pi.single i 1) u
        (shiftedTranslate x (q.1.1,q.2)) c) S q.1.2)^2) ∂shiftedAnnealedLaw dfix R)≤
      4*(2*(∫⁻ w,ENNReal.ofReal (u w^2) ∂shiftedEnvironmentLaw R dfix)+
        (∫⁻ q : ShiftedWalkSpace dfix R,occupationRunningSquare
          (fun z=>g (shiftedTranslate z (q.1.1,q.2))) S q.1.2 ∂shiftedAnnealedLaw dfix R)+
        (∫⁻ q : ShiftedWalkSpace dfix R,occupationRunningSquare
          (fun z=>h (shiftedTranslate z (q.1.1,q.2))) S q.1.2 ∂shiftedAnnealedLaw dfix R)) := by
  let μ := shiftedAnnealedLaw dfix R
  let F := fun q : ShiftedWalkSpace dfix R=>ENNReal.ofReal (u (shiftedTranslate (continuousPath 0 q.1.2 S) (q.1.1,q.2))^2)
  let G := fun q : ShiftedWalkSpace dfix R=>ENNReal.ofReal (u (q.1.1,q.2)^2)
  let H := fun q : ShiftedWalkSpace dfix R=>occupationRunningSquare (fun z=>g (shiftedTranslate z (q.1.1,q.2))) S q.1.2
  let J := fun q : ShiftedWalkSpace dfix R=>occupationRunningSquare (fun z=>h (shiftedTranslate z (q.1.1,q.2))) S q.1.2
  have hF : Measurable F := ENNReal.measurable_ofReal.comp ((hu.comp (measurable_shiftedEnvAtTime S)).pow_const 2)
  have hG : Measurable G := ENNReal.measurable_ofReal.comp ((hu.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).pow_const 2)
  have hH : Measurable H := measurable_shifted_occupationRunningSquare g hg S
  have hJ : Measurable J := measurable_shifted_occupationRunningSquare h hh S
  have hFmean : (∫⁻ q,F q ∂μ)=∫⁻ w,ENNReal.ofReal (u w^2) ∂shiftedEnvironmentLaw R dfix :=
    lintegral_shiftedEnvAtTime_eq S _ (ENNReal.measurable_ofReal.comp (hu.pow_const 2))
  have hGmean : (∫⁻ q,G q ∂μ)=∫⁻ w,ENNReal.ofReal (u w^2) ∂shiftedEnvironmentLaw R dfix := by
    simpa only [G,μ,continuousPath_zero,shiftedTranslate_zero,Function.comp_apply] using
      (lintegral_shiftedEnvAtTime_eq (dfix:=dfix) (R:=R) 0 _ (ENNReal.measurable_ofReal.comp (hu.pow_const 2)))
  calc
    _ ≤ ∫⁻ q,4*((F q+G q)+H q+J q) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_shifted_occupation_add _ g h heq] with q hq
      rw [compensatedReward_shiftedProjectedCorrected (Pi.single i 1) u (q.1.1,q.2) S q.1.2,projectedDisplacement_single]
      have he (x : Lattice) : (∑ j : Axis,(Pi.single i 1 : Axis→ℝ) j*(drift (shiftedTranslate x (q.1.1,q.2)).1 0 j:ℝ))=
          (drift (shiftedTranslate x (q.1.1,q.2)).1 0 i:ℝ) := by
        classical
        rw [Finset.sum_eq_single i]
        · simp
        · intro j hj hji; simp [Pi.single_eq_of_ne hji]
        · simp
      simp_rw [he]
      rw [hq S]
      let a := u (shiftedTranslate (continuousPath 0 q.1.2 S) (q.1.1,q.2))
      let b := u (q.1.1,q.2)
      let c := walkOccupation (fun z=>g (shiftedTranslate z (q.1.1,q.2))) S q.1.2
      let d := walkOccupation (fun z=>h (shiftedTranslate z (q.1.1,q.2))) S q.1.2
      have hc : ENNReal.ofReal (c^2)≤H q := by
        dsimp only [H,occupationRunningSquare]
        exact le_iSup (fun t : Set.Iic S=>ENNReal.ofReal ((walkOccupation (fun z=>g (shiftedTranslate z (q.1.1,q.2))) t.val q.1.2)^2)) ⟨S,Set.mem_Iic.mpr le_rfl⟩
      have hd : ENNReal.ofReal (d^2)≤J q := by
        dsimp only [J,occupationRunningSquare]
        exact le_iSup (fun t : Set.Iic S=>ENNReal.ofReal ((walkOccupation (fun z=>h (shiftedTranslate z (q.1.1,q.2))) t.val q.1.2)^2)) ⟨S,Set.mem_Iic.mpr le_rfl⟩
      have hsq : (-a+b+c+d)^2≤4*(a^2+b^2+c^2+d^2) := by
        nlinarith only [sq_nonneg (a+b),sq_nonneg (a+c),sq_nonneg (a+d),sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
      have hrew : ((continuousPath 0 q.1.2 S i:ℝ)-((continuousPath 0 q.1.2 S i:ℝ)+a-b-(c+d))) = -a+b+c+d := by ring
      change ENNReal.ofReal (((continuousPath 0 q.1.2 S i:ℝ)-((continuousPath 0 q.1.2 S i:ℝ)+a-b-(c+d)))^2)≤_
      rw [hrew]
      refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),ENNReal.ofReal_add (by positivity) (sq_nonneg _),
        ENNReal.ofReal_add (by positivity) (sq_nonneg _),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      norm_num
      exact mul_le_mul' le_rfl (add_le_add (add_le_add le_rfl hc) hd)
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left (f:=fun q=>F q+G q+H q) ((hF.add hG).add hH),
        lintegral_add_left (f:=fun q=>F q+G q) (hF.add hG),lintegral_add_left hF,hFmean,hGmean,two_mul]

theorem exists_mixed_annealed_approximation_bound (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) :
    ∃ C>0,∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let δ := dyadicDefect (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      ∀ i : Axis,i.val<dfix →
        let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
        let u := shiftedCorrector (R:=R) κ P
        (∫⁻ q : ShiftedWalkSpace dfix R,ENNReal.ofReal ((((continuousPath 0 q.1.2 T i:ℝ)-
          compensatedReward q.1.1 (fun x c=>shiftedProjectedCorrectedReward (Pi.single i 1) u
            (shiftedTranslate x (q.1.1,q.2)) c) T.toNNReal q.1.2)/a)^2)
              ∂shiftedAnnealedLaw dfix R)≤ENNReal.ofReal (C*(δ+(1+Real.log s)/s)) := by
  obtain ⟨B,hB,hBmom⟩ := exists_mixed_annealed_current_moments hd
  obtain ⟨F,hF,hL2⟩ := exists_shifted_lowFrequency_drift_L2 (dfix:=dfix)
  obtain ⟨D,hD,hlog⟩ := exists_mixed_logRatio_bound hd A 1 (by norm_num)
  obtain ⟨N,hN,hnorm⟩ := exists_mixed_normalization_bounds hd A
  let C := 4*(74*B+F*D)
  refine ⟨C*N,by dsimp [C];positivity,?_⟩
  filter_upwards [(tendsto_mixedCutoffIndex A).eventually hBmom,hlog,hnorm,
    eventually_mixedCutoff_occupation_scale (show 0<dfix by omega) A hA,
    eventually_gt_atTop (1:ℝ)] with T hBmom hlog hnorm hcut hT
  dsimp only at hBmom hlog hnorm ⊢
  let l := mixedCutoffIndex A T
  let R := 2^l
  let : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let hs : 0<s := dyadicDiffusivity_pos _ _ _
  let σ := lineStreamDiagonal dfix s 1
  let K := fun i : OrientedAxis dfix=>ballComplCutoff (T:=2*Real.pi)
    (lineStreamDiagonal_pos (dfix:=dfix) hs zero_lt_one i) (inv_pos.mpr (show 0<(2:ℝ)^l by positivity))
  let κ := multiplierPlaquette (dyadicMultipliers dfix hs zero_lt_one l)
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  let δ := dyadicDefect (show 0<dfix by omega) zero_lt_one l
  let S := T.toNNReal
  have hT₀ : 0<T := by linarith
  have hS : (S:ℝ)=T := Real.coe_toNNReal T hT₀.le
  have hS₁ : 1≤(S:ℝ) := hS ▸ hT.le
  have ha : 0<a := Real.sqrt_pos.2 (mul_pos hT₀ (Real.rpow_pos_of_pos (Real.log_pos hT) _))
  have hs₁ : 1≤s := dyadicDiffusivity_ge _ _ _
  have hδ : 0≤δ := dyadicDefect_nonneg _ _ _
  have hcut' : (R:ℝ)^2/T≤(s^204)⁻¹ := by
    dsimp only [R]; push_cast; exact hcut
  have hR : (R:ℝ)^2≤T := by
    apply (div_le_one hT₀).1
    exact hcut'.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hs₁))
  intro i hi
  let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
  let u := shiftedCorrector (R:=R) κ P
  let r := shiftedEdgeField (R:=R) (fun ω=>U.correctorDifference hU (κ ω) P)
  let v := cutoffLowDrift σ K
  let c := shiftedTransportCurrent v u
  let V := fun j w=>-r w j/2+c w j
  let f := fun w : ShiftedEnvironment dfix R=> (drift w.1 0 i : ℝ)+shiftedGenerator u w
  let g := fun w : ShiftedEnvironment dfix R=>shiftedCurrentDivergence V w
  let h := fun w : ShiftedEnvironment dfix R=>v w.1 i
  have hκ : κ=multiplierPlaquette (fun j k=>cutLp (K j) k) := by
    unfold κ; rw [dyadicMultipliers_eq_cutoff]; rfl
  have hq := (measurePreserving_fst (μ:=environmentLaw dfix) (ν:=cellShiftLaw R)).quasiMeasurePreserving.ae
    (ae_shifted_corrector_drift (R:=R) σ K s)
  have heq : f=ᵐ[shiftedEnvironmentLaw R dfix]fun w=>g w+h w := by
    filter_upwards [hq] with w hw
    have hh := hw w.2 i
    dsimp only at hh
    change f w=g w+h w
    dsimp only [f,g,h,V,c,r,u,v]
    rw [hκ]
    exact hh.trans (by rw [add_comm];rfl)
  obtain ⟨hu,huI,hV,hUmean,hVmean⟩ := hBmom i hi
  have hg : Measurable g := by
    unfold g shiftedCurrentDivergence
    exact Finset.measurable_sum _ fun j _=>(((hV j).1.comp (measurePreserving_shiftedTranslate _).measurable).sub (hV j).1)
  have hh : Measurable h := by
    dsimp only [h,v,cutoffLowDrift]
    simp only [dif_pos hi]
    exact (Lp.stronglyMeasurable _).measurable.comp measurable_fst
  have hc := lintegral_shifted_currentDivergenceRunningSquare_le V (fun j=>(hV j).1) (fun j=>(hV j).2) S
  have hl := hL2 R ⟨i,hi⟩ (show 0<(2:ℝ)^l by positivity) σ
    (fun j k=>lineStreamDiagonal_pos (dfix:=dfix) hs zero_lt_one j k) S hS₁
  dsimp only at hl
  have ha' := lintegral_shifted_corrected_approximation_le i u g h hu hg hh heq S
  have hpos₁ : 0≤1+s*δ := by positivity
  have hpos₂ : 0≤1+Real.log s := by linarith only [Real.log_nonneg hs₁]
  have hlog' : 1+Real.log (1+(S:ℝ)/((2:ℝ)^l)^2)≤D*(1+Real.log s) := by
    rw [hS]; simpa only [mul_one] using hlog
  have hL : (∫⁻ q : ShiftedWalkSpace dfix R,occupationRunningSquare
      (fun z=>h (shiftedTranslate z (q.1.1,q.2))) S q.1.2 ∂shiftedAnnealedLaw dfix R)≤
      ENNReal.ofReal (F*T*D*(1+Real.log s)) := by
    refine hl.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hS] at hlog' ⊢
    nlinarith only [mul_le_mul_of_nonneg_left hlog' (show 0≤F*T by positivity)]
  have hcur : (∫⁻ q : ShiftedWalkSpace dfix R,occupationRunningSquare
      (fun z=>g (shiftedTranslate z (q.1.1,q.2))) S q.1.2 ∂shiftedAnnealedLaw dfix R)≤
      ENNReal.ofReal (72*T*B*(1+s*δ)) := by
    refine hc.trans (le_trans (mul_le_mul' le_rfl hVmean) ?_)
    rw [←ENNReal.ofReal_coe_nnreal,hS,show (72:ℝ≥0∞)=ENNReal.ofReal 72 by norm_num,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by change 72*T*(B*(1+s*δ))≤_; ring_nf; rfl)
  have hbound := ha'.trans (mul_le_mul' le_rfl (add_le_add (add_le_add (mul_le_mul' le_rfl hUmean) hcur) hL))
  have hb : 4*(2*ENNReal.ofReal (B*(R:ℝ)^2*(1+s*δ))+ENNReal.ofReal (72*T*B*(1+s*δ))+
      ENNReal.ofReal (F*T*D*(1+Real.log s)))≤ENNReal.ofReal (C*T*(1+s*δ+Real.log s)) := by
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,show (4:ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity),
      ←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    nlinarith only [mul_le_mul_of_nonneg_left hR (show 0≤2*B*(1+s*δ) by positivity),
      mul_nonneg (show 0≤74*B*T by positivity) (Real.log_nonneg hs₁),
      mul_nonneg (show 0≤F*T*D by positivity) (show 0≤s*δ by positivity)]
  have he (x : ℝ) : ENNReal.ofReal ((x/a)^2)=ENNReal.ofReal (a⁻¹^2)*ENNReal.ofReal (x^2) := by
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  change (∫⁻ q : ShiftedWalkSpace dfix R,ENNReal.ofReal ((((continuousPath 0 q.1.2 T i:ℝ)-
    compensatedReward q.1.1 (fun x c=>shiftedProjectedCorrectedReward (Pi.single i 1) u
      (shiftedTranslate x (q.1.1,q.2)) c) S q.1.2)/a)^2) ∂shiftedAnnealedLaw dfix R)≤_
  have hboundT := hbound.trans hb
  rw [hS] at hboundT
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl hboundT).trans ?_
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hn : T*s≤N*a^2 := hnorm.1
  have hx : 0≤1+s*δ+Real.log s := by linarith only [hpos₁,Real.log_nonneg hs₁]
  have hp : 0≤C*(1+s*δ+Real.log s) := mul_nonneg (by dsimp [C]; positivity) hx
  calc
    a⁻¹^2*(C*T*(1+s*δ+Real.log s)) =
        (T*s)/(a^2)*(C*(1+s*δ+Real.log s)/s) := by field_simp
    _ ≤ N*(C*(1+s*δ+Real.log s)/s) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos ha)).2 hn) (div_nonneg hp hs.le)
    _ = _ := by
      change N*(C*(1+s*δ+Real.log s)/s)=C*N*(δ+(1+Real.log s)/s)
      field_simp; ring

theorem tendsto_mixed_annealed_approximation (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (i : Axis) (hi : i.val<dfix) :
    Tendsto (fun T : ℝ=>
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
      let u := shiftedCorrector (R:=R) κ P
      ∫⁻ q : ShiftedWalkSpace dfix R,ENNReal.ofReal ((((continuousPath 0 q.1.2 T i:ℝ)-
        compensatedReward q.1.1 (fun x c=>shiftedProjectedCorrectedReward (Pi.single i 1) u
          (shiftedTranslate x (q.1.1,q.2)) c) T.toNNReal q.1.2)/a)^2)
            ∂shiftedAnnealedLaw dfix R) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := exists_mixed_annealed_approximation_bound hd A hA
  obtain ⟨β,B,hβ,_,hB,hdef⟩ := exists_mixed_defect_power_decay hd A
  let s (T : ℝ) := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)
  let δ (T : ℝ) := dyadicDefect (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)
  have hs : Tendsto s atTop atTop := (tendsto_dyadicDiffusivity_atTop hd).comp (tendsto_mixedCutoffIndex A)
  have hz : Tendsto (fun T=>s T^(-β)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop hβ).comp hs
  have hz' : Tendsto δ atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds (x:=B) |>.mul hz) ?_ hdef
    exact Eventually.of_forall fun _=>dyadicDefect_nonneg _ _ _
  have hlog : Tendsto (fun T=>Real.log (s T)/s T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hs
  have hinv : Tendsto (fun T=>(s T)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have hlog' : Tendsto (fun T=>(1+Real.log (s T))/s T) atTop (𝓝 0) := by
    simpa only [add_div,one_div,zero_add] using hinv.add hlog
  have hlim : Tendsto (fun T=>C*(δ T+(1+Real.log (s T))/s T)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds (x:=C) |>.mul (hz'.add hlog')
  have hlim' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  simp only [ENNReal.ofReal_zero] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
      (Eventually.of_forall fun _=>bot_le) ?_
  filter_upwards [h] with T hT
  exact hT i hi
end OrientedLines
