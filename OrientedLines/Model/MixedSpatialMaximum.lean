module
public import OrientedLines.Model.MixedSummability
public import OrientedLines.Model.CorrectorMoments

/-! # Maximum of the shifted finite-cell corrector in space -/
@[expose] public section
open MeasureTheory Finset Filter Set
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete Analysis
variable {dfix R : ℕ} [NeZero R]

/-- Representatives in the reference cell and the integer index of its translate. -/
theorem shifted_cell_representative (θ : CellShift R) (x : Site 3) (N : ℕ)
    (hx : ∀ i, |x i|≤(R:ℤ)*(N:ℤ)) :
    ∃ y k : Site 3, y∈(Box.originCube R).vertices ∧
      cellResidue R y=θ+cellResidue R x ∧
      (∀ i, -(N:ℤ)-1≤k i ∧ k i≤(N:ℤ)+1) ∧
      x-y=(fun i=>(R:ℤ)*k i-(θ i).val) := by
  let y : Site 3 := fun i=>(x i+(θ i).val)%(R:ℤ)
  let k : Site 3 := fun i=>(x i+(θ i).val)/(R:ℤ)
  have hR : (0:ℤ)<R := by exact_mod_cast NeZero.pos R
  have hy (i : Axis) : 0≤y i ∧ y i<(R:ℤ) := ⟨Int.emod_nonneg _ hR.ne',Int.emod_lt_of_pos _ hR⟩
  have hθ (i : Axis) : (0:ℤ)≤(θ i).val ∧ ((θ i).val:ℤ)<R := ⟨by positivity,by exact_mod_cast ZMod.val_lt (θ i)⟩
  have he (i : Axis) : y i+(R:ℤ)*k i=x i+(θ i).val := Int.emod_add_mul_ediv _ _
  refine ⟨y,k,(Box.originCube R).mem_vertices.mpr ?_,?_,?_,?_⟩
  · intro i
    simpa only [Box.originCube,Pi.zero_apply,zero_add] using ⟨(hy i).1,(hy i).2.le⟩
  · funext i
    simp only [cellResidue,Pi.add_apply,y,ZMod.intCast_mod,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,add_comm]
  · intro i
    have hb := abs_le.mp (hx i)
    constructor
    · by_contra! h
      have h' := mul_le_mul_of_nonneg_left (show k i≤-(N:ℤ)-2 by omega) hR.le
      nlinarith only [h',hb.1,(hy i).2,(hθ i).1,he i,hR]
    · by_contra! h
      have h' := mul_le_mul_of_nonneg_left (show (N:ℤ)+2≤k i by omega) hR.le
      nlinarith only [h',hb.2,(hy i).1,(hθ i).2,he i,hR]
  · funext i
    simp only [Pi.sub_apply]
    linarith only [he i]

/-- The conditional union bound, counting cells rather than lattice vertices. -/
theorem measure_shiftedCorrector_spatial_tail
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j) (P : Datum 3)
    (N : ℕ) (a : ℝ) :
    let U := Box.originCube R
    let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
    let M := fun ω=>U.correctorMaximum hU (κ ω) P
    shiftedEnvironmentLaw R dfix {w : ShiftedEnvironment dfix R | ∃ x : Site 3,
      (∀ j,|x j|≤(R:ℤ)*(N:ℤ)) ∧ a< |shiftedCorrector κ P (shiftedTranslate x w)|}≤
      ((2*N+3:ℕ):ℝ≥0∞)^3*environmentLaw dfix {ω | a<M ω} := by
  dsimp only
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  let M := fun ω=>U.correctorMaximum hU (κ ω) P
  let u := fun ω=>(U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ ω) P : Site 3→ℝ)
  let I := Fintype.piFinset (fun _ : Axis=>Finset.Icc (-(N:ℤ)-1) ((N:ℤ)+1))
  let E := {w : ShiftedEnvironment dfix R | ∃ x : Site 3,
      (∀ j,|x j|≤(R:ℤ)*(N:ℤ)) ∧ a< |shiftedCorrector κ P (shiftedTranslate x w)|}
  have hE : MeasurableSet E := by
    have heq : E=⋃ x : {x : Site 3 // ∀ j,|x j|≤(R:ℤ)*(N:ℤ)}, {w : ShiftedEnvironment dfix R |
          a< |shiftedCorrector κ P (shiftedTranslate x.1 w)|} := by
      ext w
      simp only [E,mem_ofPred_eq,mem_iUnion,Subtype.exists]
      constructor
      · rintro ⟨x,hx,ht⟩; exact ⟨x,hx,ht⟩
      · rintro ⟨x,hx,ht⟩; exact ⟨x,hx,ht⟩
    rw [heq]
    exact MeasurableSet.iUnion fun x=>measurableSet_lt measurable_const
      ((measurable_shiftedCorrector κ hκ P).comp (measurePreserving_shiftedTranslate x.1).measurable).abs
  have hM : Measurable M := U.measurable_correctorMaximum hU hκ P
  have hcard : I.card=(2*N+3)^3 := by
    dsimp only [I]
    rw [Fintype.card_piFinset]
    simp [Int.card_Icc]
    omega
  change (environmentLaw dfix).prod (cellShiftLaw R) E≤_
  rw [Measure.prod_apply_symm hE]
  calc
    _ ≤ ∫⁻ θ : CellShift R,((2*N+3:ℕ):ℝ≥0∞)^3*environmentLaw dfix {ω | a<M ω} ∂cellShiftLaw R := by
      apply lintegral_mono
      intro θ
      let A := fun k : Site 3=>{ω : Environment dfix | a<M (translate (fun j=>(R:ℤ)*k j-(θ j).val) ω)}
      have hsub : (fun ω : Environment dfix=>(ω,θ)) ⁻¹' E⊆⋃ k∈I,A k := by
        rintro ω ⟨x,hx,ht⟩
        obtain ⟨y,k,hy,hres,hk,hxy⟩ := shifted_cell_representative θ x N hx
        have hu (ω : Environment dfix) : u ω∈U.zeroBoundary := (U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ ω) P).property
        have hval := shiftedVertexField_eq_cell u hu (shiftedTranslate x (ω,θ)) hy hres
        change shiftedCorrector κ P (shiftedTranslate x (ω,θ))=u (translate (-y) (translate x ω)) y at hval
        rw [translate_translate,show -y+x=x-y by abel,hxy] at hval
        refine mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨Fintype.mem_piFinset.2 (fun j=>mem_Icc.2 (hk j)),?_⟩⟩
        change a<M (translate (fun j=>(R:ℤ)*k j-(θ j).val) ω)
        rw [hval] at ht
        exact ht.trans_le ((le_add_of_nonneg_right (abs_nonneg _)).trans (U.abs_potentials_le_correctorMaximum hU _ P hy))
      refine (measure_mono hsub).trans ((measure_biUnion_finset_le I A).trans ?_)
      have heq (k : Site 3) : environmentLaw dfix (A k)=environmentLaw dfix {ω | a<M ω} :=
        (measurePreserving_translate (dfix:=dfix) (fun j=>(R:ℤ)*k j-(θ j).val)).measure_preimage
          (show MeasurableSet {ω : Environment dfix | a<M ω} from measurableSet_lt measurable_const hM).nullMeasurableSet
      simp_rw [heq,Finset.sum_const,nsmul_eq_mul,hcard,Nat.cast_pow]
      exact le_rfl
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]

omit [NeZero R] in
theorem exists_mixed_spatial_tail (hd : dfix=2∨dfix=3) (A : ℕ) (hA : 107≤A)
    {L ε : ℝ} (hL : 0<L) (he : 0<ε) :
    ∃ C>0, ∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      ∀ p : Axis→ℝ,(∑ j,p j^2)≤4 → (∀ j : Axis,dfix ≤ j.val→p j=0) →
        shiftedEnvironmentLaw R dfix {w : ShiftedEnvironment dfix R | ∃ x : Site 3,
          (∀ j, |(x j:ℝ)|≤L*a+1) ∧ ε*a< |shiftedCorrector κ (p,s • p) (shiftedTranslate x w)|}≤
          ENNReal.ofReal (C*(s^12)⁻¹) := by
  obtain ⟨B,hB,hmax⟩ := exists_corrector_maximum_even_moment hd 2 (by norm_num)
  obtain ⟨D,hD,hnorm⟩ := exists_mixed_normalization_bounds hd A
  let sT (T : ℝ) := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)
  have hsLim : Tendsto sT atTop atTop := (tendsto_dyadicDiffusivity_atTop hd).comp (tendsto_mixedCutoffIndex A)
  refine ⟨(2*L+7)^3*B^4/ε^4,by positivity,?_⟩
  filter_upwards [(tendsto_mixedCutoffIndex A).eventually hmax,hnorm,hsLim.eventually_ge_atTop D,
    eventually_mixedCutoff_occupation_scale (show 0<dfix by omega) A hA,eventually_gt_atTop (1:ℝ)] with T hmax hnorm hsD hcut hT
  dsimp only at hmax hnorm ⊢
  let l := mixedCutoffIndex A T
  let R := 2^l
  let : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := sT T
  let k := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l
  let κ := multiplierPlaquette k
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  have hT₀ : 0<T := by linarith
  have ha : 0<a := Real.sqrt_pos.2 (mul_pos hT₀ (Real.rpow_pos_of_pos (Real.log_pos hT) _))
  have hs : 1≤s := dyadicDiffusivity_ge _ _ _
  have hs₀ : 0<s := by linarith
  have hR : 0<(R:ℝ) := by positivity
  have hR₁ : 1≤(R:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos R))
  have hn : T*s≤D*a^2 := hnorm.1
  have hTa : T≤a^2 := by
    have h := mul_le_mul_of_nonneg_left hsD hT₀.le
    exact le_of_mul_le_mul_left (show D*T≤D*a^2 by nlinarith only [h,hn]) hD
  have hcut' : (R:ℝ)^2/T≤(s^204)⁻¹ := by dsimp only [R];push_cast;exact hcut
  have hR20 : (R:ℝ)*s^20≤a := by
    apply (pow_le_pow_iff_left₀ (by positivity) ha.le (by decide : (2:ℕ)≠0)).mp
    rw [mul_pow,←pow_mul]
    norm_num only [Nat.reduceMul]
    have h := mul_le_mul_of_nonneg_right hcut' (show 0≤s^40 by positivity)
    have hh : (s^204)⁻¹*s^40≤1 := by
      calc
        _ ≤ (s^204)⁻¹*s^204 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide)) (by positivity)
        _ = _ := inv_mul_cancel₀ (by positivity)
    have hdiv : (R:ℝ)^2*s^40/T≤1 := by simpa only [div_mul_eq_mul_div] using h.trans hh
    exact ((div_le_iff₀ hT₀).1 hdiv).trans (by simpa using hTa)
  have hRa : (R:ℝ)≤a := (le_mul_of_one_le_right hR.le (one_le_pow₀ hs)).trans hR20
  have hscale : (R:ℝ)/a*s^8≤(s^12)⁻¹ := by
    rw [show (R:ℝ)/a*s^8=((R:ℝ)*s^20/a)*(s^12)⁻¹ by field_simp]
    exact mul_le_of_le_one_left (by positivity) ((div_le_iff₀ ha).2 (by simpa using hR20))
  let N := ⌈(L*a+1)/(R:ℝ)⌉₊
  have hN : L*a+1≤(R:ℝ)*(N:ℝ) := by
    have hh := (div_le_iff₀ hR).1 (Nat.le_ceil ((L*a+1)/(R:ℝ)))
    simpa only [mul_comm] using hh
  have hN' : (N:ℝ)≤(L*a+1)/(R:ℝ)+1 :=
    (Nat.ceil_lt_add_one (show 0≤(L*a+1)/(R:ℝ) by positivity)).le
  have hratio : 1≤a/(R:ℝ) := (le_div_iff₀ hR).2 (by simpa using hRa)
  have hN'' : (2*N+3:ℕ)≤(2*L+7)*a/(R:ℝ) := by
    have h' : 1/(R:ℝ)≤1 := (div_le_iff₀ hR).2 (by simpa using hR₁)
    have hh : (N:ℝ)≤L*(a/(R:ℝ))+2 := by rw [add_div,mul_div_assoc] at hN';linarith only [hN',h']
    push_cast
    rw [mul_div_assoc]
    linarith only [hh,hratio]
  intro p hp hp₀
  let P : Datum 3 := (p,s • p)
  let M := fun ω=>U.correctorMaximum hU (κ ω) P
  have hdatum : CorrectorDatum dfix s p (s • p) := Or.inl ⟨hp,hp₀,rfl⟩
  have hM : MemLp M 4 (environmentLaw dfix) ∧ lpNorm M 4 (environmentLaw dfix)≤B*(R:ℝ)*s^2 := by
    have h := hmax U (fun _=>rfl) hU p (s • p) hdatum
    simpa only [show (2*2:ℕ)=4 by decide,Nat.cast_ofNat,Nat.cast_pow,show (R:ℝ)=(2:ℝ)^l by simp [R]] using h
  have hM₀ (ω : Environment dfix) : 0≤M ω := U.correctorMaximum_nonneg hU _ P
  have hI : Integrable (fun ω=>M ω^4) (environmentLaw dfix) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hM₀ _)] using
      hM.1.integrable_norm_pow (by decide : (4:ℕ)≠0)
  have hmoment : (∫ ω,M ω^4 ∂environmentLaw dfix)≤B^4*(R:ℝ)^4*s^8 := by
    have hh := pow_le_pow_left₀ lpNorm_nonneg hM.2 4
    rw [show (4:ℝ≥0∞)=((4:ℕ):ℝ≥0∞) by norm_num,lpNorm_pow_eq_integral_even (by decide) (by decide : Even (4:ℕ)) hM.1.aestronglyMeasurable] at hh
    nlinarith only [hh]
  have htail : environmentLaw dfix {ω | ε*a<M ω}≤ENNReal.ofReal (B^4*(R:ℝ)^4*s^8/(ε*a)^4) := by
    have hm := meas_ge_le_lintegral_div (μ:=environmentLaw dfix) (f:=fun ω=>ENNReal.ofReal (M ω^4))
      (ε:=ENNReal.ofReal ((ε*a)^4))
      (ENNReal.measurable_ofReal.comp ((U.measurable_correctorMaximum hU (measurable_multiplierPlaquette k) P).pow_const 4)).aemeasurable
      (by positivity) ENNReal.ofReal_ne_top
    refine (measure_mono (t:={ω | ENNReal.ofReal ((ε*a)^4)≤ENNReal.ofReal (M ω^4)}) ?_).trans (hm.trans ?_)
    · intro ω hω
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hω.le 4)
    · rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>by positivity),
        ←ENNReal.ofReal_div_of_pos (by positivity)]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hmoment (by positivity))
  refine (measure_mono (t:={w : ShiftedEnvironment dfix R | ∃ x : Site 3,
    (∀ j,|x j|≤(R:ℤ)*(N:ℤ)) ∧ ε*a< |shiftedCorrector κ P (shiftedTranslate x w)|}) ?_).trans
    ((measure_shiftedCorrector_spatial_tail κ (measurable_multiplierPlaquette k) P N (ε*a)).trans ?_)
  · rintro w ⟨x,hx,ht⟩
    refine ⟨x,fun j=>?_,ht⟩
    have hj := (hx j).trans hN
    exact_mod_cast hj
  · refine (mul_le_mul_right htail _).trans ?_
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change ((2*N+3:ℕ):ℝ)^3*(B^4*(R:ℝ)^4*s^8/(ε*a)^4)≤(2*L+7)^3*B^4/ε^4*(s^12)⁻¹
    calc
      _ ≤ ((2*L+7)*a/(R:ℝ))^3*(B^4*(R:ℝ)^4*s^8/(ε*a)^4) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hN'' 3) (by positivity)
      _ = ((2*L+7)^3*B^4/ε^4)*((R:ℝ)/a*s^8) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)

omit [NeZero R] in
theorem tsum_mixed_spatial_tail_lt_top (hd : dfix=2∨dfix=3) (A : ℕ) (hA : 107≤A)
    {L ε : ℝ} (hL : 0<L) (he : 0<ε)
    (p : Axis→ℝ) (hp : (∑ j,p j^2)≤4) (hp₀ : ∀ j : Axis,dfix ≤ j.val→p j=0) :
    (∑' n : ℕ,
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      shiftedEnvironmentLaw R dfix {w : ShiftedEnvironment dfix R | ∃ x : Site 3,
        (∀ j, |(x j:ℝ)|≤L*a+1) ∧ ε*a< |shiftedCorrector κ (p,s • p) (shiftedTranslate x w)|})<∞ := by
  obtain ⟨C,hC,h⟩ := exists_mixed_spatial_tail hd A hA hL he
  have hdy := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  refine tsum_ennreal_lt_top_of_eventually_le _ (fun _=>measure_ne_top _ _)
    ((summable_mixed_dyadic_inv_pow_twelve hd A).mul_left C) ?_
  filter_upwards [hdy.eventually h] with n hn
  exact ⟨by positivity,hn p hp hp₀⟩

end OrientedLines
