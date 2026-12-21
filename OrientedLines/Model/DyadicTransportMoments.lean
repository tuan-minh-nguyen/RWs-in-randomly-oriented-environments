module

public import OrientedLines.Model.TransportMomentTransfer

/-! # Stationary transport-current moments for the actual dyadic corrector -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


open scoped Topology

/-- The two transport-current moment bounds of Proposition 5.3.
The second is proved with the stronger power four in its proof. -/
theorem exists_dyadic_transport_moments (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R]; positivity⟩
      let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let σ := lineStreamDiagonal dfix S 1
      let K := fun i=>ballComplCutoff (T:=2*Real.pi)
        (lineStreamDiagonal_pos (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one i)
        (inv_pos.mpr (show 0<(2:ℝ)^l by positivity))
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one l)
      let δ := dyadicDefect (show 0<dfix by omega) zero_lt_one l
      let ν := shiftedEnvironmentLaw R dfix
      ∀ i : Axis, i.val<dfix →
        let P : Datum 3 := (Pi.single i 1,S • Pi.single i 1)
        let u := shiftedCorrector (R:=R) κ P
        let a := shiftedTransportDensity (cutoffLowDrift σ K) u
        MemLp u 2 ν ∧ MemLp a 2 ν ∧
        (∫ w,u w^2 ∂ν)/(R:ℝ)^2+(∫ w,a w ∂ν)≤C*(1+S*δ) ∧
        (∫ w,a w^2 ∂ν)≤C*S^4 := by
  obtain ⟨C₀,hC₀,hrange⟩ := exists_corrector_scale_range hd
  obtain ⟨C₁,hC₁,hweight⟩ := eventually_dyadic_weighted_potential hd
  let B := 3*Real.exp 2*Real.sqrt 16*Real.exp 3
  let H := 8*(2+2304*(Real.exp 2)^2*(2*Real.pi*(5*C₀)))*4
  let C := 7*C₁+720000*B^4*H^2
  have hB : 0≤B := by dsimp [B]; positivity
  have hH : 0≤H := by dsimp [H]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [hrange,hweight,eventually_dyadic_low_drift_max hd] with l hr hw hl
  dsimp only at hw hl ⊢
  let R : ℕ := 2^l
  let hR : 0<R := by dsimp [R]; positivity
  letI : NeZero R := ⟨hR.ne'⟩
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>hR
  let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  let hS₀ := zero_lt_one.trans_le hS
  let R' := (2:ℝ)^l
  have hR' : (R:ℝ)=R' := by simp [R,R']
  let σ := lineStreamDiagonal dfix S 1
  let K := fun i=>ballComplCutoff (T:=2*Real.pi) (lineStreamDiagonal_pos (dfix:=dfix) hS₀ zero_lt_one i)
    (inv_pos.mpr (show 0<R' by dsimp [R']; positivity))
  let m := dyadicMultipliers dfix hS₀ zero_lt_one l
  let κ := multiplierPlaquette m
  let v := cutoffLowDrift σ K
  let M := cellScaledLowDriftMax U R' σ K
  let δ := dyadicDefect (show 0<dfix by omega) zero_lt_one l
  let ν := shiftedEnvironmentLaw R dfix
  let μ := environmentLaw dfix
  intro i hi
  let P : Datum 3 := (Pi.single i 1,S • Pi.single i 1)
  let u := fun ω=>(U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ ω) P : Site 3→ℝ)
  let uR := shiftedVertexField (R:=R) u
  let a := shiftedTransportDensity v uR
  let c := cellTransportCurrent v u
  have hum := U.measurable_minimisingPotential_apply hU (fun _ _=>zero_lt_one) (measurable_multiplierPlaquette m) P
  have hu (ω) : u ω∈U.zeroBoundary := (U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ ω) P).property
  have hvm (j : Axis) : Measurable fun ω=>v ω j := by
    by_cases hj : j.val<dfix
    · simp only [v,cutoffLowDrift,dif_pos hj]
      exact (Lp.stronglyMeasurable _).measurable
    · simp only [v,cutoffLowDrift,dif_neg hj]
      exact measurable_const
  have hM0 (ω) : 0≤M ω := cellScaledLowDriftMax_nonneg U R' σ K ω
  have hMmax (ω x) (hx : x∈U.vertices) (j) : |(R:ℝ)*v (translate x ω) j|≤M ω := by
    rw [hR']
    exact abs_scaled_low_drift_le_max U R' σ K ω x hx j
  have hW := hw i hi
  have hfirst := shifted_transport_first_moments v u hvm hum hu M hM0 hMmax hW.1
  dsimp only at hfirst
  have hfirst' := hfirst.2.2.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hW.2 (by norm_num : 0≤(7:ℝ))) (sq_nonneg (R:ℝ)))
  have hR₂ : 0<(R:ℝ)^2 := by positivity
  change (∫ w,uR w^2 ∂ν)/(R:ℝ)^2+(∫ w,a w ∂ν)≤7*(C₁*R'^2*(1+S*δ))/(R:ℝ)^2 at hfirst'
  rw [←hR'] at hfirst'
  have hfirstBound : (∫ w,uR w^2 ∂ν)/(R:ℝ)^2+(∫ w,a w ∂ν)≤7*C₁*(1+S*δ) := by
    refine hfirst'.trans_eq ?_
    field_simp <;> ring
  have hP : CorrectorDatum dfix S P.1 P.2 := by
    left
    refine ⟨?_,?_,rfl⟩
    · change (∑ j : Axis, ((Pi.single i (1:ℝ) : Axis→ℝ) j)^2)≤4
      rw [Finset.sum_eq_single i] <;> simp [Pi.single_apply]
    · intro j hj
      have hji : j≠i := by intro e; subst j; omega
      simp [P,Pi.single_apply,hji]
  let E := fun ω=>U.coarseForm (fun _ _=>1) (κ ω) P.1 P.2
  have hE : MemLp E 4 μ ∧ lpNorm E 4 μ≤H*S^2 := by
    simpa only [H,Nat.cast_ofNat] using corrector_energy_moments hd C₀ hC₀ U l (fun _=>rfl) S hS hr 4 (by decide) P.1 P.2 hP
  have hM8 : MemLp M 8 μ ∧ lpNorm M 8 μ≤B := by
    simpa only [ENNReal.ofReal_ofNat,show (2:ℝ)*8=16 by norm_num] using hl.2.1 8 (by norm_num)
  have hM4 : MemLp (fun ω=>M ω^2) 4 μ ∧ lpNorm (fun ω=>M ω^2) 4 μ=(lpNorm M 8 μ)^2 := by
    simpa using lpNorm_sq_eq_double (k:=4) (by decide) (by simpa using hM8.1)
  have hM2 : MemLp (fun ω=>M ω^4) 2 μ ∧ lpNorm (fun ω=>M ω^4) 2 μ≤B^4 := by
    have hh := lpNorm_sq_eq_double (k:=2) (by decide) (f:=fun ω=>M ω^2) (by simpa using hM4.1)
    simp only [Nat.cast_ofNat,show (2*2:ℕ)=4 by decide,←pow_mul] at hh
    refine ⟨hh.1,?_⟩
    rw [hh.2,hM4.2,← pow_mul]
    exact pow_le_pow_left₀ lpNorm_nonneg hM8.2 4
  have hE2 : MemLp (fun ω=>E ω^2) 2 μ ∧ lpNorm (fun ω=>E ω^2) 2 μ≤(H*S^2)^2 := by
    have hh := lpNorm_sq_eq_double (k:=2) (by decide) (by simpa using hE.1)
    simp only [Nat.cast_ofNat,show (2*2:ℕ)=4 by decide] at hh
    exact ⟨hh.1,hh.2.le.trans (pow_le_pow_left₀ lpNorm_nonneg hE.2 2)⟩
  have hprod : Integrable (fun ω=>M ω^4*E ω^2) μ ∧
      (∫ ω,M ω^4*E ω^2 ∂μ)≤B^4*(H*S^2)^2 := by
    have hh := lpNorm_product_le_of_double (k:=1) (by decide) (by simpa using hM2.1) (by simpa using hE2.1)
    simp only [Nat.cast_one,show (2*1:ℕ)=2 by decide,Nat.cast_ofNat] at hh
    have hI := memLp_one_iff_integrable.mp hh.1
    refine ⟨hI,?_⟩
    rw [lpNorm_one_eq_integral_norm hI.aestronglyMeasurable] at hh
    have he : (fun ω=>‖M ω^4*E ω^2‖)=(fun ω=>M ω^4*E ω^2) :=
      funext fun ω=>Real.norm_of_nonneg (by positivity)
    exact (by simpa only [he] using hh.2 : (∫ ω,M ω^4*E ω^2 ∂μ)≤
      lpNorm (fun ω=>M ω^4) 2 μ*lpNorm (fun ω=>E ω^2) 2 μ).trans
      (mul_le_mul hM2.2 hE2.2 lpNorm_nonneg (pow_nonneg hB 4))
  let Q := fun ω=>U.edgeInner (fun _ _=>1) (fun x j=>c ω x j^4)
  have hQ0 (ω) : 0≤Q ω := by
    dsimp [Q,Box.edgeInner]
    exact div_nonneg (sum_nonneg fun p _=>mul_nonneg (mul_nonneg (U.edgeWeight_pos p.1 p.2).le zero_le_one) (by positivity)) (Nat.cast_nonneg _)
  have hQm : Measurable Q := by
    unfold Q Box.edgeInner
    simp only [mul_one]
    refine (Finset.measurable_sum _ fun p _=>measurable_const.mul ?_).div_const _
    unfold c cellTransportCurrent
    exact (((hvm p.2).comp (measurable_translate p.1)).neg.mul
      (Box.measurable_edgeAvg_family hum p.1 p.2)).pow_const 4
  have hQbound (ω) : Q ω≤60000*(M ω^4*E ω^2) := by
    let G := U.edgeInner (grad (u ω)) (grad (u ω))
    have hG : 0≤G := U.edgeInner_self_nonneg _
    have hG' : G≤E ω := by
      let z := U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) P
      have hf := U.minimiser_fst_eq_potential 0 hU (fun _ _=>zero_lt_one) (κ ω) P
      have h := U.energy_ge_gradient_potential zero_lt_one (κ ω) (hu ω) hf
      rw [one_mul] at h
      exact h.trans_eq (U.minEnergy_eq_of_isMin (fun _ _=>zero_le_one)
        (U.isAdmissible_minimiser hU (fun _ _=>zero_lt_one) (κ ω) P)
        (fun _ hz=>U.energy_minimiser_le hU (fun _ _=>zero_lt_one) (κ ω) P hz)).symm
    have hh := U.cellTransport_four_le (fun _=>hR) (u ω) (fun x j=>v (translate x ω) j)
      (M ω/R) (div_nonneg (hM0 ω) (by positivity)) (fun x hx j=>by
        have h := hMmax ω x hx j
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
        exact (le_div_iff₀ (by positivity : 0<(R:ℝ))).mpr (by simpa only [mul_comm] using h))
    refine hh.trans ?_
    have h4 := U.cube_zeroBoundary_four_le R hR (fun _=>rfl) (u ω) (hu ω)
    refine (mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hG hG' 2) (by positivity))) (by positivity : 0≤3*(M ω/R)^4)).trans_eq ?_
    field_simp <;> ring
  have hQI : Integrable Q μ := (hprod.1.const_mul 60000).mono' hQm.aestronglyMeasurable
    (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (hQ0 ω)]; exact hQbound ω)
  have hsecond := shifted_transport_second_moment v u hvm hum hu hQI
  dsimp only at hsecond
  have hmean := integral_mono hQI (hprod.1.const_mul 60000) hQbound
  rw [integral_const_mul] at hmean
  have hsecondBound := hsecond.2.trans (mul_le_mul_of_nonneg_left
    (hmean.trans (mul_le_mul_of_nonneg_left hprod.2 (by norm_num : 0≤(60000:ℝ)))) (by norm_num : 0≤(12:ℝ)))
  have huRm : Measurable uR := by
    change Measurable (fun w=>shiftedVertexField u w)
    simp only [shiftedVertexField,shiftVertexSet,Finset.sum_filter]
    refine Finset.measurable_sum _ fun x _=>?_
    have hset : MeasurableSet {w : ShiftedEnvironment dfix R | cellResidue R x=w.2} := by
      simpa only [Set.preimage,Set.mem_singleton_iff,eq_comm] using
        (measurableSet_singleton (cellResidue R x)).preimage measurable_snd
    exact Measurable.ite hset (measurable_const.mul ((hum x).comp ((measurable_translate (-x)).comp measurable_fst))) measurable_const
  change MemLp uR 2 ν ∧ MemLp a 2 ν ∧ _ ∧ _
  refine ⟨(memLp_two_iff_integrable_sq huRm.aestronglyMeasurable).mpr hfirst.1,hsecond.1,?_ ,?_⟩
  · exact hfirstBound.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [show 0≤720000*B^4*H^2 by positivity] : 7*C₁≤C)
      (add_nonneg zero_le_one (mul_nonneg hS₀.le (dyadicDefect_nonneg _ _ _))))
  · refine hsecondBound.trans ?_
    dsimp [C]
    have h : 0≤7*C₁*S^4 := by positivity
    nlinarith only [h]

end OrientedLines

