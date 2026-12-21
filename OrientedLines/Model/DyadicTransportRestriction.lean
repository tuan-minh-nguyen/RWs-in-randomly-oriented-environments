module

public import OrientedLines.Model.DyadicTransportMoments
public import OrientedLines.Model.TransportFiniteLines
public import OrientedLines.Model.CellTransportRestriction
public import OrientedLines.Model.PotentialRestriction

/-! # Finite-orientation approximation for Proposition 5.3 -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}
open scoped Topology

/-- The conditional approximation of the actual stationary transport density,
with its polynomial dependence on the effective coefficient. -/
theorem exists_dyadic_transport_restriction (hd : dfix=2∨dfix=3) :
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
      let ν := shiftedEnvironmentLaw R dfix
      ∀ D : ℝ,4*(2:ℝ)^l≤D → ∀ i : Axis,i.val<dfix →
        let P : Datum 3 := (Pi.single i 1,S • Pi.single i 1)
        let a := shiftedTransportDensity (cutoffLowDrift σ K) (shiftedCorrector (R:=R) κ P)
        let s := finiteLineSigma dfix R D
        lpNorm (a-ν[a | s]) 1 ν≤C*S^16*Real.sqrt ((2:ℝ)^l/D) ∧
          (∫ w,(ν[a | s] w)^2 ∂ν)≤C*S^4 := by
  obtain ⟨C₀,hC₀,hrange⟩ := exists_corrector_scale_range hd
  obtain ⟨C₁,hC₁,hpot⟩ := exists_dyadic_potential_restriction hd
  obtain ⟨B,hB,herr⟩ := exists_lowDrift_error_moment
  obtain ⟨A,hA,hfact⟩ := exists_local_corrector_factor_moments hd
  obtain ⟨J,hJ,hcm⟩ := exists_dyadic_transport_moments hd
  let A₀ := 3*Real.exp 2*Real.sqrt 8*Real.exp 3
  let B₀ := B*Real.sqrt (6+C₀)
  let H := 2*(B₀*A+(A₀+B₀)*C₁)
  let C := 4*H*(4*A₀*A+H)+J
  have hA₀ : 0<A₀ := by dsimp [A₀];positivity
  have hB₀ : 0<B₀ := by dsimp [B₀];positivity
  have hH : 0<H := by dsimp [H];positivity
  refine ⟨C,by dsimp [C];positivity,?_⟩
  filter_upwards [hrange,hpot,hfact,hcm,eventually_dyadic_low_drift_max hd,eventually_ge_atTop (1:ℕ)] with l hr hp hf hm hl hll
  dsimp only at hp hf hm hl ⊢
  let R : ℕ := 2^l
  let R' := (2:ℝ)^l
  have hR : 0<R := by dsimp [R];positivity
  have hR2 : 2≤R := by dsimp [R]; exact le_self_pow₀ (by decide) (by omega)
  letI : NeZero R := ⟨hR.ne'⟩
  have hR' : (R:ℝ)=R' := by simp [R,R']
  have hR'0 : 0<R' := by positivity
  have hR'1 : 1≤R' := one_le_pow₀ (by norm_num)
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>hR
  let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  have hS₀ := zero_lt_one.trans_le hS
  let σ := lineStreamDiagonal dfix S 1
  let hσ := lineStreamDiagonal_pos (dfix:=dfix) hS₀ zero_lt_one
  let K := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr hR'0)
  let m := dyadicMultipliers dfix hS₀ zero_lt_one l
  let κ := multiplierPlaquette m
  let ν := shiftedEnvironmentLaw R dfix
  let μ := environmentLaw dfix
  intro D hD i hi
  let P : Datum 3 := (Pi.single i 1,S • Pi.single i 1)
  let κ' := restrictedPlaquette m U D
  let u := fun ω=>(U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ ω) P : Site 3→ℝ)
  let u' := fun ω=>(U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ' ω) P : Site 3→ℝ)
  let v := cutoffLowDrift σ K
  let v' := restrictedLowDrift U D K
  let M := cellScaledLowDriftMax U R' σ K
  let Z := fun ω=>R'*cellLowDriftErrorMax U D σ K ω
  let N := fun ω=>‖U.weightedVertexRestrict (u ω)‖/R'
  let G := fun ω=>‖U.weightedVertexRestrict (u ω-u' ω)‖/R'
  let t := Real.sqrt (R'/D)
  let c := cellTransportCurrent v u
  let c' := fun ω x j=>-v' ω x j*edgeAvg (u' ω) x j
  let a := shiftedTransportDensity v (shiftedVertexField (R:=R) u)
  let b := fun w=>2*shiftedVertexDensity (R:=R) (fun ω x j=>c' ω x j^2) w
  have hD0 : 0<D := by linarith
  have hD' : (R:ℝ)≤D := by rw [hR'];linarith
  have ht : 0≤t := Real.sqrt_nonneg _
  have ht1 : t≤1 := by
    rw [show t=Real.sqrt (R'/D) from rfl,←Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one hD0).mpr (by linarith))
  have hP : CorrectorDatum dfix S P.1 P.2 := by
    left
    refine ⟨?_,?_,rfl⟩
    · change (∑ j : Axis, ((Pi.single i (1:ℝ) : Axis→ℝ) j)^2)≤4
      rw [Finset.sum_eq_single i] <;> simp [Pi.single_apply]
    · intro j hj
      have hji : j≠i := by intro e;subst j;omega
      simp [P,Pi.single_apply,hji]
  have hum := U.measurable_minimisingPotential_apply hU (fun _ _=>zero_lt_one) (measurable_multiplierPlaquette m) P
  have hum' := U.measurable_minimisingPotential_apply hU (fun _ _=>zero_lt_one) (measurable_restrictedPlaquette m U D) P
  have hu (ω) : u ω∈U.zeroBoundary := (U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ ω) P).property
  have hvm (j : Axis) : Measurable fun ω=>v ω j := by
    by_cases hj : j.val<dfix
    · simp only [v,cutoffLowDrift,dif_pos hj]
      exact (Lp.stronglyMeasurable _).measurable
    · simp only [v,cutoffLowDrift,dif_neg hj]
      exact measurable_const
  have hvm' := measurable_restrictedLowDrift U D K
  have hM0 (ω) : 0≤M ω := cellScaledLowDriftMax_nonneg U R' σ K ω
  have hZ0 (ω) : 0≤Z ω := mul_nonneg hR'0.le (cellLowDriftErrorMax_nonneg U D σ K ω)
  have hMmax (ω x) (hx : x∈U.vertices) (j) : |v (translate x ω) j|≤M ω/R' := by
    have hh := abs_scaled_low_drift_le_max U R' σ K ω x hx j
    rw [abs_mul,abs_of_pos hR'0] at hh
    exact (le_div_iff₀ hR'0).mpr (by simpa only [mul_comm] using hh)
  have hZmax (ω x) (hx : x∈U.vertices) (j) : |v (translate x ω) j-v' ω x j|≤Z ω/R' := by
    have hh := abs_lowDrift_error_le_max U D σ K ω x hx j
    exact (le_div_iff₀ hR'0).mpr (by dsimp [Z];nlinarith only [mul_le_mul_of_nonneg_right hh hR'0.le])
  have hMm : MemLp M 4 μ ∧ lpNorm M 4 μ≤A₀ := by
    simpa only [ENNReal.ofReal_ofNat,show (2:ℝ)*4=8 by norm_num,A₀] using hl.2.1 4 (by norm_num)
  have hlog : 1+Real.log R'≤C₀*S^2 := by
    by_cases h2 : dfix=2
    · rw [if_pos h2] at hr
      exact hr.trans (mul_le_mul_of_nonneg_left (by rw [←Real.rpow_two];exact Real.rpow_le_rpow_of_exponent_le hS (by norm_num)) hC₀.le)
    · rwa [if_neg h2] at hr
  have hZraw := herr U R hR2 (fun _=>rfl) σ hσ D (by rwa [hR']) 4 (by decide) (by positivity)
  dsimp only at hZraw
  have hZraw' : MemLp (cellLowDriftErrorMax U D σ K) 4 μ ∧
      lpNorm (cellLowDriftErrorMax U D σ K) 4 μ≤B*Real.sqrt ((4+Real.log (2+R'))/(R'*D)) := by
    simpa only [hR',one_div,Nat.cast_ofNat] using hZraw
  have hlog' : 4+Real.log (2+R')≤(6+C₀)*S^2 := by
    have hR2' : (2:ℝ)≤R' := by rw [←hR'];exact_mod_cast hR2
    have hh := Real.log_le_log (show 0<2+R' by positivity) (show 2+R'≤2*R' by linarith)
    rw [Real.log_mul (by norm_num) hR'0.ne'] at hh
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    nlinarith only [hh,hlog2,hlog,show 1≤S^2 by nlinarith]
  have hZm : MemLp Z 4 μ ∧ lpNorm Z 4 μ≤B₀*S*t := by
    refine ⟨hZraw'.1.const_mul _,?_⟩
    rw [show Z=R' • cellLowDriftErrorMax U D σ K from rfl,lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos hR'0]
    refine (mul_le_mul_of_nonneg_left hZraw'.2 hR'0.le).trans ?_
    calc
      _ ≤ R'*(B*Real.sqrt (((6+C₀)*S^2)/(R'*D))) := by gcongr
      _ = B₀*S*t := by
        rw [show ((6+C₀)*S^2)/(R'*D)=(6+C₀)*S^2*(R'/D)/(R'^2) by field_simp <;> ring,
          Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
          Real.sqrt_sq hS₀.le,Real.sqrt_sq hR'0.le]
        dsimp [B₀,t]
        field_simp
  let Q := fun ω=>U.correctorMaximum hU (κ ω) P
  have hQ8 := (hf U (fun _=>rfl) hU P.1 P.2 hP).1
  have hQ4 : MemLp Q 4 μ ∧ lpNorm Q 4 μ≤A*R'*S^2 := by
    refine ⟨hQ8.1.mono_exponent (by norm_num),?_⟩
    rw [← toReal_eLpNorm hQ8.1.aestronglyMeasurable]
    exact (ENNReal.toReal_mono hQ8.1.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (4:ℝ≥0∞)≤8) hQ8.1.aestronglyMeasurable)).trans
      ((toReal_eLpNorm hQ8.1.aestronglyMeasurable).trans_le hQ8.2)
  have hNmax (ω) : ‖N ω‖≤Q ω/R' := by
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hR'0.le)]
    apply div_le_div_of_nonneg_right _ hR'0.le
    apply (sq_le_sq₀ (norm_nonneg _) (U.correctorMaximum_nonneg hU (κ ω) P)).mp
    rw [U.norm_sq_weightedVertexRestrict]
    exact U.inner_self_le_of_abs_le (fun _=>hR) (fun x hx=>
      (le_add_of_nonneg_right (abs_nonneg _)).trans (U.abs_potentials_le_correctorMaximum hU (κ ω) P hx))
  have hNm : MemLp N 4 μ ∧ lpNorm N 4 μ≤A*S^2 := by
    have hNm' : Measurable N := (U.measurable_weightedVertexNorm hum).div_const R'
    have hh := lpNorm_mono_ae_real hNm'.aestronglyMeasurable
      (hQ4.1.const_mul R'⁻¹) (Eventually.of_forall fun ω=>
        (hNmax ω).trans_eq (by rw [div_eq_mul_inv,mul_comm]))
    refine ⟨hh.1,hh.2.trans ?_⟩
    rw [show (fun ω=>R'⁻¹*Q ω)=R'⁻¹ • Q from rfl,lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR'0)]
    exact (mul_le_mul_of_nonneg_left hQ4.2 (by positivity)).trans_eq (by field_simp <;> ring)
  have hGm : MemLp G 4 μ ∧ lpNorm G 4 μ≤C₁*S^7*t := by
    have hh := hp U (fun _=>rfl) hU D hD P.1 P.2 hP
    have he : (fun ω=>‖U.weightedVertexRestrict (u' ω-u ω)‖/R')=G := by
      funext ω
      dsimp [G]
      rw [map_sub,map_sub,norm_sub_rev]
    rw [he] at hh
    exact hh
  have hcur := cell_transport_restriction_moments U (fun _=>hR) R' hR'0
    (fun ω x j=>v (translate x ω) j) v' u u'
    (fun x j=>(hvm j).comp (measurable_translate x)) hvm' hum hum'
    M Z hM0 hZ0 hMmax hZmax hMm hZm hNm hGm
  dsimp only at hcur
  have hpoly : 2*(B₀*S*t*(A*S^2)+(A₀+B₀*S*t)*(C₁*S^7*t))≤H*S^8*t := by
    dsimp [H]
    have hs3 : S^3≤S^8 := pow_le_pow_right₀ hS (by decide)
    have hs7 : S^7≤S^8 := pow_le_pow_right₀ hS (by decide)
    calc
      _ = 2*(B₀*A*S^3*t + (A₀+B₀*S*t)*C₁*S^7*t) := by ring
      _ ≤ 2*(B₀*A*S^8*t + (A₀+B₀*S)*C₁*S^7*t) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs3 (by positivity)) ht
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (add_le_add le_rfl
              (mul_le_of_le_one_right (by positivity : 0≤B₀*S) ht1)) hC₁.le) (by positivity)) ht
      _ ≤ 2*(B₀*A*S^8*t + ((A₀+B₀)*S)*C₁*S^7*t) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_right _ ht
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hC₁.le
        nlinarith only [mul_nonneg hA₀.le (sub_nonneg.mpr hS)]
      _ = _ := by ring
  have hcurD : lpNorm (fun ω=>‖U.weightedEdgeRestrict (c ω-c' ω)‖) 2 μ≤H*S^8*t :=
    hcur.1.2.trans hpoly
  have hcurS : lpNorm (fun ω=>‖U.weightedEdgeRestrict (c ω+c' ω)‖) 2 μ≤(4*A₀*A+H)*S^8 := by
    refine hcur.2.2.trans (add_le_add le_rfl hpoly |>.trans ?_)
    calc
      _ ≤ 4*A₀*(A*S^8)+H*S^8*1 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hS (by decide : (2:ℕ)≤8)) (by positivity)) (by positivity)
        · exact mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ = _ := by ring
  have hdiff := lpNorm_shiftedSquaredDensity_sub_le c c'
    (fun x j=>((hvm j).comp (measurable_translate x)).neg.mul (Box.measurable_edgeAvg_family hum x j))
    (fun x j=>(hvm' x j).neg.mul (Box.measurable_edgeAvg_family hum' x j)) hcur.1.1 hcur.2.1
  dsimp only at hdiff
  have hae : a-b=(2:ℝ) • (shiftedVertexDensity (R:=R) (fun ω x j=>c ω x j^2)-
      shiftedVertexDensity (R:=R) (fun ω x j=>c' ω x j^2)) := by
    funext w; simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,b,a,shiftedTransportDensity_eq v u hu];ring
  have hb := measurable_restrictedTransportDensity_finiteLines hD' hU m K P
  have hlocal := hm i hi
  have hcond := finiteLine_conditional_bound_one D (show MemLp a 2 ν from hlocal.2.1) hb
    (show MemLp (a-b) 1 ν from by rw [hae];exact hdiff.1.const_smul 2)
  refine ⟨hcond.1.trans ?_,?_⟩
  · rw [hae,lpNorm_const_smul,coe_nnnorm,show ‖(2:ℝ)‖=2 by norm_num]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff.2 (by norm_num)) (by norm_num)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul hcurD hcurS lpNorm_nonneg (by positivity)) (by norm_num)) (by norm_num)).trans ?_
    calc
      _ = 4*H*(4*A₀*A+H)*S^16*t := by ring
      _ ≤ C*S^16*t := by gcongr; dsimp [C]; linarith
  · have h1 := lpNorm_pow_eq_integral_even (n:=2) (by decide) (by decide) hcond.2.1.aestronglyMeasurable
    have ha2 : MemLp a 2 ν := hlocal.2.1
    have h2 := lpNorm_pow_eq_integral_even (n:=2) (by decide) (by decide) ha2.aestronglyMeasurable
    simp only [Nat.cast_ofNat] at h1 h2
    change (∫ w,(ν[a | finiteLineSigma dfix R D] w)^2 ∂ν)≤C*S^4
    rw [←h1]
    refine (pow_le_pow_left₀ lpNorm_nonneg hcond.2.2 2).trans ?_
    rw [h2]
    refine hlocal.2.2.2.trans ?_
    exact mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith only [show 0≤4*H*(4*A₀*A+H) by positivity]) (by positivity)

/-- For any prescribed negative power, the conditional expectation on the
finite collection of orientations gives the approximation in Proposition 5.3. -/
theorem exists_dyadic_transport_conditional (hd : dfix=2∨dfix=3) (N : ℝ) (hN : 0<N) :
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
      let ν := shiftedEnvironmentLaw R dfix
      let D := (2:ℝ)^l*S^(2*(17+N))
      ∀ i : Axis,i.val<dfix →
        let P : Datum 3 := (Pi.single i 1,S • Pi.single i 1)
        let a := shiftedTransportDensity (cutoffLowDrift σ K) (shiftedCorrector (R:=R) κ P)
        let s := finiteLineSigma dfix R D
        lpNorm (a-ν[a | s]) 1 ν≤S^(-N) ∧ (∫ w,(ν[a | s] w)^2 ∂ν)≤C*S^6 := by
  obtain ⟨C,hC,h⟩ := exists_dyadic_transport_restriction hd
  refine ⟨C,hC,?_⟩
  filter_upwards [h,tendsto_atTop.1 (tendsto_dyadicDiffusivity_atTop hd) (max 2 C)] with l hl hS
  dsimp only
  let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let R := (2:ℝ)^l
  let D := R*S^(2*(17+N))
  have hS1 : 1≤S := dyadicDiffusivity_ge _ _ _
  have hs0 : 0<S := zero_lt_one.trans_le hS1
  have hD := restriction_radius_absorption hC.le hS (show 0<R by positivity) (show 0<N+5 by linarith)
  dsimp only at hD
  have he : 2*(12+(N+5))=2*(17+N) := by ring
  rw [he] at hD
  have hbound : C*S^16*Real.sqrt (R/D)≤S^(-N) := by
    calc
      _ = S^5*(C*S^11*Real.sqrt (R/D)) := by ring
      _ ≤ S^5*S^(-(N+5)) := mul_le_mul_of_nonneg_left hD.2 (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast S 5,← Real.rpow_add hs0]
        congr 1; push_cast; ring
  intro i hi
  have hh := hl D hD.1 i hi
  exact ⟨hh.1.trans hbound,hh.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hS1 (by decide)) hC.le)⟩

end OrientedLines
