module

public import OrientedLines.Model.LocalRestrictionMoments
public import OrientedLines.Model.ConditionalApproximation

/-! # Stationary finite-line approximation in Proposition 5.2 -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

/-- A conditional approximation estimate from the actual restricted cell fields. -/
theorem stationary_conditional_of_cell {R : ℕ} [NeZero R] {D : ℝ} (hD : (R:ℝ)≤D)
    (m : StreamMultipliers dfix (2*Real.pi))
    (B : (Site 3→Axis→Axis→ℝ)→Site 3→Axis→ℝ)
    (hB : ∀ (Ω : Type) (ms : MeasurableSpace Ω) (κ : Ω→Site 3→Axis→Axis→ℝ),
      (∀ x i j, Measurable[ms] fun ω=>κ ω x i j)→∀ x i, Measurable[ms] fun ω=>B (κ ω) x i)
    (ha : MemLp (fun ω=>‖(Box.originCube R).weightedEdgeRestrict
      (B (multiplierPlaquette m ω))‖) 2 (environmentLaw dfix))
    (h : MemLp (fun ω=>‖(Box.originCube R).weightedEdgeRestrict
      (B (restrictedPlaquette m (Box.originCube R) D ω)-B (multiplierPlaquette m ω))‖) 2 (environmentLaw dfix)) :
    let a := shiftedVertexDensity (R:=R) (fun ω=>B (multiplierPlaquette m ω))
    let ν := shiftedEnvironmentLaw R dfix
    let s := finiteLineSigma dfix R D
    lpNorm (a-ν[a | s]) 1 ν≤2*Real.sqrt 3*lpNorm (fun ω=>‖(Box.originCube R).weightedEdgeRestrict
      (B (restrictedPlaquette m (Box.originCube R) D ω)-B (multiplierPlaquette m ω))‖) 2 (environmentLaw dfix) ∧
    MemLp ν[a | s] 2 ν ∧
    (∫ w,(ν[a | s] w)^2 ∂ν)≤3*lpNorm (fun ω=>‖(Box.originCube R).weightedEdgeRestrict
      (B (multiplierPlaquette m ω))‖) 2 (environmentLaw dfix)^2 := by
  dsimp only
  let U := Box.originCube R
  let a := fun ω=>B (multiplierPlaquette m ω)
  let b := fun ω=>B (restrictedPlaquette m U D ω)
  let A := shiftedVertexDensity (R:=R) a
  let F := shiftedVertexDensity (R:=R) b
  let ν := shiftedEnvironmentLaw R dfix
  have ham := hB _ inferInstance _ (measurable_multiplierPlaquette m)
  have hbm := hB _ inferInstance _ (measurable_restrictedPlaquette m U D)
  have hA := shifted_vertex_second_moment a ham ha
  have hF := measurable_shiftedVertexDensity_finiteLines hD B hB m
  have hDiff := lpNorm_shiftedVertexDensity_sub b a hbm ham h
  have he : A-F=-(F-A) := by abel
  have hD' : MemLp (A-F) 2 ν := by rw [he]; exact hDiff.1.neg
  have hbound := finiteLine_conditional_bound D hA.1 hF hD'
  have hlp : lpNorm (A-F) 2 ν=lpNorm (F-A) 2 ν := by rw [he,lpNorm_neg]
  dsimp only at hbound
  change lpNorm (A-ν[A | finiteLineSigma dfix R D]) 1 ν≤2*lpNorm (A-F) 2 ν ∧
    MemLp ν[A | finiteLineSigma dfix R D] 2 ν ∧ lpNorm ν[A | finiteLineSigma dfix R D] 2 ν≤lpNorm A 2 ν at hbound
  rw [hlp] at hbound
  refine ⟨hbound.1.trans ((mul_le_mul_of_nonneg_left hDiff.2 (by norm_num)).trans_eq (by ring)),
    hbound.2.1,?_⟩
  have h1 := lpNorm_pow_eq_integral_even (n:=2) (by decide) (by decide) hbound.2.1.aestronglyMeasurable
  have h2 := lpNorm_pow_eq_integral_even (n:=2) (by decide) (by decide) hA.1.aestronglyMeasurable
  have h3 := lpNorm_pow_eq_integral_even (n:=2) (by decide) (by decide) ha.aestronglyMeasurable
  simp only [Nat.cast_ofNat] at h1 h2 h3
  rw [← h1]
  exact (pow_le_pow_left₀ lpNorm_nonneg hbound.2.2 2).trans (by rw [h2,h3]; exact hA.2)

/-- The canonical diffusivity diverges by the lower scale bound. -/
theorem tendsto_dyadicDiffusivity_atTop (hd : dfix=2∨dfix=3) :
    Tendsto (fun l : ℕ=>dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l) atTop atTop := by
  obtain ⟨C,hC,h⟩ := exists_corrector_scale_range hd
  have hlog := Real.tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  refine tendsto_atTop.2 fun B=>?_
  filter_upwards [h,tendsto_atTop.1 hlog (C*(max B 1)^2)] with l hl hL
  let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  have hr : 1+Real.log ((2:ℝ)^l)≤C*S^2 := by
    by_cases h2 : dfix=2
    · rw [if_pos h2] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left
        (by rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hS (by norm_num)) hC.le)
    · rwa [if_neg h2] at hl
  change B≤S
  change C*(max B 1)^2≤Real.log ((2:ℝ)^l) at hL
  have hh : (max B 1)^2≤S^2 := (le_of_mul_le_mul_left (by linarith only [hL,hr]) hC)
  exact (le_max_left B 1).trans ((sq_le_sq₀ (zero_le_one.trans (le_max_right B 1)) (zero_le_one.trans hS)).mp hh)

/-- A sufficiently large fixed exponent in the radius absorbs every required
negative power of the diffusivity. -/
theorem restriction_radius_absorption {C S R N : ℝ}
    (hC : 0≤C) (hS : max 2 C≤S) (hR : 0<R) (hN : 0<N) :
    let D := R*S^(2*(12+N))
    4*R≤D ∧ C*S^11*Real.sqrt (R/D)≤S^(-N) := by
  dsimp only
  have hS2 : 2≤S := (le_max_left _ _).trans hS
  have hS0 : 0<S := by linarith
  have hC' : C≤S := (le_max_right _ _).trans hS
  have hpow : 4≤S^(2*(12+N)) := by
    calc
      _ ≤ S^2 := by nlinarith
      _ = S^(2:ℝ) := (Real.rpow_two _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  refine ⟨by nlinarith only [mul_le_mul_of_nonneg_left hpow hR.le],?_⟩
  rw [div_mul_eq_div_div,div_self hR.ne',one_div,← Real.rpow_neg hS0.le,
    Real.sqrt_eq_rpow,← Real.rpow_mul hS0.le,
    show -(2*(12+N))*(1/2:ℝ)=-(12+N) by ring]
  calc
    _ ≤ S*S^11*S^(-(12+N)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (by positivity)) (Real.rpow_nonneg hS0.le _)
    _ = S^(-N) := by
      rw [show S*S^11=S^12 by ring,← Real.rpow_natCast S 12,← Real.rpow_add hS0]
      congr 1
      push_cast
      ring

/-- Quantitative finite-line approximation for the actual stationary bulk
in both decompositions. -/
theorem exists_stationary_dyadic_restriction (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R]; positivity⟩
      let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let m := dyadicMultipliers (S:=S) dfix (dyadicDiffusivity_pos _ _ _) zero_lt_one l
      let U := dyadicBox l
      let hU := dyadicBox_pos l
      let ν := shiftedEnvironmentLaw R dfix
      ∀ (D : ℝ), 4*(2:ℝ)^l≤D →
      let b := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectBulk hU (multiplierPlaquette m ω) (lineWeights dfix S 1))
      let s := finiteLineSigma dfix R D
      (lpNorm (b-ν[b | s]) 1 ν≤C*S^11*Real.sqrt ((2:ℝ)^l/D) ∧
        (∫ w,(ν[b | s] w)^2 ∂ν)≤C*S^6) ∧
      ∀ p q, CorrectorDatum dfix S p q →
        let b := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumBulk hU (multiplierPlaquette m ω) (p,q))
        lpNorm (b-ν[b | s]) 1 ν≤C*S^11*Real.sqrt ((2:ℝ)^l/D) ∧
          (∫ w,(ν[b | s] w)^2 ∂ν)≤C*S^6 := by
  obtain ⟨A,hA,hAcell⟩ := exists_local_corrector_moments hd
  obtain ⟨B,hB,hBcell⟩ := exists_local_defect_moments hd
  obtain ⟨C,hC,hCcell⟩ := exists_local_restriction_moments hd
  obtain ⟨E,hE,hEcell⟩ := exists_local_defect_restriction_moments hd
  let K := 3*A^2+3*B^2+2*Real.sqrt 3*(C+E)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  filter_upwards [hAcell,hBcell,hCcell,hEcell] with l ha hb hc he
  dsimp only
  intro D hD
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R]; positivity⟩
  let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<S) zero_lt_one l
  let U := dyadicBox l
  let hU := dyadicBox_pos l
  let ν := shiftedEnvironmentLaw R dfix
  have hS0 : 0≤S := (zero_lt_one.trans_le (dyadicDiffusivity_ge _ _ _ : 1≤S)).le
  have hs (i : Axis) : U.size i=2^l := rfl
  have hD' : (R:ℝ)≤D := by dsimp [R]; push_cast; linarith [show 0<(2:ℝ)^l by positivity]
  let T := fun κ=>U.localDefectBulk hU κ (lineWeights dfix S 1)
  have htm (Ω : Type) (ms : MeasurableSpace Ω) (κ : Ω→Site 3→Axis→Axis→ℝ)
      (hm : ∀ x i j,Measurable[ms] fun ω=>κ ω x i j) (x : Site 3) (i : Axis) :
      Measurable[ms] fun ω=>T (κ ω) x i :=
    @Box.measurable_localDefectBulk U Ω ms hU κ hm (lineWeights dfix S 1) x i
  have h1 := hb U hs hU
  have h2 := he U hs hU D hD
  have ht := stationary_conditional_of_cell hD' m T htm h1.1.1 h2.1
  refine ⟨⟨ht.1.trans ?_,ht.2.2.trans ?_⟩,?_⟩
  · refine (mul_le_mul_of_nonneg_left h2.2 (by positivity : 0≤2*Real.sqrt 3)).trans ?_
    change 2*Real.sqrt 3*(E*S^11*Real.sqrt ((2:ℝ)^l/D))≤K*S^11*Real.sqrt ((2:ℝ)^l/D)
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith [Real.sqrt_nonneg 3]) (pow_nonneg hS0 11)) (Real.sqrt_nonneg _)
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg h1.1.2 2) (by norm_num)).trans ?_
    change 3*(B*S^3)^2≤K*S^6
    calc _ = (3*B^2)*S^6 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith [Real.sqrt_nonneg 3]) (by positivity)
  · intro p q hp
    let F := fun κ=>U.localDatumBulk hU κ (p,q)
    have hfm (Ω : Type) (ms : MeasurableSpace Ω) (κ : Ω→Site 3→Axis→Axis→ℝ)
        (hm : ∀ x i j,Measurable[ms] fun ω=>κ ω x i j) (x : Site 3) (i : Axis) :
        Measurable[ms] fun ω=>F (κ ω) x i :=
      @Box.measurable_localDatumBulk 3 U Ω ms hU κ hm (p,q) x i
    have h1 := ha U hs hU p q hp
    have h2 := hc U hs hU D hD p q hp
    have ht := stationary_conditional_of_cell hD' m F hfm h1.1.1 h2.2.1
    refine ⟨ht.1.trans ?_,ht.2.2.trans ?_⟩
    · refine (mul_le_mul_of_nonneg_left h2.2.2 (by positivity : 0≤2*Real.sqrt 3)).trans ?_
      change 2*Real.sqrt 3*(C*S^11*Real.sqrt ((2:ℝ)^l/D))≤K*S^11*Real.sqrt ((2:ℝ)^l/D)
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith [Real.sqrt_nonneg 3]) (pow_nonneg hS0 11)) (Real.sqrt_nonneg _)
    · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg h1.1.2 2) (by norm_num)).trans ?_
      change 3*(A*S^3)^2≤K*S^6
      calc _ = (3*A^2)*S^6 := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith [Real.sqrt_nonneg 3]) (by positivity)

/-- Proposition 5.2, finite-orientation approximation with any prescribed
negative power. Both stationary bulk functions are the ones in the exact
energy and defect decompositions. -/
theorem exists_stationary_dyadic_conditional (hd : dfix=2∨dfix=3) (N : ℝ) (hN : 0<N) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R]; positivity⟩
      let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let m := dyadicMultipliers (S:=S) dfix (dyadicDiffusivity_pos _ _ _) zero_lt_one l
      let U := dyadicBox l
      let hU := dyadicBox_pos l
      let D := (2:ℝ)^l*S^(2*(12+N))
      let ν := shiftedEnvironmentLaw R dfix
      let s := finiteLineSigma dfix R D
      let b := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectBulk hU (multiplierPlaquette m ω) (lineWeights dfix S 1))
      (lpNorm (b-ν[b | s]) 1 ν≤S^(-N) ∧ (∫ w,(ν[b | s] w)^2 ∂ν)≤C*S^6) ∧
      ∀ p q, CorrectorDatum dfix S p q →
        let b := shiftedVertexDensity (R:=R) (fun ω=>U.localDatumBulk hU (multiplierPlaquette m ω) (p,q))
        lpNorm (b-ν[b | s]) 1 ν≤S^(-N) ∧ (∫ w,(ν[b | s] w)^2 ∂ν)≤C*S^6 := by
  obtain ⟨C,hC,h⟩ := exists_stationary_dyadic_restriction hd
  refine ⟨C,hC,?_⟩
  filter_upwards [h,tendsto_atTop.1 (tendsto_dyadicDiffusivity_atTop hd) (max 2 C)] with l hl hS
  dsimp only
  let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let D := (2:ℝ)^l*S^(2*(12+N))
  have hD := restriction_radius_absorption hC.le hS (show 0<(2:ℝ)^l by positivity) hN
  have hh := hl D hD.1
  exact ⟨⟨hh.1.1.trans hD.2,hh.1.2⟩,fun p q hp=>⟨(hh.2 p q hp).1.trans hD.2,(hh.2 p q hp).2⟩⟩

end OrientedLines
