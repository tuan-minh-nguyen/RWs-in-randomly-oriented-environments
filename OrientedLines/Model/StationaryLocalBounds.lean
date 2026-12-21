module

public import OrientedLines.Model.StationaryLocalEnergy

/-! # Stationary energy and defect bounds in Proposition 5.2 -/

@[expose] public section
open MeasureTheory Finset Filter
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

variable {dfix R : ℕ} [NeZero R]

/-- The cell estimates imply exactly the two stationary estimates in the
local energy decomposition. -/
theorem stationary_local_bounds
    (b J : Environment dfix→Site 3→Axis→ℝ) {A B : ℝ}
    (hb : ∀ x i,Measurable fun ω=>b ω x i) (hJ : ∀ x i,Measurable fun ω=>J ω x i)
    (hbm : MemLp (fun ω=>‖(Box.originCube R).weightedEdgeRestrict (b ω)‖) 2 (environmentLaw dfix))
    (hJm : MemLp (fun ω=>‖(Box.originCube R).weightedEdgeRestrict (J ω)‖) 2 (environmentLaw dfix))
    (hbn : lpNorm (fun ω=>‖(Box.originCube R).weightedEdgeRestrict (b ω)‖) 2 (environmentLaw dfix)≤A)
    (hJn : lpNorm (fun ω=>‖(Box.originCube R).weightedEdgeRestrict (J ω)‖) 2 (environmentLaw dfix)≤B) :
    let μ := shiftedEnvironmentLaw R dfix
    MemLp (shiftedVertexDensity (R:=R) b) 2 μ ∧
      (∀ i : Axis,MemLp (fun w : ShiftedEnvironment dfix R=>shiftedEdgeField J w i) 2 μ) ∧
      (∫ w,shiftedVertexDensity (R:=R) b w^2 ∂μ)≤3*A^2 ∧
      (∫ w : ShiftedEnvironment dfix R,∑ i : Axis,shiftedEdgeField J w i^2 ∂μ)≤B^2 := by
  dsimp only
  have hb' := shifted_vertex_second_moment b hb hbm
  have hJ' := shifted_current_second_moment J hJ hJm
  have h1 := lpNorm_pow_eq_integral_even (n:=2) (by decide) (by decide) hbm.aestronglyMeasurable
  have h2 := lpNorm_pow_eq_integral_even (n:=2) (by decide) (by decide) hJm.aestronglyMeasurable
  simp only [Nat.cast_ofNat] at h1 h2
  rw [← h1] at hb'
  rw [← h2] at hJ'
  exact ⟨hb'.1,hJ'.1,hb'.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ lpNorm_nonneg hbn 2) (by norm_num)),
    hJ'.2.trans (pow_le_pow_left₀ lpNorm_nonneg hJn 2)⟩

omit [NeZero R] in
private theorem memLp_norm_sum_of_memLp_norm {I Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset I)
    (U : Box 3) (f : I→Ω→Site 3→Axis→ℝ) {B : ℝ}
    (hf : ∀ i x j,Measurable fun ω=>f i ω x j)
    (hm : ∀ i∈s, MemLp (fun ω=>‖U.weightedEdgeRestrict (f i ω)‖) 2 μ ∧
      lpNorm (fun ω=>‖U.weightedEdgeRestrict (f i ω)‖) 2 μ≤B) :
    MemLp (fun ω=>‖U.weightedEdgeRestrict (∑ i∈s,f i ω)‖) 2 μ ∧
      lpNorm (fun ω=>‖U.weightedEdgeRestrict (∑ i∈s,f i ω)‖) 2 μ≤s.card*B := by
  let g := fun i ω=>‖U.weightedEdgeRestrict (f i ω)‖
  have hg : MemLp (fun ω=>∑ i∈s,g i ω) 2 μ := memLp_finsetSum _ fun i hi=>(hm i hi).1
  have hmF (x : Site 3) (j : Axis) : Measurable fun ω=>(∑ i∈s,f i ω) x j := by
    simp only [Finset.sum_apply]
    exact Finset.measurable_sum _ fun i _=>hf i x j
  have h := lpNorm_mono_ae_real
    (U.measurable_weightedEdgeNorm hmF).aestronglyMeasurable hg
    (Eventually.of_forall fun ω=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),map_sum]
      exact norm_sum_le _ _)
  refine ⟨h.1,h.2.trans ?_⟩
  have hh := lpNorm_sum_le (s:=s) (f:=g) (fun i hi=>(hm i hi).1) (by norm_num)
  have heq : (fun ω=>∑ i∈s,g i ω) = ∑ i∈s,g i := by funext ω; simp only [Finset.sum_apply]
  rw [heq]
  refine hh.trans ?_
  change (∑ i∈s,lpNorm (g i) 2 μ)≤s.card*B
  calc
    _ ≤ ∑ i∈s,B := Finset.sum_le_sum fun i hi=>(hm i hi).2
    _ = _ := by simp

omit [NeZero R] in
theorem exists_local_defect_moments (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
      let m := dyadicMultipliers (S:=S) dfix (dyadicDiffusivity_pos _ _ _) (by norm_num : (0:ℝ)<1) l
      ∀ (U : Box 3) (_hs : ∀ i,U.size i=2^l) (hU : 0<U.volume),
        let b := fun ω=>‖U.weightedEdgeRestrict (U.localDefectBulk hU (multiplierPlaquette m ω) (lineWeights dfix S 1))‖
        let J := fun ω=>‖U.weightedEdgeRestrict (U.localDefectCurrent hU (multiplierPlaquette m ω) (lineWeights dfix S 1))‖
        let μ := environmentLaw dfix
        (MemLp b 2 μ ∧ lpNorm b 2 μ≤C*S^3) ∧
        (MemLp J 2 μ ∧ lpNorm J 2 μ≤C*(2:ℝ)^l*S^5) := by
  obtain ⟨C,hC,h⟩ := exists_local_pair_moments hd
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [h] with l hl
  dsimp only
  intro U hs hU
  let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<S) (by norm_num : (0:ℝ)<1) l
  let a := lineWeights dfix S 1
  let κ := multiplierPlaquette m
  let P := gradientDatum a
  let Q := fluxDatum a
  let μ := environmentLaw dfix
  let b := fun i ω=>U.localPairBulk hU (κ ω) (P i) (Q i)
  let J := fun i ω=>U.localPairCurrent hU (κ ω) (P i) (Q i)
  have hP (i : Axis) : CorrectorDatum dfix S (P i).1 (P i).2 := correctorDatum_gradient dfix S i
  have hQ (i : Axis) : CorrectorDatum dfix S (Q i).1 (Q i).2 := correctorDatum_flux dfix S i
  have hh (i : Axis) := hl U hs hU (P i).1 (P i).2 (Q i).1 (Q i).2 (hP i) (hQ i)
  have hb := memLp_norm_sum_of_memLp_norm (Finset.univ : Finset Axis) U b
    (fun i x j=>U.measurable_localPairBulk hU (measurable_multiplierPlaquette m) _ _ x j)
    (fun i _=>show MemLp (fun ω=>‖U.weightedEdgeRestrict (b i ω)‖) 2 μ ∧
      lpNorm (fun ω=>‖U.weightedEdgeRestrict (b i ω)‖) 2 μ≤C*S^3 from (hh i).1)
  have hJ := memLp_norm_sum_of_memLp_norm (Finset.univ : Finset Axis) U J
    (fun i x j=>U.measurable_localPairCurrent hU (measurable_multiplierPlaquette m) _ _ x j)
    (fun i _=>show MemLp (fun ω=>‖U.weightedEdgeRestrict (J i ω)‖) 2 μ ∧
      lpNorm (fun ω=>‖U.weightedEdgeRestrict (J i ω)‖) 2 μ≤C*(2:ℝ)^l*S^5 from (hh i).2)
  refine ⟨⟨hb.1,hb.2.trans ?_⟩,⟨hJ.1,hJ.2.trans ?_⟩⟩
  · simp [Axis,mul_assoc]; exact le_rfl
  · simp [Axis,mul_assoc]; exact le_rfl

omit [NeZero R] in
/-- The energy density of a minimizing datum has the claimed stationary
decomposition and moments, with its exact mean coarse energy. -/
theorem exists_stationary_dyadic_energy (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R]; positivity⟩
      let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
      let m := dyadicMultipliers (S:=S) dfix (dyadicDiffusivity_pos _ _ _) (by norm_num : (0:ℝ)<1) l
      let U := dyadicBox l
      let hU := dyadicBox_pos l
      ∀ (p q : Axis→ℝ), CorrectorDatum dfix S p q →
        let a := fun ω=>U.localDatumDensity hU (multiplierPlaquette m ω) (p,q)
        let b := fun ω=>U.localDatumBulk hU (multiplierPlaquette m ω) (p,q)
        let J := fun ω=>U.localDatumCurrent hU (multiplierPlaquette m ω) (p,q)
        let f := shiftedVertexDensity (R:=R) a
        let μ := shiftedEnvironmentLaw R dfix
        (∀ w,f w=shiftedVertexDensity (R:=R) b w+shiftedDivergence (shiftedEdgeField J) w) ∧
        Integrable f μ ∧
        MemLp (shiftedVertexDensity (R:=R) b) 2 μ ∧
        (∀ i : Axis, MemLp (fun w : ShiftedEnvironment dfix R=>shiftedEdgeField J w i) 2 μ) ∧
        (∫ w,shiftedVertexDensity (R:=R) b w^2 ∂μ)≤C*S^6 ∧
        (∫ w : ShiftedEnvironment dfix R,∑ i : Axis,shiftedEdgeField J w i^2 ∂μ)≤C*(R:ℝ)^2*S^10 ∧
        (∫ w,f w ∂μ)=U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>zero_lt_one) (multiplierPlaquette m) (p,q) (p,q) := by
  obtain ⟨A,hA,h⟩ := exists_local_corrector_moments hd
  refine ⟨3*A^2,by positivity,?_⟩
  filter_upwards [h] with l hl
  dsimp only
  intro p q hP
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R]; positivity⟩
  let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<S) (by norm_num : (0:ℝ)<1) l
  let U := dyadicBox l
  let hU := dyadicBox_pos l
  let κ := multiplierPlaquette m
  let a := fun ω=>U.localDatumDensity hU (κ ω) (p,q)
  let b := fun ω=>U.localDatumBulk hU (κ ω) (p,q)
  let J := fun ω=>U.localDatumCurrent hU (κ ω) (p,q)
  let μ := shiftedEnvironmentLaw R dfix
  have hsize (i : Axis) : 0<U.size i := by change 0<R; exact NeZero.pos R
  have hs (i : Axis) : U.size i=R := rfl
  have hκ := measurable_multiplierPlaquette m
  have hh := hl U hs hU p q hP
  have hm := stationary_local_bounds (R:=R) b J
    (U.measurable_localDatumBulk hU hκ (p,q)) (U.measurable_localDatumCurrent hU hκ (p,q))
    hh.1.1 hh.2.1 hh.1.2 hh.2.2
  have hEm := U.integrable_coarseForm (fun _ _=>zero_le_one) hκ (memLp_multiplierPlaquette m) (p,q)
  have haa (ω : Environment dfix) : U.edgeInner (fun _ _=>1) (a ω)=U.coarseForm (fun _ _=>1) (κ ω) p q :=
    U.localDatumDensity_avg hsize hU (κ ω) (p,q)
  have hI : Integrable (fun ω=>U.edgeInner (fun _ _=>1) (a ω)) (environmentLaw dfix) := by
    simp_rw [haa]; exact hEm
  have h0 (ω : Environment dfix) (x : Site 3) (i : Axis) : 0≤a ω x i := by
    dsimp only [a,Box.localDatumDensity,Pi.add_apply,Pi.mul_apply]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have he := U.integrable_edge_of_integrable_density hU a (U.measurable_localDatumDensity hU hκ (p,q)) h0 hI
  have havg := integral_shiftedVertexDensity a (fun i x hx=>he ⟨(x,i),U.mem_edges.mpr (U.mem_edgeSet_iff.mp hx)⟩)
  refine ⟨fun w=>shifted_local_identity a b J (fun ω η=>U.localDatum_identity 0 hsize hU (κ ω) (p,q) η) w,
    havg.1,hm.1,hm.2.1,hm.2.2.1.trans ?_,hm.2.2.2.trans ?_,?_⟩
  · change 3*(A*S^3)^2≤3*A^2*S^6
    ring_nf
    exact le_rfl
  · change (A*(2:ℝ)^l*S^5)^2≤3*A^2*(R:ℝ)^2*S^10
    dsimp [R]; push_cast
    calc _ = A^2*((2:ℝ)^l)^2*S^10 := by ring
         _ ≤ _ := by nlinarith only [show 0≤A^2*((2:ℝ)^l)^2*S^10 by positivity]
  · rw [havg.2]
    change (∫ ω,U.edgeInner (fun _ _=>1) (a ω) ∂environmentLaw dfix)=_
    simp_rw [haa]
    unfold Box.meanCoarseBil
    apply integral_congr_ae
    exact Eventually.of_forall fun ω=>U.coarseForm_eq_coarseBil hU (fun _ _=>zero_lt_one) (κ ω) (p,q)

omit [NeZero R] in
theorem integral_localDefectDensity (U : Box 3) (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    (m : StreamMultipliers dfix (2*Real.pi)) (s : Axis→ℝ) (hs : ∀ i,0<s i)
    (hc : U.CanonicalMean hU zero_lt_one m s) :
    (∫ ω,U.edgeInner (fun _ _=>1) (U.localDefectDensity hU (multiplierPlaquette m ω) s) ∂environmentLaw dfix)=
      U.meanGradientDefect hU zero_lt_one m s := by
  let κ := multiplierPlaquette m
  let G := fun i ω=>U.coarseForm (fun _ _=>1) (κ ω) (Pi.single i (Real.sqrt (s i))⁻¹) 0
  let F := fun i ω=>U.coarseForm (fun _ _=>1) (κ ω) 0 (Pi.single i (Real.sqrt (s i)))
  have hκ := measurable_multiplierPlaquette m
  have hG (i : Axis) : Integrable (G i) (environmentLaw dfix) :=
    U.integrable_coarseForm (fun _ _=>zero_le_one) hκ (memLp_multiplierPlaquette m) (Pi.single i (Real.sqrt (s i))⁻¹,0)
  have hF (i : Axis) : Integrable (F i) (environmentLaw dfix) :=
    U.integrable_coarseForm (fun _ _=>zero_le_one) hκ (memLp_multiplierPlaquette m) (0,Pi.single i (Real.sqrt (s i)))
  have haa (ω : Environment dfix) :
      U.edgeInner (fun _ _=>1) (U.localDefectDensity hU (multiplierPlaquette m ω) s)=
      ∑ i : Axis,(G i ω+F i ω-2) := U.localDefectDensity_avg hsize hU (κ ω) s hs
  simp_rw [haa]
  rw [integral_finsetSum _ (fun i _=>show Integrable (fun ω=>G i ω+F i ω-2) (environmentLaw dfix) from
    ((hG i).add (hF i)).sub (integrable_const _))]
  have hEF (i : Axis) :
      (∫ ω,G i ω+F i ω-2 ∂environmentLaw dfix)=(∫ ω,G i ω+F i ω ∂environmentLaw dfix)-2 := by
    rw [integral_sub (show Integrable (fun ω=>G i ω+F i ω) (environmentLaw dfix) from (hG i).add (hF i)) (integrable_const (2:ℝ)),integral_const,probReal_univ,one_smul]
  simp_rw [hEF]
  have hflux := canonical_flux_normalized U hU zero_lt_one m s hs hc.1
  exact U.sum_normalized_pair_defect_eq_trace hU (fun _ _=>zero_lt_one) hκ (memLp_multiplierPlaquette m) s hflux

omit [NeZero R] in
/-- The paired defect density of Proposition 5.2, with its exact mean δ_R. -/
theorem exists_stationary_dyadic_defect (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R]; positivity⟩
      let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
      let m := dyadicMultipliers (S:=S) dfix (dyadicDiffusivity_pos _ _ _) (by norm_num : (0:ℝ)<1) l
      let U := dyadicBox l
      let hU := dyadicBox_pos l
      let a := fun ω=>U.localDefectDensity hU (multiplierPlaquette m ω) (lineWeights dfix S 1)
      let b := fun ω=>U.localDefectBulk hU (multiplierPlaquette m ω) (lineWeights dfix S 1)
      let J := fun ω=>U.localDefectCurrent hU (multiplierPlaquette m ω) (lineWeights dfix S 1)
      let f := shiftedVertexDensity (R:=R) a
      let μ := shiftedEnvironmentLaw R dfix
      (∀ w,f w=shiftedVertexDensity (R:=R) b w+shiftedDivergence (shiftedEdgeField J) w) ∧
      Integrable f μ ∧
      MemLp (shiftedVertexDensity (R:=R) b) 2 μ ∧
      (∀ i : Axis, MemLp (fun w : ShiftedEnvironment dfix R=>shiftedEdgeField J w i) 2 μ) ∧
      (∫ w,shiftedVertexDensity (R:=R) b w^2 ∂μ)≤C*S^6 ∧
      (∫ w : ShiftedEnvironment dfix R,∑ i : Axis,shiftedEdgeField J w i^2 ∂μ)≤C*(R:ℝ)^2*S^10 ∧
      (∫ w,f w ∂μ)=dyadicDefect (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l := by
  obtain ⟨A,hA,h⟩ := exists_local_defect_moments hd
  refine ⟨3*A^2,by positivity,?_⟩
  filter_upwards [h] with l hl
  dsimp only
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R]; positivity⟩
  let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<S) (by norm_num : (0:ℝ)<1) l
  let U := dyadicBox l
  let hU := dyadicBox_pos l
  let s := lineWeights dfix S 1
  let κ := multiplierPlaquette m
  let a := fun ω=>U.localDefectDensity hU (κ ω) s
  let b := fun ω=>U.localDefectBulk hU (κ ω) s
  let J := fun ω=>U.localDefectCurrent hU (κ ω) s
  let μ := shiftedEnvironmentLaw R dfix
  have hsize (i : Axis) : 0<U.size i := by change 0<R; exact NeZero.pos R
  have hs (i : Axis) : U.size i=R := rfl
  have hspos (i : Axis) : 0<s i := lineWeights_pos dfix (dyadicDiffusivity_pos _ _ _) zero_lt_one i
  have hκ := measurable_multiplierPlaquette m
  have hh := hl U hs hU
  have hm := stationary_local_bounds (R:=R) b J
    (U.measurable_localDefectBulk hU hκ s) (U.measurable_localDefectCurrent hU hκ s)
    hh.1.1 hh.2.1 hh.1.2 hh.2.2
  let G := fun i ω=>U.coarseForm (fun _ _=>1) (κ ω) (Pi.single i (Real.sqrt (s i))⁻¹) 0
  let F := fun i ω=>U.coarseForm (fun _ _=>1) (κ ω) 0 (Pi.single i (Real.sqrt (s i)))
  have hG (i : Axis) : Integrable (G i) (environmentLaw dfix) :=
    U.integrable_coarseForm (fun _ _=>zero_le_one) hκ (memLp_multiplierPlaquette m) (Pi.single i (Real.sqrt (s i))⁻¹,0)
  have hF (i : Axis) : Integrable (F i) (environmentLaw dfix) :=
    U.integrable_coarseForm (fun _ _=>zero_le_one) hκ (memLp_multiplierPlaquette m) (0,Pi.single i (Real.sqrt (s i)))
  have haa (ω : Environment dfix) : U.edgeInner (fun _ _=>1) (a ω)=
      ∑ i : Axis,(G i ω+F i ω-2) :=
    U.localDefectDensity_avg hsize hU (κ ω) s hspos
  have hI : Integrable (fun ω=>U.edgeInner (fun _ _=>1) (a ω)) (environmentLaw dfix) := by
    simp_rw [haa]
    exact integrable_finsetSum _ fun i _=>((hG i).add (hF i)).sub (integrable_const _)
  have h0 (ω : Environment dfix) (x : Site 3) (i : Axis) : 0≤a ω x i :=
    U.localDefectDensity_nonneg hU (κ ω) s x i
  have he := U.integrable_edge_of_integrable_density hU a (U.measurable_localDefectDensity hU hκ s) h0 hI
  have havg := integral_shiftedVertexDensity a (fun i x hx=>he ⟨(x,i),U.mem_edges.mpr (U.mem_edgeSet_iff.mp hx)⟩)
  refine ⟨fun w=>shifted_local_identity a b J (fun ω η=>U.localDefect_identity hsize hU (κ ω) s η) w,
    havg.1,hm.1,hm.2.1,hm.2.2.1.trans ?_,hm.2.2.2.trans ?_,?_⟩
  · change 3*(A*S^3)^2≤3*A^2*S^6
    ring_nf
    exact le_rfl
  · change (A*(2:ℝ)^l*S^5)^2≤3*A^2*(R:ℝ)^2*S^10
    dsimp [R]; push_cast
    calc _ = A^2*((2:ℝ)^l)^2*S^10 := by ring
         _ ≤ _ := by nlinarith only [show 0≤A^2*((2:ℝ)^l)^2*S^10 by positivity]
  · rw [havg.2]
    have hc : U.CanonicalMean hU zero_lt_one m s :=
      dyadic_canonical (dfix:=dfix) (show 0<dfix by omega) zero_lt_one l (show 0<S from dyadicDiffusivity_pos _ _ _)
    unfold dyadicDefect
    change (∫ ω,U.edgeInner (fun _ _=>1) (U.localDefectDensity hU (κ ω) s) ∂environmentLaw dfix)=U.meanGradientDefect hU zero_lt_one m s
    exact integral_localDefectDensity U hsize hU m s hspos hc

/-- For the physical datum the flux contribution is S times the squared
Euclidean length of the oriented direction. -/
theorem dyadic_physical_mean (hd : 0<dfix) (l : ℕ) (p : Axis→ℝ)
    (hp : ∀ i : Axis, dfix ≤ i.val → p i=0) :
    let S := dyadicDiffusivity hd zero_lt_one l
    let m := dyadicMultipliers dfix (dyadicDiffusivity_pos hd zero_lt_one l) zero_lt_one l
    let U := dyadicBox l
    let A := U.meanCoarseBil (environmentLaw dfix) (dyadicBox_pos l) (fun _ _=>zero_lt_one) (multiplierPlaquette m)
    A (p,S • p) (p,S • p)=A (p,0) (p,0)+S*∑ i,p i^2 := by
  dsimp only
  let S := dyadicDiffusivity hd zero_lt_one l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos hd zero_lt_one l) zero_lt_one l
  let U := dyadicBox l
  have hc := (dyadic_canonical hd zero_lt_one l (dyadicDiffusivity_pos hd zero_lt_one l)).1
  rw [hc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  change (lineWeights dfix S 1 i)⁻¹*((S*p i)*(S*p i))=S*p i^2
  by_cases hi : i.val<dfix
  · rw [lineWeights,if_pos hi]
    field_simp [(dyadicDiffusivity_pos hd zero_lt_one l).ne']
  · simp [hp i (Nat.le_of_not_gt hi)]

end OrientedLines
