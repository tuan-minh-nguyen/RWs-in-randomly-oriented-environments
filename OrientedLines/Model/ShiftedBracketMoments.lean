module

public import OrientedLines.Model.ShiftedBracket
public import OrientedLines.Model.CorrectorMoments

/-! # Fourth moments of the corrected gradient and paired residual -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

variable {R : ℕ} [NeZero R]

/-- The sum over outgoing edges has the same mean as the cell average. -/
theorem integral_sum_shiftedEdgeField
    (a : Environment dfix→Site 3→Axis→ℝ)
    (ha : ∀ i x,x∈(Box.originCube R).edgeSet i→Integrable (fun ω=>a ω x i) (environmentLaw dfix)) :
    Integrable (fun w : ShiftedEnvironment dfix R=>∑ i : Axis,shiftedEdgeField a w i)
        (shiftedEnvironmentLaw R dfix) ∧
      (∫ w : ShiftedEnvironment dfix R,∑ i : Axis,shiftedEdgeField a w i ∂shiftedEnvironmentLaw R dfix)=
        ∫ ω,(Box.originCube R).edgeInner (fun _ _=>1) (a ω) ∂environmentLaw dfix := by
  let ν := shiftedEnvironmentLaw R dfix
  let A := shiftedEdgeField (R:=R) a
  have hA (i : Axis) := integrable_shiftedEdgeField a ha i (R:=R)
  have hB (i : Axis) := (measurePreserving_shiftedTranslate (R:=R) (-unit i)).integrable_comp_of_integrable (hA i)
  have hV := integral_shiftedVertexDensity (R:=R) a ha
  refine ⟨integrable_finsetSum _ fun i _=>hA i,?_⟩
  rw [← hV.2]
  unfold shiftedVertexDensity
  rw [integral_div,integral_finsetSum _ (fun i _=>show Integrable (fun w=>A w i+A (shiftedTranslate (-unit i) w) i) ν from (hA i).add (hB i)),
    integral_finsetSum _ fun i _=>hA i]
  have hi (i : Axis) : (∫ w,A w i+A (shiftedTranslate (-unit i) w) i ∂ν)=2*(∫ w,A w i ∂ν) := by
    change (∫ w,(fun w=>shiftedEdgeField a w i) w+((fun w=>shiftedEdgeField a w i) ∘ shiftedTranslate (-unit i)) w ∂ν)=_
    rw [integral_add (hA i) (hB i)]
    have hh : (∫ w,A (shiftedTranslate (-unit i) w) i ∂ν)=(∫ w,A w i ∂ν) := by
      have hmp := measurePreserving_shiftedTranslate (R:=R) (dfix:=dfix) (-unit i)
      have hf : AEStronglyMeasurable (fun w=>A w i) ((ν).map (shiftedTranslate (-unit i))) := by rw [hmp.map_eq]; exact (hA i).aestronglyMeasurable
      exact (integral_map hmp.measurable.aemeasurable hf).symm.trans (by rw [hmp.map_eq])
    change (∫ w,A w i ∂ν)+(∫ w,A (shiftedTranslate (-unit i) w) i ∂ν)=_
    rw [hh]
    ring
  simp_rw [hi,←Finset.mul_sum]
  ring

private theorem add_four_le (a b : ℝ) : (a+b)^4≤8*(a^4+b^4) := by
  have h1 : (a+b)^2≤2*(a^2+b^2) := by nlinarith only [sq_nonneg (a-b)]
  have h2 : (a^2+b^2)^2≤2*(a^4+b^4) := by nlinarith only [sq_nonneg (a^2-b^2)]
  nlinarith only [pow_le_pow_left₀ (sq_nonneg (a+b)) h1 2,h2]

namespace Discrete.Box
variable (U : Box 3)

/-- The fourth moment of the full gradient is controlled by that of the
minimizing potential and the fixed deterministic datum. -/
theorem minimiser_fst_four_le (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    (κ : Site 3→Axis→Axis→ℝ) (p q : Axis→ℝ) (hp : ∀ i, |p i|≤2) :
    let F := (U.minimiser hU (fun _ _=>zero_lt_one) κ (p,q)).1
    let u := (U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p,q) : Site 3→ℝ)
    U.edgeInner (fun _ _=>1) (fun x i=>F x i^4)≤
      8*(48+U.edgeInner (fun x i=>grad u x i^2) (fun x i=>grad u x i^2)) := by
  dsimp only
  let F := (U.minimiser hU (fun _ _=>zero_lt_one) κ (p,q)).1
  let u := (U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p,q) : Site 3→ℝ)
  have hF : F=constField p+grad u := U.minimiser_fst_eq_potential 0 hU (fun _ _=>zero_lt_one) κ (p,q)
  have hp4 : (∑ i,p i^4)≤48 := by
    calc
      _ ≤ ∑ _ : Axis, (2:ℝ)^4 := Finset.sum_le_sum fun i _=>by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hp i) 4
        simpa only [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs] using h
      _ = _ := by norm_num [Axis]
  have hpave : U.edgeInner (fun _ _=>1) (fun _ i=>p i^4)≤48 := by
    have he : U.edgeInner (fun _ _=>1) (fun _ i=>p i^4)=U.edgeInner (constField (fun i=>p i^2)) (constField (fun i=>p i^2)) := by
      unfold edgeInner
      congr 1
      exact Finset.sum_congr rfl fun e _=>by simp [constField]; ring
    rw [he,U.edgeInner_constField_self hsize]
    simpa only [←pow_mul,show (2*2:ℕ)=4 by decide] using hp4
  have h1 : U.edgeInner (fun _ _=>1) (fun x i=>F x i^4)≤
      8*(U.edgeInner (fun _ _=>1) (fun _ i=>p i^4)+
        U.edgeInner (fun x i=>grad u x i^2) (fun x i=>grad u x i^2)) := by
    rw [hF]
    unfold edgeInner
    rw [← add_div,← mul_div_assoc,← Finset.sum_add_distrib,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun e _=>?_
    simp only [Pi.add_apply,constField,mul_one]
    have hh := mul_le_mul_of_nonneg_left (add_four_le (p e.2) (grad u e.1 e.2)) (U.edgeWeight_pos e.1 e.2).le
    nlinarith only [hh]
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hpave le_rfl) (by norm_num))

end Discrete.Box

/-- The fourth-power version of Jensen's inequality for a stationary edge. -/
theorem shiftedEdgeField_four_le (a : Environment dfix→Site 3→Axis→ℝ)
    (w : ShiftedEnvironment dfix R) (i : Axis) :
    shiftedEdgeField a w i^4≤shiftedEdgeField (fun ω x i=>a ω x i^4) w i := by
  have h := shiftedEdgeField_sq_le a w i
  have hh := shiftedEdgeField_sq_le (fun ω x i=>a ω x i^2) w i
  simpa only [← pow_mul,show (2*2:ℕ)=4 by decide] using
    (pow_le_pow_left₀ (sq_nonneg _) h 2).trans hh

omit [NeZero R] in
/-- The fourth moment of the corrected displacement in a physical direction. -/
theorem exists_shifted_corrected_gradient_and_residual_four (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R]; positivity⟩
      let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
      let m := dyadicMultipliers (S:=S) dfix (dyadicDiffusivity_pos _ _ _) (by norm_num : (0:ℝ)<1) l
      ∀ p : Axis→ℝ, (∑ i,p i^2)≤4 → (∀ i : Axis,dfix ≤ i.val → p i=0) →
        let ν := shiftedEnvironmentLaw R dfix
        let F := shiftedCorrectedGradient (R:=R) (multiplierPlaquette m) (p,S • p)
        let r := shiftedEdgeField (R:=R) (fun ω=>(Box.originCube R).correctorDifference
          ((Box.originCube R).volume_pos_iff.mpr fun _=>NeZero.pos R) (multiplierPlaquette m ω) (p,S • p))
        (Integrable (fun w=>∑ i : Axis,F w i^4) ν ∧
          (∫ w,∑ i : Axis,F w i^4 ∂ν)≤C*(R:ℝ)^2*S^6) ∧
        (Integrable (fun w=>∑ i : Axis,r w i^4) ν ∧
          (∫ w,∑ i : Axis,r w i^4 ∂ν)≤C*(R:ℝ)^2*S^6) := by
  obtain ⟨A,hA,h⟩ := exists_corrector_gradient_four_moment hd
  refine ⟨72*(48+A),by positivity,?_⟩
  filter_upwards [h] with l hl
  dsimp only
  intro p hp2 hp0
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R]; positivity⟩
  let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<S) (by norm_num : (0:ℝ)<1) l
  let U := dyadicBox l
  let hU := dyadicBox_pos l
  let κ := multiplierPlaquette m
  let ν := shiftedEnvironmentLaw R dfix
  let q := S • p
  let F := fun ω=>(U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) (p,q)).1
  let u := fun ω=>(U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ ω) (p,q) : Site 3→ℝ)
  let ψ := fun ω=>U.secondMinimisingPotential hU zero_lt_one (κ ω) (p,q)
  let G := fun ω=>U.edgeInner (fun x i=>grad (u ω) x i^2) (fun x i=>grad (u ω) x i^2)+
    U.edgeInner (fun x i=>grad (ψ ω) x i^2) (fun x i=>grad (ψ ω) x i^2)
  let a := fun ω x i=>F ω x i^4
  let H := fun ω=>U.edgeInner (fun _ _=>1) (a ω)
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  have hsize : ∀ i,0<U.size i := fun _=>NeZero.pos R
  have hP : CorrectorDatum dfix S p q := Or.inl ⟨hp2,hp0,rfl⟩
  have hG := hl U (fun _=>rfl) hU p q hP
  have hp (i : Axis) : |p i|≤2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    exact (Finset.single_le_sum (f:=fun i=>p i^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)).trans (by norm_num; exact hp2)
  have hle (ω : Environment dfix) : H ω≤8*(48+G ω) := by
    have h := U.minimiser_fst_four_le hsize hU (κ ω) p q hp
    exact h.trans (by dsimp only [G]; linarith only [U.edgeInner_self_nonneg (fun x i=>grad (ψ ω) x i^2)])
  have ha (x : Site 3) (i : Axis) : Measurable fun ω=>a ω x i :=
    (U.measurable_minimiser_fst_apply hU (measurable_multiplierPlaquette m) (p,q) x i).pow_const 4
  have hHm : Measurable H := U.measurable_edgeInner (fun _ _=>measurable_const) ha
  have hH0 (ω : Environment dfix) : 0≤H ω := by
    unfold H Box.edgeInner
    exact div_nonneg (Finset.sum_nonneg fun e _=>by dsimp [a]; exact mul_nonneg (mul_nonneg (U.edgeWeight_pos _ _).le zero_le_one) (by positivity)) (Nat.cast_nonneg _)
  have hZ : Integrable (fun ω=>8*(48+G ω)) (environmentLaw dfix) :=
    ((integrable_const _).add hG.1).const_mul _
  have hHI : Integrable H (environmentLaw dfix) := hZ.mono' hHm.aestronglyMeasurable
    (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (hH0 ω)]; exact hle ω)
  have haI := U.integrable_edge_of_integrable_density hU a ha (fun _ _ _=>by dsimp [a]; positivity) hHI
  have hm := integral_sum_shiftedEdgeField (R:=R) a
    (fun i x hx=>haI ⟨(x,i),U.mem_edges.mpr (U.mem_edgeSet_iff.mp hx)⟩)
  have he : (fun w : ShiftedEnvironment dfix R=>∑ i : Axis,shiftedEdgeField a w i)=
      fun w=>∑ i : Axis,shiftedCorrectedGradient κ (p,q) w i^4 := by
    funext w
    exact Finset.sum_congr rfl fun i _=>shiftedEdgeField_correctedGradient_pow κ (p,q) w i 4
  rw [he] at hm
  have hR : (1:ℝ)≤(R:ℝ) := by exact_mod_cast (NeZero.pos R)
  have hRS : 1≤(R:ℝ)^2*S^6 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) (one_le_pow₀ hS)
  have hGbound : (∫ ω,G ω ∂environmentLaw dfix)≤A*(R:ℝ)^2*S^6 := by
    dsimp [R]; push_cast; exact hG.2
  have hbound : (∫ ω,72*(48+G ω) ∂environmentLaw dfix)≤72*(48+A)*(R:ℝ)^2*S^6 := by
    rw [integral_const_mul,integral_add (integrable_const _) hG.1,integral_const,probReal_univ,one_smul]
    nlinarith only [hGbound,hRS]
  have hZ' : Integrable (fun ω=>72*(48+G ω)) (environmentLaw dfix) :=
    ((integrable_const _).add hG.1).const_mul _
  refine ⟨⟨hm.1,hm.2.le.trans ((integral_mono hHI hZ' (fun ω=>(hle ω).trans ?_)).trans hbound)⟩,?_⟩
  · have h0 := add_nonneg (by norm_num : (0:ℝ)≤48)
        (add_nonneg (U.edgeInner_self_nonneg (fun x i=>grad (u ω) x i^2))
          (U.edgeInner_self_nonneg (fun x i=>grad (ψ ω) x i^2)))
    exact mul_le_mul_of_nonneg_right (by norm_num) h0
  · let b := fun ω=>U.correctorDifference hU (κ ω) (p,q)
    let B := fun ω=>U.edgeInner (fun _ _=>1) (fun x i=>b ω x i^4)
    have hbm (x : Site 3) (i : Axis) : Measurable fun ω=>b ω x i := by
      change Measurable fun ω=>((U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) (p,q)).1 x i)-
        (U.residualHom (κ ω) (U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) (p,q))) x i
      change Measurable ((fun ω=>F ω x i) - (fun ω=>U.residualHom (κ ω) (U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) (p,q)) x i))
      simpa only [Box.residualHom_apply,Box.residual,Box.mulHom_apply,inv_one,one_mul] using
        (U.measurable_minimiser_fst_apply hU (measurable_multiplierPlaquette m) (p,q) x i).sub
          (U.measurable_minimiser_residual_apply hU zero_lt_one (measurable_multiplierPlaquette m) (p,q) x i)
    have hb1 (ω : Environment dfix) : B ω≤8*(H ω+U.edgeInner
        (fun x i=>grad (ψ ω) x i^2) (fun x i=>grad (ψ ω) x i^2)) := by
      dsimp only [B,H,a]
      unfold Box.edgeInner
      rw [← add_div,← mul_div_assoc,← Finset.sum_add_distrib,Finset.mul_sum]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine Finset.sum_le_sum fun e he=>?_
      dsimp only [b]
      rw [U.correctorDifference_apply hsize hU (κ ω) (p,q) he]
      have hh := add_four_le (F ω e.1 e.2) (-grad (ψ ω) e.1 e.2)
      rw [show (-grad (ψ ω) e.1 e.2)^4=grad (ψ ω) e.1 e.2^4 by ring] at hh
      have hh' := mul_le_mul_of_nonneg_left hh (U.edgeWeight_pos e.1 e.2).le
      change _ ≤ _
      nlinarith only [hh']
    have hb2 (ω : Environment dfix) : B ω≤72*(48+G ω) := by
      refine (hb1 ω).trans ?_
      have hh := hle ω
      have hu0 := U.edgeInner_self_nonneg (fun x i=>grad (u ω) x i^2)
      dsimp only [G] at hh ⊢
      nlinarith only [hh,hu0]
    have hB0 (ω : Environment dfix) : 0≤B ω := by
      unfold B Box.edgeInner
      exact div_nonneg (Finset.sum_nonneg fun e _=>by
        exact mul_nonneg (mul_nonneg (U.edgeWeight_pos _ _).le zero_le_one) (by positivity)) (Nat.cast_nonneg _)
    have hBI : Integrable B (environmentLaw dfix) := hZ'.mono'
      (U.measurable_edgeInner (fun _ _=>measurable_const) (fun x i=>(hbm x i).pow_const 4)).aestronglyMeasurable
      (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (hB0 ω)]; exact hb2 ω)
    have hbI := U.integrable_edge_of_integrable_density hU (fun ω x i=>b ω x i^4)
      (fun x i=>(hbm x i).pow_const 4) (fun _ _ _=>by positivity) hBI
    have hM := integral_sum_shiftedEdgeField (R:=R) (fun ω x i=>b ω x i^4)
      (fun i x hx=>hbI ⟨(x,i),U.mem_edges.mpr (U.mem_edgeSet_iff.mp hx)⟩)
    let r := shiftedEdgeField (R:=R) b
    have hm' : Measurable (fun w=>∑ i : Axis,r w i^4) := Finset.measurable_sum _
      (fun i _=>(measurable_shiftedEdgeField b hbm i (R:=R)).pow_const 4)
    have hle' (w : ShiftedEnvironment dfix R) :
        (∑ i : Axis,r w i^4)≤∑ i : Axis,shiftedEdgeField (fun ω x i=>b ω x i^4) w i :=
      Finset.sum_le_sum fun i _=>shiftedEdgeField_four_le b w i
    have hI' : Integrable (fun w=>∑ i : Axis,r w i^4) ν := hM.1.mono' hm'.aestronglyMeasurable
      (Eventually.of_forall fun w=>by rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun i _=>by positivity)]; exact hle' w)
    exact ⟨hI',(integral_mono hI' hM.1 hle').trans (hM.2.le.trans ((integral_mono hBI hZ' hb2).trans hbound))⟩


end OrientedLines
