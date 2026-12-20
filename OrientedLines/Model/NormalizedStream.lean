module

public import OrientedLines.Model.LineSquareCovariance
public import OrientedLines.Model.LineJointComparison

/-! # Normalized stream estimates for affine line fields

The fourth-moment product inequality and the weighted plaquette estimate prove
(normalized.stream) in Section 4.2. The coefficients and trial fields may depend
on the same line variables.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
variable {dfix : ℕ}
private local instance holder_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩

theorem integral_lineField_eq_zero (a : lp (fun _ : LineIndex dfix => ℝ) 2) :
    ∫ ω, lineField dfix a ω ∂environmentLaw dfix = 0 := by
  classical
  let b : Lp ℝ 2 (environmentLaw dfix) := Lp.const 2 (environmentLaw dfix) 1
  have hb (f : Lp ℝ 2 (environmentLaw dfix)) :
      ⟪f,b⟫ = ∫ ω, f ω ∂environmentLaw dfix := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := environmentLaw dfix) (c := (1 : ℝ))] with ω hw
    change b ω * f ω = f ω
    rw [show b ω = 1 from hw,one_mul]
  let cut : Finset (LineIndex dfix) → lp (fun _ : LineIndex dfix => ℝ) 2 := fun S=>∑ k∈S,lp.single 2 k (a k)
  have ht : Tendsto cut atTop (𝓝 a) := lp.hasSum_single (p := (2 : ℝ≥0∞))
    (E := fun _ : LineIndex dfix => ℝ) (by norm_num) a
  have hT : Tendsto (fun S=>⟪lineField dfix (cut S),b⟫) atTop (𝓝 ⟪lineField dfix a,b⟫) :=
    (((lineField dfix).continuous.tendsto a).comp ht).inner tendsto_const_nhds
  have hz : ∀ S, ⟪lineField dfix (cut S),b⟫=0 := by
    intro S
    simp only [cut,map_sum,sum_inner]
    apply sum_eq_zero
    intro k _
    have he : (lp.single 2 k (a k) : lp (fun _ : LineIndex dfix => ℝ) 2) = a k • lp.single 2 k 1 := by
      simpa using (lp.single_smul (E := fun _ : LineIndex dfix => ℝ) 2 k (a k) (1 : ℝ))
    rw [he,map_smul,real_inner_smul_left,lineField_single,hb]
    rw [show (∫ ω, lineLp k ω ∂environmentLaw dfix)=0 from
      (integral_congr_ae ((memLp_lineVar k 2).coeFn_toLp)).trans (integral_lineVar k),mul_zero]
  rw [←hb]
  exact tendsto_nhds_unique hT (by simp_rw [hz]; exact tendsto_const_nhds)

theorem integral_lineField_sq_eq (a : lp (fun _ : LineIndex dfix => ℝ) 2) :
    ∫ ω, (lineField dfix a ω)^2 ∂environmentLaw dfix = ‖a‖^2 := by
  simp_rw [pow_two]
  rw [integral_lineField_mul_eq_inner,real_inner_self_eq_norm_sq,pow_two]

theorem memLp_lineField_sq (a : lp (fun _ : LineIndex dfix => ℝ) 2) :
    MemLp (fun ω=>(lineField dfix a ω)^2) 2 (environmentLaw dfix) := by
  have h : MemLp (lineField dfix a) 4 (environmentLaw dfix) := (hasSubgaussianMGF_lineField a).memLp 4
  simpa only [pow_two,Pi.mul_apply] using h.mul' h

theorem integral_lineField_sq_mul_sq_le (a b : lp (fun _ : LineIndex dfix => ℝ) 2) :
    (∫ ω,(lineField dfix a ω)^2*(lineField dfix b ω)^2 ∂environmentLaw dfix)≤
      3*‖a‖^2*‖b‖^2 := by
  have h := covariance_lineField_sq a b
  rw [covariance_eq_sub (memLp_lineField_sq a) (memLp_lineField_sq b)] at h
  simp only [Pi.mul_apply, integral_lineField_sq_eq] at h
  have hsum : 0 ≤ ∑' k : LineIndex dfix,(a k*b k)^2 := tsum_nonneg fun _=>sq_nonneg _
  have hin := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a b) 2
  rw [sq_abs,mul_pow] at hin
  linarith

theorem integral_affine_lineField_sq (c : ℝ) (a : lp (fun _ : LineIndex dfix => ℝ) 2) :
    (∫ ω,(c+lineField dfix a ω)^2 ∂environmentLaw dfix)=c^2+‖a‖^2 := by
  have h1 := (Lp.memLp (lineField dfix a)).integrable (by norm_num)
  have h2 := (memLp_lineField_sq a).integrable (by norm_num)
  have he : (fun ω=>(c+lineField dfix a ω)^2) =
      (fun ω=>c^2+2*c*lineField dfix a ω+(lineField dfix a ω)^2) := by funext ω; ring
  rw [he]
  have hsum : Integrable (fun ω=>c^2+2*c*lineField dfix a ω) (environmentLaw dfix) :=
    (integrable_const _).add (h1.const_mul _)
  rw [integral_add hsum h2,
    integral_add (integrable_const _) (h1.const_mul _),integral_const,integral_const_mul,
    integral_lineField_eq_zero,integral_lineField_sq_eq]
  simp

theorem integral_lineField_sq_mul_affine_sq_le (a b : lp (fun _ : LineIndex dfix => ℝ) 2) (c : ℝ) :
    (∫ ω,(lineField dfix a ω)^2*(c+lineField dfix b ω)^2 ∂environmentLaw dfix)≤
      6*(∫ ω,(lineField dfix a ω)^2 ∂environmentLaw dfix)*
        (∫ ω,(c+lineField dfix b ω)^2 ∂environmentLaw dfix) := by
  have hA := memLp_lineField_sq a
  have hB := memLp_lineField_sq b
  have hC : MemLp (fun ω=>c+lineField dfix b ω) 4 (environmentLaw dfix) :=
    (memLp_const c).add ((hasSubgaussianMGF_lineField b).memLp 4)
  have hC₂ : MemLp (fun ω=>(c+lineField dfix b ω)^2) 2 (environmentLaw dfix) := by
    simpa only [pow_two,Pi.mul_apply] using hC.mul' hC
  have hi := hA.integrable_mul hC₂
  have h1 := (hA.integrable (by norm_num)).const_mul (2*c^2)
  have h2 := (hA.integrable_mul hB).const_mul 2
  have hh : ∀ ω, (lineField dfix a ω)^2*(c+lineField dfix b ω)^2 ≤
      2*c^2*(lineField dfix a ω)^2+2*((lineField dfix a ω)^2*(lineField dfix b ω)^2) := by
    intro ω
    have h := mul_le_mul_of_nonneg_left (show (c+lineField dfix b ω)^2 ≤ 2*c^2+2*(lineField dfix b ω)^2 by
      nlinarith [sq_nonneg (c-lineField dfix b ω)]) (sq_nonneg (lineField dfix a ω))
    linarith
  have hm := integral_mono hi (h1.add h2) hh
  change (∫ ω,(lineField dfix a ω)^2*(c+lineField dfix b ω)^2 ∂environmentLaw dfix) ≤
    ∫ ω,2*c^2*(lineField dfix a ω)^2+2*((lineField dfix a ω)^2*(lineField dfix b ω)^2) ∂environmentLaw dfix at hm
  have h2' : Integrable (fun ω=>2*((lineField dfix a ω)^2*(lineField dfix b ω)^2)) (environmentLaw dfix) := h2
  rw [integral_add h1 h2',integral_const_mul,integral_const_mul,integral_lineField_sq_eq] at hm
  rw [integral_lineField_sq_eq,integral_affine_lineField_sq]
  have hp := integral_lineField_sq_mul_sq_le a b
  nlinarith [mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg c)]

end OrientedLines

namespace OrientedLines.Discrete.Box
open Analysis
variable {d dfix : ℕ} (U : Box d)
open scoped RealInnerProductSpace

theorem finiteStreamCLM_norm_sq_incident_le (hU : 0<U.volume)
    (κ : Site d→Fin d→Fin d→ℝ) (z : U.EdgeSpace) :
    ‖U.finiteStreamCLM κ z‖^2 ≤ 4*d*∑ p : ↥U.plaquettes,
      (κ p.val.1 p.val.2.1 p.val.2.2)^2*
      ((z.ofLp (U.lowerA p))^2+(z.ofLp (U.upperA p))^2+
       (z.ofLp (U.lowerB p))^2+(z.ofLp (U.upperB p))^2) := by
  have hD : 0≤(2:ℝ)*d := by positivity
  have ha : ‖ContinuousLinearMap.adjoint U.faceAOp‖≤Real.sqrt (2*d) := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt hD]
    exact U.norm_sq_faceAOp_le hU x
  have hb : ‖ContinuousLinearMap.adjoint U.faceBOp‖≤Real.sqrt (2*d) := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt hD]
    exact U.norm_sq_faceBOp_le hU x
  let A := U.plaquetteMul κ (U.faceBOp z)
  let B := U.plaquetteMul κ (U.faceAOp z)
  have hA := pow_le_pow_left₀ (norm_nonneg _) (((ContinuousLinearMap.adjoint U.faceAOp).le_opNorm A).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg A))) 2
  have hB := pow_le_pow_left₀ (norm_nonneg _) (((ContinuousLinearMap.adjoint U.faceBOp).le_opNorm B).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg B))) 2
  rw [mul_pow,Real.sq_sqrt hD] at hA hB
  have hpt : ‖U.finiteStreamCLM κ z‖^2≤4*d*(‖A‖^2+‖B‖^2) := by
    rw [U.finiteStreamCLM_eq hU,sub_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
    have h := Analysis.norm_sub_sq_le (ContinuousLinearMap.adjoint U.faceAOp A)
      (ContinuousLinearMap.adjoint U.faceBOp B)
    change ‖ContinuousLinearMap.adjoint U.faceAOp A-ContinuousLinearMap.adjoint U.faceBOp B‖^2 ≤ _
    linarith
  refine hpt.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp only [A,B]
  simp only [EuclideanSpace.real_norm_sq_eq,U.plaquetteMul_apply,mul_pow,←Finset.sum_add_distrib,←mul_add]
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [U.faceAOp_apply,U.faceBOp_apply]
  have h1 := U.sq_scaled_incident_le hU p (U.lowerA p) (U.plaquetteWeight_lowerA_le p) z
  have h2 := U.sq_scaled_incident_le hU p (U.upperA p) (U.plaquetteWeight_upperA_le p) z
  have h3 := U.sq_scaled_incident_le hU p (U.lowerB p) (U.plaquetteWeight_lowerB_le p) z
  have h4 := U.sq_scaled_incident_le hU p (U.upperB p) (U.plaquetteWeight_upperB_le p) z
  nlinarith only [h1,h2,h3,h4,
    sq_nonneg (U.plaquetteScale p*(z.ofLp (U.lowerA p)/U.edgeScale (U.lowerA p))-
      U.plaquetteScale p*(z.ofLp (U.upperA p)/U.edgeScale (U.upperA p))),
    sq_nonneg (U.plaquetteScale p*(z.ofLp (U.lowerB p)/U.edgeScale (U.lowerB p))-
      U.plaquetteScale p*(z.ofLp (U.upperB p)/U.edgeScale (U.upperB p)))]

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

theorem streamOp_scale_axes (r : Fin d→ℝ) (κ : Site d→Fin d→Fin d→ℝ)
    (F : Site d→Fin d→ℝ) (x : Site d) (i : Fin d) :
    r i*U.streamOp κ (fun y j=>r j*F y j) x i =
      U.streamOp (fun y j k=>r j*r k*κ y j k) F x i := by
  unfold streamOp streamNum
  rw [←mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  have hA : faceA (fun y j=>r j*F y j) p.1 p.2.1 p.2.2 =
      r p.2.1*faceA F p.1 p.2.1 p.2.2 := by unfold faceA; ring
  have hB : faceB (fun y j=>r j*F y j) p.1 p.2.1 p.2.2 =
      r p.2.2*faceB F p.1 p.2.1 p.2.2 := by unfold faceB; ring
  rw [hA,hB]
  have he (y : Site d) (j : Fin d) (A : ℝ) :
      r i*(if (x,i)=(y,j) then A else 0)=
        (if (x,i)=(y,j) then r j*A else 0) := by
    split_ifs with h
    · rw [show i=j from congrArg Prod.snd h]
    · ring
  -- Factor out the directional weights.
  have hmul (y : Site d) (j : Fin d) (A B : ℝ) :
      (if (x,i)=(y,j) then A*B else 0)=A*(if (x,i)=(y,j) then B else 0) := by
    split_ifs <;> ring
  simp only [mul_div_assoc, hmul]
  rw [show r i*(U.plaquetteWeight p.1 p.2.1 p.2.2*κ p.1 p.2.1 p.2.2*
      (r p.2.2*(if (x,i)=(p.1,p.2.1) then faceB F p.1 p.2.1 p.2.2/2 else 0)+
       r p.2.2*(if (x,i)=(p.1+unit p.2.2,p.2.1) then faceB F p.1 p.2.1 p.2.2/2 else 0)-
       r p.2.1*(if (x,i)=(p.1,p.2.2) then faceA F p.1 p.2.1 p.2.2/2 else 0)-
       r p.2.1*(if (x,i)=(p.1+unit p.2.1,p.2.2) then faceA F p.1 p.2.1 p.2.2/2 else 0))) =
      U.plaquetteWeight p.1 p.2.1 p.2.2*κ p.1 p.2.1 p.2.2*
      (r p.2.2*(r i*(if (x,i)=(p.1,p.2.1) then faceB F p.1 p.2.1 p.2.2/2 else 0))+
       r p.2.2*(r i*(if (x,i)=(p.1+unit p.2.2,p.2.1) then faceB F p.1 p.2.1 p.2.2/2 else 0))-
       r p.2.1*(r i*(if (x,i)=(p.1,p.2.2) then faceA F p.1 p.2.1 p.2.2/2 else 0))-
       r p.2.1*(r i*(if (x,i)=(p.1+unit p.2.1,p.2.2) then faceA F p.1 p.2.1 p.2.2/2 else 0))) by ring]
  simp only [he,hmul]
  ring

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
variable {d dfix : ℕ} (U : Box d)

private local instance holder_four_two_stream : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
set_option maxHeartbeats 2000000 in
theorem integral_finiteStream_affine_norm_sq_le (hU : 0<U.volume)
    (a : Site d→Fin d→Fin d→lp (fun _ : LineIndex dfix => ℝ) 2) (c : ↥U.edges→ℝ) (b : ↥U.edges→lp (fun _ : LineIndex dfix => ℝ) 2)
    {V : ℝ} (hV : 0≤V) (ha : ∀ p : ↥U.plaquettes,‖a p.val.1 p.val.2.1 p.val.2.2‖^2≤V) :
    let κ := fun (ω : Environment dfix) x i j=>lineField dfix (a x i j) ω
    let z := fun (ω : Environment dfix)=>WithLp.toLp 2 (fun e : ↥U.edges=>c e+lineField dfix (b e) ω)
    (∫ ω,‖U.finiteStreamCLM (κ ω) (z ω)‖^2 ∂environmentLaw dfix) ≤
      96*(d:ℝ)^2*V*(∫ ω,‖z ω‖^2 ∂environmentLaw dfix) := by
  dsimp only
  let μ := environmentLaw dfix
  let κ := fun (ω : Environment dfix) x i j=>lineField dfix (a x i j) ω
  let z := fun (ω : Environment dfix)=>WithLp.toLp 2 (fun e : ↥U.edges=>c e+lineField dfix (b e) ω)
  let K := fun (p : ↥U.plaquettes) ω=>κ ω p.val.1 p.val.2.1 p.val.2.2
  let G := fun (e : ↥U.edges) ω=>(z ω).ofLp e
  have hG (e : ↥U.edges) : MemLp (G e) 4 μ := by
    change MemLp (fun ω=>c e+lineField dfix (b e) ω) 4 μ
    exact (memLp_const (c e)).add ((hasSubgaussianMGF_lineField (b e)).memLp 4)
  have hK (p : ↥U.plaquettes) : MemLp (K p) 4 μ :=
    (hasSubgaussianMGF_lineField _).memLp 4
  have hG2 (e : ↥U.edges) : MemLp (fun ω=>(G e ω)^2) 2 μ := by
    simpa only [pow_two] using (hG e).mul' (hG e)
  have hK2 (p : ↥U.plaquettes) : MemLp (fun ω=>(K p ω)^2) 2 μ := by
    simpa only [pow_two] using (hK p).mul' (hK p)
  have hI (p : ↥U.plaquettes) (e : ↥U.edges) :
      Integrable (fun ω=>(K p ω)^2*(G e ω)^2) μ := (hK2 p).integrable_mul (hG2 e)
  have hP (p : ↥U.plaquettes) (e : ↥U.edges) :
      (∫ ω,(K p ω)^2*(G e ω)^2 ∂μ)≤6*V*(∫ ω,(G e ω)^2 ∂μ) := by
    refine (integral_lineField_sq_mul_affine_sq_le (a p.val.1 p.val.2.1 p.val.2.2) (b e) (c e)).trans ?_
    change 6*(∫ ω,(lineField dfix (a p.val.1 p.val.2.1 p.val.2.2) ω)^2 ∂μ)*
      (∫ ω,(G e ω)^2 ∂μ) ≤ _
    rw [integral_lineField_sq_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha p) (by norm_num))
      (integral_nonneg fun ω=>sq_nonneg (G e ω))
  have hz : AEStronglyMeasurable z μ := by
    apply (PiLp.continuous_toLp 2 (fun _ : ↥U.edges=>ℝ)).comp_aestronglyMeasurable
    exact (aemeasurable_pi_lambda _ fun e=>(hG e).aemeasurable).aestronglyMeasurable
  have hmul (F : U.EdgeSpace→L[ℝ] U.PlaquetteSpace) :
      AEStronglyMeasurable (fun ω=>U.plaquetteMul (κ ω) (F (z ω))) μ := by
    change AEStronglyMeasurable (fun ω=>WithLp.toLp 2 (fun p : ↥U.plaquettes=>K p ω*(F (z ω)).ofLp p)) μ
    apply (PiLp.continuous_toLp 2 (fun _ : ↥U.plaquettes=>ℝ)).comp_aestronglyMeasurable
    apply (aemeasurable_pi_lambda _ _).aestronglyMeasurable
    intro p
    have hh := (PiLp.continuous_apply 2 (fun _ : ↥U.plaquettes=>ℝ) p).measurable.comp_aemeasurable
      (F.continuous.comp_aestronglyMeasurable hz).aemeasurable
    exact (hK p).aemeasurable.mul hh
  have hS : AEStronglyMeasurable (fun ω=>U.finiteStreamCLM (κ ω) (z ω)) μ := by
    simp_rw [U.finiteStreamCLM_eq hU,sub_apply,ContinuousLinearMap.comp_apply]
    exact ((ContinuousLinearMap.adjoint U.faceAOp).continuous.comp_aestronglyMeasurable (hmul U.faceBOp)).sub
      ((ContinuousLinearMap.adjoint U.faceBOp).continuous.comp_aestronglyMeasurable (hmul U.faceAOp))
  let B := fun (p : ↥U.plaquettes) ω=>(K p ω)^2*(G (U.lowerA p) ω)^2+
      (K p ω)^2*(G (U.upperA p) ω)^2+
      (K p ω)^2*(G (U.lowerB p) ω)^2+
      (K p ω)^2*(G (U.upperB p) ω)^2
  have hB (p : ↥U.plaquettes) : Integrable (B p) μ :=
    (((hI p _).add (hI p _)).add (hI p _)).add (hI p _)
  have hsum : Integrable (fun ω=>4*d*∑ p,B p ω) μ :=
    (integrable_finsetSum _ fun p _=>hB p).const_mul _
  have hpt (ω : Environment dfix) :
      ‖U.finiteStreamCLM (κ ω) (z ω)‖^2 ≤ 4*d*∑ p,B p ω := by
    refine (U.finiteStreamCLM_norm_sq_incident_le hU (κ ω) (z ω)).trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun p _=>by dsimp [B,K,G]; ring
  have hSi : Integrable (fun ω=>‖U.finiteStreamCLM (κ ω) (z ω)‖^2) μ :=
    hsum.mono' (hS.norm.pow 2) (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
  have hZi : Integrable (fun ω=>‖z ω‖^2) μ := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integrable_finsetSum _ fun e _=>(hG2 e).integrable (by norm_num)
  change (∫ ω,‖U.finiteStreamCLM (κ ω) (z ω)‖^2 ∂μ)≤_
  calc
    _ ≤ ∫ ω,4*d*∑ p,B p ω ∂μ := integral_mono hSi hsum hpt
    _ = 4*d*∑ p,∫ ω,B p ω ∂μ := by rw [integral_const_mul,integral_finsetSum _ fun p _=>hB p]
    _ ≤ 4*d*(6*V*∑ p,∫ ω,(G (U.lowerA p) ω)^2+(G (U.upperA p) ω)^2+
          (G (U.lowerB p) ω)^2+(G (U.upperB p) ω)^2 ∂μ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      let f := fun e : ↥U.edges=>fun ω=>(K p ω)^2*(G e ω)^2
      let g := fun e : ↥U.edges=>fun ω=>(G e ω)^2
      have hf (e : ↥U.edges) : Integrable (f e) μ := hI p e
      have hg (e : ↥U.edges) : Integrable (g e) μ := (hG2 e).integrable (by norm_num)
      change (∫ ω,(f (U.lowerA p)+f (U.upperA p)+f (U.lowerB p)+f (U.upperB p)) ω ∂μ)≤
        6*V*(∫ ω,(g (U.lowerA p)+g (U.upperA p)+g (U.lowerB p)+g (U.upperB p)) ω ∂μ)
      rw [integral_add' (((hf _).add (hf _)).add (hf _)) (hf _),
        integral_add' ((hf _).add (hf _)) (hf _),integral_add' (hf _) (hf _),
        integral_add' (((hg _).add (hg _)).add (hg _)) (hg _),
        integral_add' ((hg _).add (hg _)) (hg _),integral_add' (hg _) (hg _)]
      dsimp only [f,g]
      linarith only [hP p (U.lowerA p),hP p (U.upperA p),hP p (U.lowerB p),hP p (U.upperB p)]
    _ ≤ 4*d*(6*V*(4*d*(∫ ω,‖z ω‖^2 ∂μ))) := by
      gcongr
      have hGi (e : ↥U.edges) := (hG2 e).integrable (by norm_num)
      have hGiSum (p : ↥U.plaquettes) :
          Integrable (fun ω=>(G (U.lowerA p) ω)^2+(G (U.upperA p) ω)^2+
            (G (U.lowerB p) ω)^2+(G (U.upperB p) ω)^2) μ :=
        (((hGi _).add (hGi _)).add (hGi _)).add (hGi _)
      rw [←integral_finsetSum _ (fun p _=>hGiSum p),←integral_const_mul]
      apply integral_mono (integrable_finsetSum _ fun p _=>hGiSum p) (hZi.const_mul _)
      intro ω
      simp only [Finset.sum_add_distrib,G]
      have h1 := U.sum_sq_incident_le _ U.lowerA_injective (z ω)
      have h2 := U.sum_sq_incident_le _ U.upperA_injective (z ω)
      have h3 := U.sum_sq_incident_le _ U.lowerB_injective (z ω)
      have h4 := U.sum_sq_incident_le _ U.upperB_injective (z ω)
      change (∑ p : ↥U.plaquettes,_)≤_ at h1
      change (∑ p : ↥U.plaquettes,_)≤_ at h2
      change (∑ p : ↥U.plaquettes,_)≤_ at h3
      change (∑ p : ↥U.plaquettes,_)≤_ at h4
      linarith
    _ = _ := by ring

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box

variable {d dfix : ℕ} (U : Box d)

set_option maxHeartbeats 1500000 in
/-- The normalized stream estimate for affine fields of the line variables.
The plaquette coefficients need not be independent of the edge field. -/
theorem integral_normalized_stream_le (hU : 0<U.volume)
    (s : Fin d→ℝ) (hs : ∀ i,0<s i)
    (a : Site d→Fin d→Fin d→lp (fun _ : LineIndex dfix => ℝ) 2)
    (c : Site d→Fin d→ℝ) (b : Site d→Fin d→lp (fun _ : LineIndex dfix => ℝ) 2)
    {V : ℝ} (hV : 0≤V)
    (ha : ∀ p : ↥U.plaquettes,
      ‖a p.val.1 p.val.2.1 p.val.2.2‖^2/(s p.val.2.1*s p.val.2.2)≤V) :
    let κ := fun (ω : Environment dfix) x i j=>lineField dfix (a x i j) ω
    let F := fun (ω : Environment dfix) x i=>c x i+lineField dfix (b x i) ω
    (∫ ω,U.edgeInner (fun x i=>(Real.sqrt (s i))⁻¹*U.streamOp (κ ω) (F ω) x i)
      (fun x i=>(Real.sqrt (s i))⁻¹*U.streamOp (κ ω) (F ω) x i) ∂environmentLaw dfix)≤
    96*(d:ℝ)^2*V*(∫ ω,U.edgeInner (fun x i=>Real.sqrt (s i)*F ω x i)
      (fun x i=>Real.sqrt (s i)*F ω x i) ∂environmentLaw dfix) := by
  dsimp only
  let μ := environmentLaw dfix
  let r := fun i=> (Real.sqrt (s i))⁻¹
  let κ := fun (ω : Environment dfix) x i j=>lineField dfix (a x i j) ω
  let F := fun (ω : Environment dfix) x i=>c x i+lineField dfix (b x i) ω
  let a' := fun x i j=>(r i*r j) • a x i j
  let κ' := fun (ω : Environment dfix) x i j=>lineField dfix (a' x i j) ω
  let c' := fun e : ↥U.edges=>U.edgeScale e*Real.sqrt (s e.val.2)*c e.val.1 e.val.2
  let b' := fun e : ↥U.edges=>(U.edgeScale e*Real.sqrt (s e.val.2)) • b e.val.1 e.val.2
  let z := fun (ω : Environment dfix)=>WithLp.toLp 2 (fun e : ↥U.edges=>c' e+lineField dfix (b' e) ω)
  have ha' (p : ↥U.plaquettes) : ‖a' p.val.1 p.val.2.1 p.val.2.2‖^2≤V := by
    dsimp [a',r]
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,inv_pow,inv_pow,
      Real.sq_sqrt (hs _).le,Real.sq_sqrt (hs _).le]
    convert ha p using 1
    field_simp
  have h := U.integral_finiteStream_affine_norm_sq_le hU a' c' b' hV ha'
  change (∫ ω,‖U.finiteStreamCLM (κ' ω) (z ω)‖^2 ∂μ)≤96*(d:ℝ)^2*V*(∫ ω,‖z ω‖^2 ∂μ) at h
  have hz : ∀ᵐ ω ∂μ,z ω=U.weightedEdgeRestrict (fun x i=>Real.sqrt (s i)*F ω x i) := by
    have hZ (e : ↥U.edges) :
        ∀ᵐ ω ∂μ,lineField dfix (b' e) ω =
          U.edgeScale e*Real.sqrt (s e.val.2)*lineField dfix (b e.val.1 e.val.2) ω := by
      dsimp only [b']
      rw [map_smul]
      exact Lp.coeFn_smul _ _
    filter_upwards [ae_all_iff.2 hZ] with ω hω
    ext e
    simp only [weightedEdgeRestrict_apply,z,c',F,hω]
    ring
  have hκ (x : Site d) (i j : Fin d) :
      ∀ᵐ ω ∂μ,κ' ω x i j=r i*r j*κ ω x i j := by
    dsimp only [κ',a',κ]
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  have hK : ∀ᵐ ω ∂μ,∀ x i j,κ' ω x i j=r i*r j*κ ω x i j :=
    ae_all_iff.2 fun x=>ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>hκ x i j
  have hleft : (∫ ω,‖U.finiteStreamCLM (κ' ω) (z ω)‖^2 ∂μ)=
      ∫ ω,U.edgeInner (fun x i=>r i*U.streamOp (κ ω) (F ω) x i)
        (fun x i=>r i*U.streamOp (κ ω) (F ω) x i) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hz,hK] with ω hw hk
    rw [hw,U.finiteStreamCLM_apply,U.finiteStream_weightedEdgeRestrict hU,U.norm_sq_weightedEdgeRestrict]
    have he : κ' ω=fun x i j=>r i*r j*κ ω x i j := by funext x i j; exact hk x i j
    rw [he]
    have hs' : (fun x i=>r i*(Real.sqrt (s i)*F ω x i))=F ω := by
      funext x i
      rw [←mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.2 (hs i)).ne',one_mul]
    have hh : U.streamOp (fun x i j=>r i*r j*κ ω x i j) (fun x i=>Real.sqrt (s i)*F ω x i)=
        (fun x i=>r i*U.streamOp (κ ω) (F ω) x i) := by
      funext x i
      rw [←U.streamOp_scale_axes,hs']
    rw [hh]
  rw [hleft] at h
  have hright : (∫ ω,‖z ω‖^2 ∂μ)=∫ ω,U.edgeInner (fun x i=>Real.sqrt (s i)*F ω x i)
      (fun x i=>Real.sqrt (s i)*F ω x i) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hz] with ω hw
    rw [hw,U.norm_sq_weightedEdgeRestrict]
  rw [hright] at h
  exact h

end OrientedLines.Discrete.Box
