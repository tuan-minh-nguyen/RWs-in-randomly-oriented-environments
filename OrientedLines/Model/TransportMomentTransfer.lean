module

public import OrientedLines.Model.CellTransportBounds

/-! # Transfer of cell estimates to stationary corrector moments -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


variable {R : ℕ} [NeZero R]

/-- A cell bound weighted by the squared scaled drift controls the exact
stationary means of the squared potential and correction current. -/
theorem shifted_transport_first_moments
    (v : Environment dfix→Axis→ℝ) (u : Environment dfix→Site 3→ℝ)
    (hv : ∀ j,Measurable fun ω=>v ω j) (hum : ∀ x,Measurable fun ω=>u ω x)
    (hu : ∀ ω,u ω∈(Box.originCube R).zeroBoundary)
    (M : Environment dfix→ℝ) (hM : ∀ ω,0≤M ω) (hMmax : ∀ ω x,
      x∈(Box.originCube R).vertices→∀ j,|(R:ℝ)*v (translate x ω) j|≤M ω)
    (hW : Integrable (fun ω=>(1+M ω^2)*(Box.originCube R).inner (u ω) (u ω)) (environmentLaw dfix)) :
    let ν := shiftedEnvironmentLaw R dfix
    let μ := environmentLaw dfix
    let uR := shiftedVertexField (R:=R) u
    let a := shiftedTransportDensity v uR
    Integrable (fun w=>uR w^2) ν ∧ Integrable a ν ∧
    (∫ w,uR w^2 ∂ν)/(R:ℝ)^2+(∫ w,a w ∂ν)≤
      7*(∫ ω,(1+M ω^2)*(Box.originCube R).inner (u ω) (u ω) ∂μ)/(R:ℝ)^2 := by
  dsimp only
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  let μ := environmentLaw dfix
  let ν := shiftedEnvironmentLaw R dfix
  let uR := shiftedVertexField (R:=R) u
  let a := shiftedTransportDensity v uR
  let c := cellTransportCurrent v u
  let Q := fun ω=>U.inner (u ω) (u ω)
  let E := fun ω=>U.edgeInner (fun _ _=>1) (fun x j=>c ω x j^2)
  let W := fun ω=>(1+M ω^2)*Q ω
  have hR : 0<(R:ℝ) := by exact_mod_cast NeZero.pos R
  have hR2 : 0<(R:ℝ)^2 := sq_pos_of_pos hR
  have hQ0 (ω) : 0≤Q ω := U.inner_self_nonneg _
  have hQm : Measurable Q := by
    unfold Q Box.inner
    exact (Finset.measurable_sum _ fun x _=>((measurable_const.mul (hum x)).mul (hum x))).div_const _
  have hQI : Integrable Q μ := hW.mono' hQm.aestronglyMeasurable (Eventually.of_forall fun ω=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (hQ0 ω)]
    exact (le_mul_of_one_le_left (hQ0 ω) (by linarith [sq_nonneg (M ω)] : 1≤1+M ω^2)))
  have hQμ : (∫ ω,Q ω ∂μ)≤∫ ω,W ω ∂μ := integral_mono hQI hW fun ω=>
    le_mul_of_one_le_left (hQ0 ω) (by linarith [sq_nonneg (M ω)])
  have hQeq : Q=fun ω=>U.inner (fun x=>u ω x^2) 1 := by
    funext ω; unfold Q Box.inner
    congr 1
    exact sum_congr rfl fun x _=>by simp only [Pi.one_apply,mul_one]; ring
  have huI := U.integrable_vertex_of_integrable_average hU (fun ω x=>u ω x^2)
    (fun x=>(hum x).pow_const 2) (fun _ _=>sq_nonneg _) (by rwa [←hQeq])
  have hmean := integral_shiftedVertexField (R:=R) (fun ω x=>u ω x^2) huI
  rw [←hQeq] at hmean
  rw [show shiftedVertexField (R:=R) (fun ω x=>u ω x^2)=(fun w=>uR w^2) from funext fun w=>(shiftedVertexField_sq_eq u hu w).symm] at hmean
  have hcm (x j) : Measurable fun ω=>c ω x j := by
    unfold c cellTransportCurrent
    exact ((hv j).comp (measurable_translate x)).neg.mul (Box.measurable_edgeAvg_family hum x j)
  have hE0 (ω) : 0≤E ω := by
    dsimp [E,Box.edgeInner]
    exact div_nonneg (sum_nonneg fun e _=>mul_nonneg (mul_nonneg (U.edgeWeight_pos e.1 e.2).le zero_le_one) (sq_nonneg _)) (Nat.cast_nonneg _)
  have hEm : Measurable E := by
    unfold E Box.edgeInner
    exact (Finset.measurable_sum _ fun e _=>measurable_const.mul ((hcm e.1 e.2).pow_const 2)).div_const _
  have hEbound (ω) : E ω≤3/(R:ℝ)^2*W ω := by
    have hh := U.cellTransport_sq_le (fun _=>NeZero.pos R) (u ω)
      (fun x j=>v (translate x ω) j) (M ω/R) (div_nonneg (hM ω) hR.le)
      (fun x hx j=>by
        have h := hMmax ω x hx j
        rw [abs_mul,abs_of_pos hR] at h
        exact (le_div_iff₀ hR).mpr (by simpa only [mul_comm] using h))
    refine hh.trans ?_
    change 3*(M ω/R)^2*Q ω≤_
    rw [div_pow]
    change _≤3/(R:ℝ)^2*((1+M ω^2)*Q ω)
    have h := mul_le_mul_of_nonneg_right (show M ω^2≤1+M ω^2 by linarith) (hQ0 ω)
    calc
      _ = (3/(R:ℝ)^2)*(M ω^2*Q ω) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hEI : Integrable E μ := (hW.const_mul (3/(R:ℝ)^2)).mono' hEm.aestronglyMeasurable
    (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (hE0 ω)]; exact hEbound ω)
  have he := U.integrable_edge_of_integrable_density hU (fun ω x j=>c ω x j^2)
    (fun x j=>(hcm x j).pow_const 2) (fun _ _ _=>sq_nonneg _) hEI
  have ha := integral_shiftedVertexDensity (R:=R) (fun ω x j=>c ω x j^2)
    (fun j x hx=>he ⟨(x,j),U.mem_edges.mpr (U.mem_edgeSet_iff.mp hx)⟩)
  have hae : a=fun w=>2*shiftedVertexDensity (fun ω x j=>c ω x j^2) w :=
    funext fun w=>shiftedTransportDensity_eq v u hu w
  change Integrable (fun w=>uR w^2) ν ∧ Integrable a ν ∧ _
  refine ⟨hmean.1,by rw [hae]; exact ha.1.const_mul 2,?_⟩
  change (∫ w,uR w^2 ∂ν)/(R:ℝ)^2+(∫ w,a w ∂ν)≤_
  rw [hmean.2,hae,integral_const_mul,ha.2]
  have hEμ := integral_mono hEI (hW.const_mul (3/(R:ℝ)^2)) hEbound
  rw [integral_const_mul] at hEμ
  calc
    _ ≤ (∫ ω,W ω ∂μ)/(R:ℝ)^2+2*(3/(R:ℝ)^2*(∫ ω,W ω ∂μ)) :=
      add_le_add (div_le_div_of_nonneg_right hQμ hR2.le) (mul_le_mul_of_nonneg_left hEμ (by norm_num))
    _ = _ := by ring

/-- The stationary second moment follows from the fourth cell moment. -/
theorem shifted_transport_second_moment
    (v : Environment dfix→Axis→ℝ) (u : Environment dfix→Site 3→ℝ)
    (hv : ∀ j,Measurable fun ω=>v ω j) (hum : ∀ x,Measurable fun ω=>u ω x)
    (hu : ∀ ω,u ω∈(Box.originCube R).zeroBoundary)
    (hI : Integrable (fun ω=>(Box.originCube R).edgeInner (fun _ _=>1)
      (fun x j=>cellTransportCurrent v u ω x j^4)) (environmentLaw dfix)) :
    let ν := shiftedEnvironmentLaw R dfix
    let a := shiftedTransportDensity v (shiftedVertexField (R:=R) u)
    MemLp a 2 ν ∧
    (∫ w,a w^2 ∂ν)≤12*(∫ ω,(Box.originCube R).edgeInner (fun _ _=>1)
      (fun x j=>cellTransportCurrent v u ω x j^4) ∂environmentLaw dfix) := by
  dsimp only
  let U := Box.originCube R
  let c := cellTransportCurrent v u
  let b := fun ω x j=>c ω x j^2
  let a := shiftedTransportDensity v (shiftedVertexField (R:=R) u)
  let μ := environmentLaw dfix
  let ν := shiftedEnvironmentLaw R dfix
  have hcm (x j) : Measurable fun ω=>c ω x j := by
    unfold c cellTransportCurrent
    exact ((hv j).comp (measurable_translate x)).neg.mul (Box.measurable_edgeAvg_family hum x j)
  have hb (x j) : Measurable fun ω=>b ω x j := (hcm x j).pow_const 2
  have hbm : Measurable fun ω=>‖U.weightedEdgeRestrict (b ω)‖ :=
    by
      simp_rw [← U.sqrt_edgeInner_eq_norm,Box.edgeInner]
      exact ((Finset.measurable_sum _ fun e _=>((measurable_const.mul (hb e.1 e.2)).mul (hb e.1 e.2))).div_const _).sqrt
  have he (ω) : ‖U.weightedEdgeRestrict (b ω)‖^2=U.edgeInner (fun _ _=>1) (fun x j=>c ω x j^4) := by
    rw [← U.sqrt_edgeInner_eq_norm,Real.sq_sqrt (U.edgeInner_self_nonneg _)]
    unfold b Box.edgeInner
    congr 1
    exact sum_congr rfl fun e _=>by ring
  have hmem : MemLp (fun ω=>‖U.weightedEdgeRestrict (b ω)‖) 2 μ := by
    apply (memLp_two_iff_integrable_sq hbm.aestronglyMeasurable).mpr
    simpa only [he] using hI
  have h := shifted_vertex_second_moment (R:=R) b hb hmem
  have ha : a=fun w=>2*shiftedVertexDensity b w := funext fun w=>shiftedTransportDensity_eq v u hu w
  change MemLp a 2 ν ∧ (∫ w,a w^2 ∂ν)≤_
  rw [ha]
  refine ⟨h.1.const_mul 2,?_⟩
  simp_rw [mul_pow]
  rw [integral_const_mul]
  have hh := h.2
  change (∫ w,shiftedVertexDensity b w^2 ∂ν)≤3*(∫ ω,‖U.weightedEdgeRestrict (b ω)‖^2 ∂μ) at hh
  simp_rw [he] at hh
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : 0≤(2:ℝ)^2)).trans_eq (by ring)

end OrientedLines

