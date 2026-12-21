module

public import OrientedLines.Model.ShiftedDensityInequalities
public import OrientedLines.Model.StationaryLocalEnergy
public import OrientedLines.Model.ShiftedLocalMoments

/-! # Restriction of the stationary correction current -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {R : ℕ} [NeZero R]

/-- The square root of the stationary density of a squared cell field
has exactly the same second moment as its normalized cell norm. -/
theorem lpNorm_sqrt_shiftedSquaredDensity (a : Environment dfix→Site 3→Axis→ℝ)
    (ha : ∀ x j,Measurable fun ω=>a ω x j)
    (h : MemLp (fun ω=>‖(Box.originCube R).weightedEdgeRestrict (a ω)‖) 2 (environmentLaw dfix)) :
    let A := fun w=>Real.sqrt (shiftedVertexDensity (R:=R) (fun ω x j=>a ω x j^2) w)
    MemLp A 2 (shiftedEnvironmentLaw R dfix) ∧ lpNorm A 2 (shiftedEnvironmentLaw R dfix)=
      lpNorm (fun ω=>‖(Box.originCube R).weightedEdgeRestrict (a ω)‖) 2 (environmentLaw dfix) := by
  dsimp only
  let U := Box.originCube R
  let μ := environmentLaw dfix
  let ν := shiftedEnvironmentLaw R dfix
  let b := fun ω x j=>a ω x j^2
  let E := fun ω=>U.edgeInner (fun _ _=>1) (b ω)
  let N := fun ω=>‖U.weightedEdgeRestrict (a ω)‖
  let A := shiftedVertexDensity (R:=R) b
  have hEq : E=fun ω=>N ω^2 := by
    funext ω
    rw [show N ω^2=U.edgeInner (a ω) (a ω) from U.norm_sq_weightedEdgeRestrict _]
    unfold E Box.edgeInner b
    congr 1
    exact sum_congr rfl fun p _=>by ring
  have hEI : Integrable E μ := by rw [hEq]; exact h.integrable_sq
  have hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  have hb := U.integrable_edge_of_integrable_density hU b (fun x j=>(ha x j).pow_const 2)
    (fun _ _ _=>sq_nonneg _) hEI
  have hA := integral_shiftedVertexDensity (R:=R) b
    (fun j x hx=>hb ⟨(x,j),U.mem_edges.mpr (U.mem_edgeSet_iff.mp hx)⟩)
  have hA0 : ∀ w,0≤A w := fun w=>shiftedVertexDensity_nonneg b (fun _ _ _ _=>sq_nonneg _) w
  have hAm : Measurable A := measurable_shiftedVertexDensity b (fun x j=>(ha x j).pow_const 2)
  have hsquare : (fun w=>Real.sqrt (A w)^2)=A := funext fun w=>Real.sq_sqrt (hA0 w)
  have hS : MemLp (fun w=>Real.sqrt (A w)) 2 ν := by
    apply (memLp_two_iff_integrable_sq hAm.sqrt.aestronglyMeasurable).mpr
    rw [hsquare]
    exact hA.1
  refine ⟨hS,?_⟩
  have h1 := lpNorm_pow_eq_integral_even (n:=2) (by decide) (by decide) hS.aestronglyMeasurable
  have h2 := lpNorm_pow_eq_integral_even (n:=2) (by decide) (by decide) h.aestronglyMeasurable
  simp only [Nat.cast_ofNat] at h1 h2
  apply (pow_left_inj₀ lpNorm_nonneg lpNorm_nonneg (by decide : (2:ℕ)≠0)).mp
  rw [h1,h2,hsquare]
  exact hA.2.trans (by change (∫ ω,E ω ∂μ)=∫ ω,N ω^2 ∂μ; rw [hEq])

/-- A difference of squares needs only a first-moment error bound;
Cauchy--Schwarz is applied to the two stationary squared-field densities. -/
theorem lpNorm_shiftedSquaredDensity_sub_le
    (c c' : Environment dfix→Site 3→Axis→ℝ)
    (hc : ∀ x j,Measurable fun ω=>c ω x j) (hc' : ∀ x j,Measurable fun ω=>c' ω x j)
    (hd : MemLp (fun ω=>‖(Box.originCube R).weightedEdgeRestrict (c ω-c' ω)‖) 2 (environmentLaw dfix))
    (hs : MemLp (fun ω=>‖(Box.originCube R).weightedEdgeRestrict (c ω+c' ω)‖) 2 (environmentLaw dfix)) :
    let A := shiftedVertexDensity (R:=R) (fun ω x j=>c ω x j^2)
    let A' := shiftedVertexDensity (R:=R) (fun ω x j=>c' ω x j^2)
    let μ := environmentLaw dfix
    let ν := shiftedEnvironmentLaw R dfix
    MemLp (A-A') 1 ν ∧ lpNorm (A-A') 1 ν≤
      lpNorm (fun ω=>‖(Box.originCube R).weightedEdgeRestrict (c ω-c' ω)‖) 2 μ*
      lpNorm (fun ω=>‖(Box.originCube R).weightedEdgeRestrict (c ω+c' ω)‖) 2 μ := by
  dsimp only
  let d := fun ω=>c ω-c' ω
  let s := fun ω=>c ω+c' ω
  let A := shiftedVertexDensity (R:=R) (fun ω x j=>c ω x j^2)
  let A' := shiftedVertexDensity (R:=R) (fun ω x j=>c' ω x j^2)
  let ν := shiftedEnvironmentLaw R dfix
  let D := fun w=>Real.sqrt (shiftedVertexDensity (R:=R) (fun ω x j=>d ω x j^2) w)
  let S := fun w=>Real.sqrt (shiftedVertexDensity (R:=R) (fun ω x j=>s ω x j^2) w)
  have hD := lpNorm_sqrt_shiftedSquaredDensity d (fun x j=>(hc x j).sub (hc' x j)) hd
  have hS := lpNorm_sqrt_shiftedSquaredDensity s (fun x j=>(hc x j).add (hc' x j)) hs
  have hP := lpNorm_product_le_of_double (k:=1) (by decide)
    (show MemLp D ((2*1:ℕ):ℝ≥0∞) ν from by simpa using hD.1)
    (show MemLp S ((2*1:ℕ):ℝ≥0∞) ν from by simpa using hS.1)
  simp only [Nat.cast_one,show (2*1:ℕ)=2 by decide,Nat.cast_ofNat] at hP
  have hA : Measurable A := measurable_shiftedVertexDensity _ (fun x j=>(hc x j).pow_const 2)
  have hA' : Measurable A' := measurable_shiftedVertexDensity _ (fun x j=>(hc' x j).pow_const 2)
  have hpt (w) : ‖(A-A') w‖≤D w*S w := by
    have he : (fun ω=>d ω*s ω)=(fun ω=> (fun x j=>c ω x j^2)-(fun x j=>c' ω x j^2)) := by
      funext ω x j; simp only [d,s,Pi.mul_apply,Pi.sub_apply,Pi.add_apply];ring
    have h := shiftedVertexDensity_abs_mul_le d s w
    rw [he,shiftedVertexDensity_sub] at h
    exact h
  have hh := lpNorm_mono_ae_real (hA.sub hA').aestronglyMeasurable hP.1 (Eventually.of_forall hpt)
  exact ⟨hh.1,hh.2.trans (hP.2.trans_eq (by rw [hD.2,hS.2]))⟩

/-- The first-moment variant of the finite-line conditioning estimate. -/
theorem finiteLine_conditional_bound_one (D : ℝ) {a b : ShiftedEnvironment dfix R→ℝ}
    (ha : MemLp a 2 (shiftedEnvironmentLaw R dfix))
    (hb : Measurable[finiteLineSigma dfix R D] b)
    (h : MemLp (a-b) 1 (shiftedEnvironmentLaw R dfix)) :
    let μ := shiftedEnvironmentLaw R dfix
    let s := finiteLineSigma dfix R D
    lpNorm (a-μ[a | s]) 1 μ≤2*lpNorm (a-b) 1 μ ∧
    MemLp μ[a | s] 2 μ ∧ lpNorm μ[a | s] 2 μ≤lpNorm a 2 μ := by
  dsimp only
  let ν := shiftedEnvironmentLaw R dfix
  have ha1 : MemLp a 1 ν := ha.mono_exponent (by norm_num)
  have hb1 : MemLp b 1 ν := by
    simpa only [sub_sub_cancel] using ha1.sub h
  exact ⟨lpNorm_sub_condExp_le_two (finiteLineSigma dfix R D) (finiteLineSigma_le R D) ha1 hb1 hb,
    ha.condExp (by norm_num),ha.lpNorm_condExp_le_lpNorm (by norm_num)⟩

end OrientedLines
