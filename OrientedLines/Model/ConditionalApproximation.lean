module

public import OrientedLines.Model.FiniteLineConditioning
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Approximation by conditional expectations -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Approximation by conditional expectation is at most twice the error of
any integrable measurable approximation. -/
theorem lpNorm_sub_condExp_le_two (m : MeasurableSpace Ω) (hm : m≤m₀)
    {f g : Ω→ℝ} (hf : MemLp f 1 μ) (hg : MemLp g 1 μ)
    (hgm : Measurable[m] g) :
    lpNorm (f-μ[f | m]) 1 μ≤2*lpNorm (f-g) 1 μ := by
  have hgi := memLp_one_iff_integrable.mp hg
  have hfi := memLp_one_iff_integrable.mp hf
  have hcond := (hf.sub hg).condExp (m:=m) (by norm_num)
  have hgc := condExp_of_stronglyMeasurable hm hgm.stronglyMeasurable hgi
  have he := condExp_sub hfi hgi m
  rw [hgc] at he
  have hEq : f-μ[f | m]=ᵐ[μ] (f-g)-μ[f-g | m] := by
    filter_upwards [he] with ω hω
    simp only [Pi.sub_apply] at hω ⊢
    rw [hω]
    ring
  have hh := lpNorm_sub_le (g:=μ[f-g | m]) (hf.sub hg) (by norm_num : (1:ℝ≥0∞)≤1)
  have hδ := ((hf.sub hg).sub hcond).aestronglyMeasurable
  have hn : lpNorm (f-μ[f | m]) 1 μ=lpNorm ((f-g)-μ[f-g | m]) 1 μ := by
    rw [← toReal_eLpNorm (hδ.congr hEq.symm),← toReal_eLpNorm hδ,eLpNorm_congr_ae hEq]
  rw [hn]
  exact hh.trans (by linarith only [(hf.sub hg).lpNorm_condExp_le_lpNorm (m:=m) (by norm_num)])

variable {R : ℕ} [NeZero R]

theorem shiftedEdgeField_sub (a b : Environment dfix→Site 3→Axis→ℝ)
    (w : ShiftedEnvironment dfix R) (i : Axis) :
    shiftedEdgeField (fun ω=>a ω-b ω) w i=shiftedEdgeField a w i-shiftedEdgeField b w i := by
  simp only [shiftedEdgeField,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem shiftedVertexDensity_sub (a b : Environment dfix→Site 3→Axis→ℝ) :
    shiftedVertexDensity (R:=R) (fun ω=>a ω-b ω) =
      shiftedVertexDensity (R:=R) a-shiftedVertexDensity (R:=R) b := by
  funext w
  simp only [shiftedVertexDensity,shiftedEdgeField_sub,Pi.sub_apply]
  rw [show (∑ i : Axis, (shiftedEdgeField a w i-shiftedEdgeField b w i+
      (shiftedEdgeField a (shiftedTranslate (-unit i) w) i-shiftedEdgeField b (shiftedTranslate (-unit i) w) i))) =
      ∑ i : Axis, ((shiftedEdgeField a w i+shiftedEdgeField a (shiftedTranslate (-unit i) w) i)-
        (shiftedEdgeField b w i+shiftedEdgeField b (shiftedTranslate (-unit i) w) i)) by
    exact Finset.sum_congr rfl fun i _=>by ring,Finset.sum_sub_distrib]
  ring

/-- The cell difference controls the stationary difference in L², with the
same numerical constant as the stationary second-moment estimate. -/
theorem lpNorm_shiftedVertexDensity_sub
    (a b : Environment dfix→Site 3→Axis→ℝ)
    (ha : ∀ x i,Measurable fun ω=>a ω x i) (hb : ∀ x i,Measurable fun ω=>b ω x i)
    (h : MemLp (fun ω=>‖(Box.originCube R).weightedEdgeRestrict (a ω-b ω)‖) 2 (environmentLaw dfix)) :
    let f := shiftedVertexDensity (R:=R) a-shiftedVertexDensity (R:=R) b
    let μ := shiftedEnvironmentLaw R dfix
    MemLp f 2 μ ∧ lpNorm f 2 μ≤Real.sqrt 3*lpNorm (fun ω=>‖(Box.originCube R).weightedEdgeRestrict (a ω-b ω)‖) 2 (environmentLaw dfix) := by
  dsimp only
  have hm := shifted_vertex_second_moment (R:=R) (fun ω=>a ω-b ω) (fun x i=>(ha x i).sub (hb x i)) h
  rw [shiftedVertexDensity_sub] at hm
  refine ⟨hm.1,?_⟩
  have h1 := lpNorm_pow_eq_integral_even (n:=2) (by decide) (by decide) hm.1.aestronglyMeasurable
  have h2 := lpNorm_pow_eq_integral_even (n:=2) (by decide) (by decide) h.aestronglyMeasurable
  simp only [Nat.cast_ofNat] at h1 h2
  rw [← h1,← h2] at hm
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  exact hm.2

/-- The quantitative consequence of a finite-line measurable approximation. -/
theorem finiteLine_conditional_bound (D : ℝ) {a b : ShiftedEnvironment dfix R→ℝ}
    (ha : MemLp a 2 (shiftedEnvironmentLaw R dfix))
    (hb : Measurable[finiteLineSigma dfix R D] b)
    (h : MemLp (a-b) 2 (shiftedEnvironmentLaw R dfix)) :
    let μ := shiftedEnvironmentLaw R dfix
    let s := finiteLineSigma dfix R D
    lpNorm (a-μ[a | s]) 1 μ≤2*lpNorm (a-b) 2 μ ∧
    MemLp μ[a | s] 2 μ ∧ lpNorm μ[a | s] 2 μ≤lpNorm a 2 μ := by
  dsimp only
  let ν := shiftedEnvironmentLaw R dfix
  have hb2 : MemLp b 2 ν := by
    have hh := ha.sub h
    simpa only [sub_sub_cancel] using hh
  have ha1 : MemLp a 1 ν := ha.mono_exponent (by norm_num)
  have hb1 : MemLp b 1 ν := hb2.mono_exponent (by norm_num)
  have hbound := @lpNorm_sub_condExp_le_two (ShiftedEnvironment dfix R)
    (inferInstance : MeasurableSpace (ShiftedEnvironment dfix R)) ν
    (inferInstance : IsProbabilityMeasure ν) (finiteLineSigma dfix R D) (finiteLineSigma_le R D) a b ha1 hb1 hb
  have hh : lpNorm (a-b) 1 ν≤lpNorm (a-b) 2 ν := by
    rw [← toReal_eLpNorm h.aestronglyMeasurable,← toReal_eLpNorm h.aestronglyMeasurable]
    exact ENNReal.toReal_mono h.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) h.aestronglyMeasurable)
  exact ⟨hbound.trans (mul_le_mul_of_nonneg_left hh (by norm_num)),
    ha.condExp (by norm_num),ha.lpNorm_condExp_le_lpNorm (by norm_num)⟩

end OrientedLines
