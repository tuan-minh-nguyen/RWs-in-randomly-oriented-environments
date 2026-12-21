module

public import OrientedLines.Model.ShiftedCorrector
public import OrientedLines.Model.StationaryLocalEnergy

/-! # Phase averages of the glued minimizing potential -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


variable {R : ℕ} [NeZero R]

/-- The weighted vertex average is the exact stationary phase average. -/
theorem integral_shiftedVertexField (a : Environment dfix→Site 3→ℝ)
    (ha : ∀ x∈(Box.originCube R).vertices,Integrable (fun ω=>a ω x) (environmentLaw dfix)) :
    Integrable (shiftedVertexField (R:=R) a) (shiftedEnvironmentLaw R dfix) ∧
    (∫ w,shiftedVertexField (R:=R) a w ∂shiftedEnvironmentLaw R dfix)=
      ∫ ω,(Box.originCube R).inner (a ω) 1 ∂environmentLaw dfix := by
  let U := Box.originCube R
  have hI : Integrable (shiftedVertexField (R:=R) a) (shiftedEnvironmentLaw R dfix) := by
    change Integrable (fun w : ShiftedEnvironment dfix R=>shiftedVertexField a w) (shiftedEnvironmentLaw R dfix)
    simp only [shiftedVertexField,shiftVertexSet,Finset.sum_filter]
    refine integrable_finsetSum _ fun x hx=>?_
    have hS : MeasurableSet {w : ShiftedEnvironment dfix R | cellResidue R x=w.2} := by
      simpa only [Set.preimage,Set.mem_singleton_iff,eq_comm] using
        (measurableSet_singleton (cellResidue R x)).preimage measurable_snd
    have hh := ((measurePreserving_translate (-x)).integrable_comp_of_integrable (ha x hx)).const_mul (U.vertexWeight x)
    rw [shiftedEnvironmentLaw]
    convert (hh.comp_fst (cellShiftLaw R)).indicator hS using 1
    ext w
    simp [Set.indicator,U]
  refine ⟨hI,?_⟩
  rw [shiftedEnvironmentLaw,integral_prod_symm _ hI,integral_cellShift]
  have hθ (θ : CellShift R) :
      (∫ ω,shiftedVertexField a (ω,θ) ∂environmentLaw dfix)=
        ∑ x∈shiftVertexSet R θ,U.vertexWeight x*∫ ω,a ω x ∂environmentLaw dfix := by
    unfold shiftedVertexField
    simp only
    rw [integral_finsetSum]
    · refine sum_congr rfl fun x _=>?_
      rw [integral_const_mul]
      exact congrArg (U.vertexWeight x * ·)
        ((measurePreserving_translate (-x)).integral_comp' (f:=translateMeasurableEquiv (-x)) (fun ω=>a ω x))
    · intro x hx
      exact ((measurePreserving_translate (-x)).integrable_comp_of_integrable (ha x (Finset.mem_filter.mp hx).1)).const_mul _
  simp_rw [hθ,shiftVertexSet,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  change _=∫ ω,U.inner (a ω) 1 ∂environmentLaw dfix
  unfold Box.inner
  simp only [Pi.one_apply,mul_one]
  rw [integral_div,integral_finsetSum _ (fun x hx=>(ha x hx).const_mul _)]
  simp only [integral_const_mul]
  rw [inv_pow,div_eq_mul_inv,mul_comm]
  congr 1
  simp [U,Box.originCube,Box.volume]

namespace Discrete.Box
variable (U : Box 3)
/-- Individual vertex moments follow from the nonnegative weighted cell mean. -/
theorem integrable_vertex_of_integrable_average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hU : 0<U.volume) (A : Ω→Site 3→ℝ) (hA : ∀ x,Measurable fun ω=>A ω x)
    (h0 : ∀ ω x,0≤A ω x) (hI : Integrable (fun ω=>U.inner (A ω) 1) μ)
    (x : Site 3) (hx : x∈U.vertices) : Integrable (fun ω=>A ω x) μ := by
  let c := (U.volume:ℝ)/U.vertexWeight x
  refine (hI.const_mul c).mono' (hA _).aestronglyMeasurable (Eventually.of_forall fun ω=>?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (h0 ω _)]
  have hw := U.vertexWeight_pos x
  have hh := Finset.single_le_sum (s:=U.vertices) (f:=fun y=>U.vertexWeight y*A ω y)
    (fun y _=>mul_nonneg (U.vertexWeight_pos y).le (h0 ω _)) hx
  change A ω x≤c*U.inner (A ω) 1
  unfold c Box.inner
  simp only [Pi.one_apply,mul_one]
  rw [div_mul_div_comm,mul_comm (U.vertexWeight _) (U.volume:ℝ),mul_div_mul_left _ _ (by exact_mod_cast hU.ne')]
  exact (le_div_iff₀ hw).mpr (by simpa only [mul_comm] using hh)
end Discrete.Box

/-- For a zero-boundary potential, there is no square-averaging loss at a shared vertex. -/
theorem shiftedVertexField_sq_eq (u : Environment dfix→Site 3→ℝ)
    (hu : ∀ ω,u ω∈(Box.originCube R).zeroBoundary) (w : ShiftedEnvironment dfix R) :
    shiftedVertexField u w^2=shiftedVertexField (fun ω x=>u ω x^2) w := by
  have he (x) (hx : x∈shiftVertexSet R w.2) := shiftedVertexField_eq_cell u hu w (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  conv_rhs => unfold shiftedVertexField
  simp_rw [Finset.sum_congr rfl (fun x hx=>congrArg (fun a=>(Box.originCube R).vertexWeight x*a^2) (he x hx).symm),
    ← Finset.sum_mul,sum_shiftVertexWeight,one_mul]

end OrientedLines
