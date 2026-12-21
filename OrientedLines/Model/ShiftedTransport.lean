module

public import OrientedLines.Model.ShiftedVertexMoments
public import OrientedLines.Model.ShiftedDrift
public import OrientedLines.Model.ShiftedDensityInequalities

/-! # Stationary extension of the low-frequency correction current -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


variable {R : ℕ} [NeZero R]

/-- The correction current on an edge of the reference cell. -/
noncomputable def cellTransportCurrent (v : Environment dfix→Axis→ℝ)
    (u : Environment dfix→Site 3→ℝ) (ω : Environment dfix) (x : Site 3) (j : Axis) : ℝ :=
  -v (translate x ω) j*edgeAvg (u ω) x j

/-- The stationary current agrees with every cell representative of the
same edge, including those on shared faces. -/
theorem shiftedTransportCurrent_eq_cell (v : Environment dfix→Axis→ℝ)
    (u : Environment dfix→Site 3→ℝ) (hu : ∀ ω,u ω∈(Box.originCube R).zeroBoundary)
    (w : ShiftedEnvironment dfix R) (j : Axis) {x : Site 3}
    (hx : x∈shiftEdgeSet R w.2 j) :
    shiftedTransportCurrent v (shiftedVertexField u) w j=
      cellTransportCurrent v u (translate (-x) w.1) x j := by
  let U := Box.originCube R
  obtain ⟨hx,hθ⟩ := Finset.mem_filter.mp hx
  obtain ⟨hx0,hx1⟩ := U.mem_edgeSet_iff.mp hx
  have hθ1 : cellResidue R (x+unit j)=(shiftedTranslate (unit j) w).2 := by simp [shiftedTranslate,hθ]
  have h0 := shiftedVertexField_eq_cell u hu w hx0 hθ
  have h1 := shiftedVertexField_eq_cell u hu (shiftedTranslate (unit j) w) hx1 hθ1
  unfold shiftedTransportCurrent cellTransportCurrent edgeAvg
  rw [h0,h1]
  have htr : translate (-(x+unit j)) (shiftedTranslate (unit j) w).1=translate (-x) w.1 := by
    simp only [shiftedTranslate,translate_translate]
    congr 1; abel
  rw [htr,translate_translate,add_neg_cancel,translate_zero]
  ring

theorem shiftedTransportCurrent_sq_eq_shiftedEdgeField (v : Environment dfix→Axis→ℝ)
    (u : Environment dfix→Site 3→ℝ) (hu : ∀ ω,u ω∈(Box.originCube R).zeroBoundary)
    (w : ShiftedEnvironment dfix R) (j : Axis) :
    shiftedTransportCurrent v (shiftedVertexField u) w j^2=
      shiftedEdgeField (fun ω x j=>cellTransportCurrent v u ω x j^2) w j := by
  have he (x) (hx : x∈shiftEdgeSet R w.2 j) := shiftedTransportCurrent_eq_cell v u hu w j hx
  conv_rhs => unfold shiftedEdgeField
  simp_rw [Finset.sum_congr rfl (fun x hx=>congrArg (fun a=>(Box.originCube R).edgeWeight x j*a^2) (he x hx).symm),
    ← Finset.sum_mul,sum_shiftEdgeWeight,one_mul]

/-- The sum of squared current values on all edges incident to the origin. -/
noncomputable def shiftedTransportDensity (v : Environment dfix→Axis→ℝ)
    (u : ShiftedEnvironment dfix R→ℝ) (w : ShiftedEnvironment dfix R) : ℝ :=
  ∑ j : Axis,(shiftedTransportCurrent v u w j^2+
    shiftedTransportCurrent v u (shiftedTranslate (-unit j) w) j^2)

theorem shiftedTransportDensity_eq (v : Environment dfix→Axis→ℝ)
    (u : Environment dfix→Site 3→ℝ) (hu : ∀ ω,u ω∈(Box.originCube R).zeroBoundary)
    (w : ShiftedEnvironment dfix R) :
    shiftedTransportDensity v (shiftedVertexField u) w=
      2*shiftedVertexDensity (fun ω x j=>cellTransportCurrent v u ω x j^2) w := by
  unfold shiftedTransportDensity shiftedVertexDensity
  simp_rw [shiftedTransportCurrent_sq_eq_shiftedEdgeField v u hu]
  ring

end OrientedLines

