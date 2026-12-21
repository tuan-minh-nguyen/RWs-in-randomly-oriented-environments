module

public import OrientedLines.Model.PairedCorrector
public import OrientedLines.Model.ShiftedLocalMoments

/-! # Gluing the zero-boundary minimizing potential -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

variable {R : ℕ} [NeZero R]

/-- Two representatives of a vertex in the shifted partition are either the
same vertex of the reference cube or both on its boundary. -/
theorem same_residue_eq_or_boundary {x y : Site 3}
    (hx : x∈(Box.originCube R).vertices) (hy : y∈(Box.originCube R).vertices)
    (hxy : cellResidue R x=cellResidue R y) :
    x=y ∨ (x∈(Box.originCube R).boundary ∧ y∈(Box.originCube R).boundary) := by
  classical
  by_cases h : x=y
  · exact Or.inl h
  right
  have hne : ∃ j : Axis,x j≠y j := by
    by_contra! hh; exact h (funext hh)
  obtain ⟨j,hj⟩ := hne
  have hxj := (Box.originCube R).mem_vertices.mp hx j
  have hyj := (Box.originCube R).mem_vertices.mp hy j
  simp only [Box.originCube,Pi.zero_apply,zero_add] at hxj hyj
  have hh := congrFun hxy j
  change (x j:ZMod R)=(y j:ZMod R) at hh
  have hm := (ZMod.intCast_eq_intCast_iff' (x j) (y j) R).mp hh
  have hcases : (x j=0 ∧ y j=(R:ℤ))∨(x j=(R:ℤ) ∧ y j=0) := by
    by_cases hxR : x j=(R:ℤ)
    · have hyR : y j<(R:ℤ) := by omega
      rw [hxR,Int.emod_self,Int.emod_eq_of_lt hyj.1 hyR] at hm
      exact Or.inr ⟨hxR,hm.symm⟩
    · have hyR : y j=(R:ℤ) := by
        by_contra! h'
        rw [Int.emod_eq_of_lt hxj.1 (by omega),Int.emod_eq_of_lt hyj.1 (by omega)] at hm
        exact hj hm
      rw [hyR,Int.emod_self,Int.emod_eq_of_lt hxj.1 (by omega)] at hm
      exact Or.inl ⟨hm,hyR⟩
  rcases hcases with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨(Box.originCube R).mem_boundary hx ⟨j,Or.inl h1⟩,
      (Box.originCube R).mem_boundary hy ⟨j,Or.inr (by simpa [Box.originCube] using h2)⟩⟩
  · exact ⟨(Box.originCube R).mem_boundary hx ⟨j,Or.inr (by simpa [Box.originCube] using h1)⟩,
      (Box.originCube R).mem_boundary hy ⟨j,Or.inl h2⟩⟩

/-- The stationary value of a cell vertex function. -/
noncomputable def shiftedVertexField (u : Environment dfix→Site 3→ℝ)
    (w : ShiftedEnvironment dfix R) : ℝ :=
  ∑ y∈shiftVertexSet R w.2,(Box.originCube R).vertexWeight y*u (translate (-y) w.1) y

/-- A zero-boundary potential has an unambiguous stationary value, including
when the origin lies on several cells. -/
theorem shiftedVertexField_eq_cell (u : Environment dfix→Site 3→ℝ)
    (hu : ∀ ω,u ω∈(Box.originCube R).zeroBoundary) (w : ShiftedEnvironment dfix R)
    {x : Site 3} (hx : x∈(Box.originCube R).vertices) (hθ : cellResidue R x=w.2) :
    shiftedVertexField u w=u (translate (-x) w.1) x := by
  unfold shiftedVertexField
  have h (y : Site 3) (hy : y∈shiftVertexSet R w.2) :
      u (translate (-y) w.1) y=u (translate (-x) w.1) x := by
    obtain ⟨hy,hres⟩ := Finset.mem_filter.mp hy
    rcases same_residue_eq_or_boundary hy hx (hres.trans hθ.symm) with rfl|⟨hy',hx'⟩
    · rfl
    · rw [(Box.originCube R).eq_zero_of_mem_boundary (hu _) hy',
        (Box.originCube R).eq_zero_of_mem_boundary (hu _) hx']
  simp_rw [Finset.sum_congr rfl (fun y hy=>congrArg (fun a=>(Box.originCube R).vertexWeight y*a) (h y hy)),
    ← Finset.sum_mul,sum_shiftVertexWeight,one_mul]

/-- The vertex corrector extended from the actual minimizing potential. -/
noncomputable def shiftedCorrector (κ : Environment dfix→Site 3→Axis→Axis→ℝ) (P : Datum 3)
    (w : ShiftedEnvironment dfix R) : ℝ :=
  shiftedVertexField (fun ω=>(Box.originCube R).minimisingPotential
    ((Box.originCube R).volume_pos_iff.mpr fun _=>NeZero.pos R) (fun _ _=>zero_lt_one) (κ ω) P) w

/-- Corrected displacement of an oriented edge. -/
noncomputable def shiftedCorrectedGradient (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (P : Datum 3) (w : ShiftedEnvironment dfix R) (i : Axis) : ℝ :=
  P.1 i+shiftedCorrector κ P (shiftedTranslate (unit i) w)-shiftedCorrector κ P w

theorem shiftedCorrectedGradient_eq_cell
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ) (P : Datum 3)
    (w : ShiftedEnvironment dfix R) (i : Axis) {x : Site 3}
    (hx : x∈shiftEdgeSet R w.2 i) :
    shiftedCorrectedGradient κ P w i=
      ((Box.originCube R).minimiser ((Box.originCube R).volume_pos_iff.mpr fun _=>NeZero.pos R)
        (fun _ _=>zero_lt_one) (κ (translate (-x) w.1)) P).1 x i := by
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  let u := fun ω=>(U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ ω) P : Site 3→ℝ)
  have hu (ω : Environment dfix) : u ω∈U.zeroBoundary := (U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ ω) P).property
  obtain ⟨hx,hθ⟩ := Finset.mem_filter.mp hx
  obtain ⟨hx0,hx1⟩ := U.mem_edgeSet_iff.mp hx
  have hθ1 : cellResidue R (x+unit i)=(shiftedTranslate (unit i) w).2 := by simp [shiftedTranslate,hθ]
  have h0 := shiftedVertexField_eq_cell u hu w hx0 hθ
  have h1 := shiftedVertexField_eq_cell u hu (shiftedTranslate (unit i) w) hx1 hθ1
  change shiftedVertexField u w=_ at h0
  change shiftedVertexField u (shiftedTranslate (unit i) w)=_ at h1
  change P.1 i+shiftedVertexField u (shiftedTranslate (unit i) w)-shiftedVertexField u w=_
  rw [h0,h1]
  have htr : translate (-(x+unit i)) (shiftedTranslate (unit i) w).1=translate (-x) w.1 := by
    simp only [shiftedTranslate,translate_translate]
    congr 1; abel
  rw [htr,U.minimiser_fst_eq_potential 0 hU]
  change P.1 i+u (translate (-x) w.1) (x+unit i)-u (translate (-x) w.1) x =
    P.1 i+(u (translate (-x) w.1) (x+unit i)-u (translate (-x) w.1) x)
  ring

/-- Powers of the weighted cell gradient glue to powers of the actual
corrected displacement. -/
theorem shiftedEdgeField_correctedGradient_pow (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (P : Datum 3) (w : ShiftedEnvironment dfix R) (i : Axis) (n : ℕ) :
    shiftedEdgeField (fun ω x j=>((Box.originCube R).minimiser
      ((Box.originCube R).volume_pos_iff.mpr fun _=>NeZero.pos R) (fun _ _=>zero_lt_one)
      (κ ω) P).1 x j ^ n) w i=shiftedCorrectedGradient κ P w i ^ n := by
  unfold shiftedEdgeField
  calc
    _ = ∑ x∈shiftEdgeSet R w.2 i,(Box.originCube R).edgeWeight x i*shiftedCorrectedGradient κ P w i^n := by
      refine Finset.sum_congr rfl fun x hx=>?_
      rw [shiftedCorrectedGradient_eq_cell κ P w i hx]
    _ = _ := by rw [← Finset.sum_mul,sum_shiftEdgeWeight,one_mul]

end OrientedLines
