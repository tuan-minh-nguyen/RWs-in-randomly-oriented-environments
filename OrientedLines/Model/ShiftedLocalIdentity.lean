module

public import OrientedLines.Model.ShiftedEnvironment

/-! # Extension of cell identities to stationary densities and currents -/

@[expose] public section
open Finset
namespace OrientedLines
open Discrete
variable {dfix R : ℕ}

/-- The weighted sum of translates of a cell edge field at the origin. -/
noncomputable def shiftedEdgeField
    (a : Environment dfix→Site 3→Axis→ℝ) (w : ShiftedEnvironment dfix R) (i : Axis) : ℝ :=
  ∑ x ∈ shiftEdgeSet R w.2 i,(Box.originCube R).edgeWeight x i*a (translate (-x) w.1) x i

/-- The vertex density is the average of the two incident edge contributions
in each direction, as in the local extension formula. -/
noncomputable def shiftedVertexDensity
    (a : Environment dfix→Site 3→Axis→ℝ) (w : ShiftedEnvironment dfix R) : ℝ :=
  (∑ i : Axis, (shiftedEdgeField a w i+shiftedEdgeField a (shiftedTranslate (-unit i) w) i))/2

noncomputable def shiftedDivergence (J : ShiftedEnvironment dfix R→Axis→ℝ)
    (w : ShiftedEnvironment dfix R) : ℝ :=
  ∑ i : Axis,(J (shiftedTranslate (-unit i) w) i-J w i)

private theorem sum_shifted_endpoint (a : Environment dfix→Site 3→Axis→ℝ)
    (w : ShiftedEnvironment dfix R) (h : Site 3→Axis→Site 3)
    (hh : ∀ i x, x∈(Box.originCube R).edgeSet i→h x i∈(Box.originCube R).vertices) :
    (∑ y ∈ shiftVertexSet R w.2, ∑ i : Axis, ∑ x ∈ (Box.originCube R).edgeSet i,
      if h x i=y then (Box.originCube R).edgeWeight x i*a (translate (-y) w.1) x i else 0) =
    ∑ i : Axis, ∑ x ∈ (Box.originCube R).edgeSet i,
      if cellResidue R (h x i)=w.2 then
        (Box.originCube R).edgeWeight x i*a (translate (-(h x i)) w.1) x i else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx=>?_
  rw [Finset.sum_ite_eq]
  simp only [shiftVertexSet,Finset.mem_filter,hh i x hx,true_and]

private theorem sum_shifted_endpoint_out (a : Environment dfix→Site 3→Axis→ℝ)
    (w : ShiftedEnvironment dfix R) :
    (∑ y ∈ shiftVertexSet R w.2, ∑ i : Axis, ∑ x ∈ (Box.originCube R).edgeSet i,
      if x=y then (Box.originCube R).edgeWeight x i*a (translate (-y) w.1) x i else 0) =
    ∑ i : Axis,shiftedEdgeField a w i := by
  rw [sum_shifted_endpoint a w (fun x _=>x)
    (fun i x hx=>((Box.originCube R).mem_edgeSet_iff.mp hx).1)]
  simp only [shiftedEdgeField,shiftEdgeSet,Finset.sum_filter]

private theorem sum_shifted_endpoint_in (a : Environment dfix→Site 3→Axis→ℝ)
    (w : ShiftedEnvironment dfix R) :
    (∑ y ∈ shiftVertexSet R w.2, ∑ i : Axis, ∑ x ∈ (Box.originCube R).edgeSet i,
      if x+unit i=y then (Box.originCube R).edgeWeight x i*a (translate (-y) w.1) x i else 0) =
    ∑ i : Axis,shiftedEdgeField a (shiftedTranslate (-unit i) w) i := by
  rw [sum_shifted_endpoint a w (fun x i=>x+unit i)
    (fun i x hx=>((Box.originCube R).mem_edgeSet_iff.mp hx).2)]
  simp only [shiftedEdgeField,shiftEdgeSet,Finset.sum_filter,shiftedTranslate,cellResidue_add,cellResidue_neg,
    translate_translate,neg_add]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun x _=>?_
  have he : (cellResidue R x+cellResidue R (unit i)=w.2) ↔
      cellResidue R x=w.2 + -cellResidue R (unit i) := by
    rw [← sub_eq_add_neg,eq_sub_iff_add_eq]
  by_cases hh : cellResidue R x+cellResidue R (unit i)=w.2
  · rw [if_pos hh,if_pos (he.mp hh)]
  · rw [if_neg hh,if_neg (fun h=>hh (he.mpr h))]

private theorem volume_mul_local_test (U : Box 3) (hU : 0<U.volume)
    (a : Site 3→Axis→ℝ) (y : Site 3) :
    (U.volume:ℝ)*U.edgeInner (edgeAvg (fun x=>if x=y then 1 else 0)) a =
    ((∑ i : Axis, ∑ x ∈ U.edgeSet i, if x=y then U.edgeWeight x i*a x i else 0)+
      (∑ i : Axis, ∑ x ∈ U.edgeSet i, if x+unit i=y then U.edgeWeight x i*a x i else 0))/2 := by
  classical
  unfold Box.edgeInner
  rw [mul_div_cancel₀ _ (show (U.volume:ℝ)≠0 by exact_mod_cast hU.ne'),
    U.sum_edges (fun x i=>U.edgeWeight x i*edgeAvg (fun x=>if x=y then 1 else 0) x i*a x i)]
  have he (i : Axis) (x : Site 3) :
      U.edgeWeight x i*edgeAvg (fun x=>if x=y then 1 else 0) x i*a x i =
      ((if x=y then U.edgeWeight x i*a x i else 0)+(if x+unit i=y then U.edgeWeight x i*a x i else 0))/2 := by
    simp only [edgeAvg]
    by_cases hx : x=y <;> by_cases hy : x+unit i=y
    · simp only [if_pos hx,if_pos hy]; ring
    · simp only [if_pos hx,if_neg hy]; ring
    · simp only [if_neg hx,if_pos hy]; ring
    · simp only [if_neg hx,if_neg hy]; ring
  simp_rw [he,← Finset.sum_div,Finset.sum_add_distrib]

private theorem volume_mul_local_div (U : Box 3) (hU : 0<U.volume)
    (J : Site 3→Axis→ℝ) (y : Site 3) :
    (U.volume:ℝ)*U.edgeInner (grad (fun x=>if x=y then 1 else 0)) J =
      (∑ i : Axis, ∑ x ∈ U.edgeSet i, if x+unit i=y then U.edgeWeight x i*J x i else 0)-
      (∑ i : Axis, ∑ x ∈ U.edgeSet i, if x=y then U.edgeWeight x i*J x i else 0) := by
  classical
  unfold Box.edgeInner
  rw [mul_div_cancel₀ _ (show (U.volume:ℝ)≠0 by exact_mod_cast hU.ne'),
    U.sum_edges (fun x i=>U.edgeWeight x i*grad (fun x=>if x=y then 1 else 0) x i*J x i)]
  have he (i : Axis) (x : Site 3) :
      U.edgeWeight x i*grad (fun x=>if x=y then 1 else 0) x i*J x i =
      (if x+unit i=y then U.edgeWeight x i*J x i else 0)-
      (if x=y then U.edgeWeight x i*J x i else 0) := by
    simp only [grad]
    by_cases hx : x=y <;> by_cases hy : x+unit i=y
    · simp only [if_pos hx,if_pos hy]; ring
    · simp only [if_pos hx,if_neg hy]; ring
    · simp only [if_neg hx,if_pos hy]; ring
    · simp only [if_neg hx,if_neg hy]; ring
  simp_rw [he,Finset.sum_sub_distrib]

/-- A local weak identity for every vertex test extends to a pointwise
stationary divergence identity, including all boundary edges. -/
theorem shifted_local_identity [NeZero R]
    (a b J : Environment dfix→Site 3→Axis→ℝ)
    (h : ∀ ω η,(Box.originCube R).edgeInner (edgeAvg η) (a ω)=
      (Box.originCube R).edgeInner (edgeAvg η) (b ω)+
        (Box.originCube R).edgeInner (grad η) (J ω))
    (w : ShiftedEnvironment dfix R) :
    shiftedVertexDensity a w = shiftedVertexDensity b w+
      shiftedDivergence (shiftedEdgeField J) w := by
  classical
  let U := Box.originCube R
  have hU : 0<U.volume := U.volume_pos_iff.mpr (fun _=>NeZero.pos R)
  have hh (y : Site 3) := congrArg (fun z : ℝ=>(U.volume:ℝ)*z)
    (h (translate (-y) w.1) (fun x=>if x=y then 1 else 0))
  simp only [mul_add] at hh
  simp_rw [← show U=Box.originCube R from rfl,volume_mul_local_test U hU,volume_mul_local_div U hU] at hh
  have hs := Finset.sum_congr (s₁:=shiftVertexSet R w.2) rfl (fun y _=>hh y)
  simp only [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hs
  rw [sum_shifted_endpoint_out,sum_shifted_endpoint_in,sum_shifted_endpoint_out,sum_shifted_endpoint_in,
    sum_shifted_endpoint_in,sum_shifted_endpoint_out] at hs
  simpa only [shiftedVertexDensity,shiftedDivergence,Finset.sum_add_distrib,Finset.sum_sub_distrib] using hs

end OrientedLines
