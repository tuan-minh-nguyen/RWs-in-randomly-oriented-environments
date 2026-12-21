module

public import OrientedLines.Model.ShiftedCorrector
public import OrientedLines.Model.ShiftedLocalMoments
public import OrientedLines.Model.StreamCoefficients

/-! # Extension of the cell stream operator across cube boundaries -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


variable {R : ℕ} [NeZero R]

private theorem sum_shifted_plaquette {θ : CellShift R} (i j k : Axis) (δ : Site 3)
    (hδ : ∀ y,(y,i,j)∈(Box.originCube R).plaquettes→(y+δ,k)∈(Box.originCube R).edges)
    (f : Site 3→ℝ) :
    (∑ x∈shiftEdgeSet R θ k,if (x-δ,i,j)∈(Box.originCube R).plaquettes then f (x-δ) else 0)=
      ∑ y∈shiftPlaquetteSet R (θ-cellResidue R δ) i j,f y := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun x _=>x-δ)
  · intro x hx
    obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,hθ⟩ := Finset.mem_filter.mp hx
    exact mem_shiftPlaquetteSet.mpr ⟨hp,by rw [sub_eq_add_neg,cellResidue_add,cellResidue_neg,hθ,sub_eq_add_neg]⟩
  · intro x _ y _ h
    exact sub_left_injective h
  · intro y hy
    obtain ⟨hp,hθ⟩ := mem_shiftPlaquetteSet.mp hy
    refine ⟨y+δ,Finset.mem_filter.mpr ⟨?_,?_⟩,by abel⟩
    · apply Finset.mem_filter.mpr
      exact ⟨(Box.originCube R).mem_edgeSet_iff.mpr ((Box.originCube R).mem_edges.mp (hδ y hp)),
        by rw [cellResidue_add,hθ,sub_add_cancel]⟩
    · simpa using hp
  · intro x _
    rfl

private theorem cell_field_at_offset (Q : Environment dfix→Site 3→Axis→ℝ)
    (A : ShiftedEnvironment dfix R→Axis→ℝ)
    (hQ : ∀ w i x,x∈shiftEdgeSet R w.2 i→Q (translate (-x) w.1) x i=A w i)
    (w : ShiftedEnvironment dfix R) (x y : Site 3) (i : Axis)
    (hx : cellResidue R x=w.2) (he : (x+y,i)∈(Box.originCube R).edges) :
    Q (translate (-x) w.1) (x+y) i=A (shiftedTranslate y w) i := by
  have h := hQ (shiftedTranslate y w) i (x+y) (Finset.mem_filter.mpr
    ⟨(Box.originCube R).mem_edgeSet_iff.mpr ((Box.originCube R).mem_edges.mp he),
      by simp [cellResidue_add,hx,shiftedTranslate]⟩)
  simpa only [shiftedTranslate,translate_translate,show -(x+y)+y = -x by abel] using h

private theorem shifted_face_sum (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (Q : Environment dfix→Site 3→Axis→ℝ) (A : ShiftedEnvironment dfix R→Axis→ℝ)
    (hκ : ∀ ω x y i j,κ (translate (-x) ω) (x+y) i j=κ ω y i j)
    (hQ : ∀ w i x,x∈shiftEdgeSet R w.2 i→Q (translate (-x) w.1) x i=A w i)
    (w : ShiftedEnvironment dfix R) (i j k s t : Axis) (δ : Site 3)
    (hδ : ∀ y,(y,i,j)∈(Box.originCube R).plaquettes→(y+δ,k)∈(Box.originCube R).edges)
    (h1 : ∀ y,(y,i,j)∈(Box.originCube R).plaquettes→(y,s)∈(Box.originCube R).edges)
    (h2 : ∀ y,(y,i,j)∈(Box.originCube R).plaquettes→(y+unit t,s)∈(Box.originCube R).edges) :
    (∑ x∈shiftEdgeSet R w.2 k,if (x-δ,i,j)∈(Box.originCube R).plaquettes then
      (Box.originCube R).plaquetteWeight (x-δ) i j *
        κ (translate (-x) w.1) (x-δ) i j *
        (Q (translate (-x) w.1) (x-δ) s+Q (translate (-x) w.1) (x-δ+unit t) s)/4 else 0)=
      if i<j then κ w.1 (-δ) i j*(A (shiftedTranslate (-δ) w) s+
        A (shiftedTranslate (-δ+unit t) w) s)/4 else 0 := by
  classical
  let U := Box.originCube R
  let C := κ w.1 (-δ) i j*(A (shiftedTranslate (-δ) w) s+
        A (shiftedTranslate (-δ+unit t) w) s)/4
  by_cases hij : i<j
  · rw [if_pos hij]
    have hh (x : Site 3) (hx : x∈shiftEdgeSet R w.2 k) :
        (if (x-δ,i,j)∈U.plaquettes then U.plaquetteWeight (x-δ) i j *
          κ (translate (-x) w.1) (x-δ) i j *
          (Q (translate (-x) w.1) (x-δ) s+Q (translate (-x) w.1) (x-δ+unit t) s)/4 else 0)=
        if (x-δ,i,j)∈U.plaquettes then U.plaquetteWeight (x-δ) i j*C else 0 := by
      by_cases hp : (x-δ,i,j)∈U.plaquettes
      · have hθ := (Finset.mem_filter.mp hx).2
        have hA1 := cell_field_at_offset Q A hQ w x (-δ) s hθ (by simpa [sub_eq_add_neg] using h1 (x-δ) hp)
        have hA2 := cell_field_at_offset Q A hQ w x (-δ+unit t) s hθ
          (by simpa [sub_eq_add_neg,add_assoc] using h2 (x-δ) hp)
        rw [if_pos hp,if_pos hp,sub_eq_add_neg,hκ,hA1,add_assoc,hA2]
        dsimp only [C]; ring
      · rw [if_neg hp,if_neg hp]
    change (∑ x∈shiftEdgeSet R w.2 k,_) = C
    rw [Finset.sum_congr rfl hh,sum_shifted_plaquette i j k δ hδ (fun y=>U.plaquetteWeight y i j*C),
      ←Finset.sum_mul,sum_shiftPlaquetteWeight R _ hij,one_mul]
  · rw [if_neg hij]
    exact Finset.sum_eq_zero fun x _=>if_neg fun hp=>hij ((U.mem_plaquettes.mp hp).2.1)

/-- The weighted extension of the cell stream is exactly the full-lattice
stream of the extended field, not a separate approximation. -/
theorem shiftedEdgeField_streamOp_eq (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (Q : Environment dfix→Site 3→Axis→ℝ) (A : ShiftedEnvironment dfix R→Axis→ℝ)
    (hκ : ∀ ω x y i j,κ (translate (-x) ω) (x+y) i j=κ ω y i j)
    (hskew : ∀ ω x i j,κ ω x i j= -κ ω x j i)
    (hQ : ∀ w i x,x∈shiftEdgeSet R w.2 i→Q (translate (-x) w.1) x i=A w i)
    (w : ShiftedEnvironment dfix R) (i : Axis) :
    shiftedEdgeField (fun ω=>(Box.originCube R).streamOp (κ ω) (Q ω)) w i=
      streamFull (κ w.1) (fun x j=>A (shiftedTranslate x w) j) 0 i := by
  classical
  let U := Box.originCube R
  let T := shiftEdgeSet R w.2 i
  change (∑ x∈T,U.edgeWeight x i*U.streamOp (κ (translate (-x) w.1)) (Q (translate (-x) w.1)) x i)=_
  have hw (x : Site 3) : U.edgeWeight x i*U.streamOp (κ (translate (-x) w.1)) (Q (translate (-x) w.1)) x i=
      U.streamNum (κ (translate (-x) w.1)) (Q (translate (-x) w.1)) (x,i) := by
    unfold Box.streamOp
    field_simp [(U.edgeWeight_pos x i).ne']
  simp_rw [hw]
  -- Regroup the four possible incidents of a plaquette.
  simp only [U.streamNum_eq_sum,Finset.sum_filter,faceA,faceB,← mul_div_assoc,
    div_div,show (2:ℝ)*2=4 by norm_num]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [Finset.sum_comm,Finset.sum_comm (s:=T),Finset.sum_comm (s:=T),Finset.sum_comm (s:=T)]
  have hA (j : Axis) := shifted_face_sum κ Q A hκ hQ w i j i j i 0
    (fun y hy=>by simpa using U.mem_edges_of_mem_plaquettes_lowerA hy)
    (fun y hy=>U.mem_edges_of_mem_plaquettes_lowerB hy)
    (fun y hy=>U.mem_edges_of_mem_plaquettes_upperB hy)
  have hB (j : Axis) := shifted_face_sum κ Q A hκ hQ w i j i j i (unit j)
    (fun y hy=>U.mem_edges_of_mem_plaquettes_upperA hy)
    (fun y hy=>U.mem_edges_of_mem_plaquettes_lowerB hy)
    (fun y hy=>U.mem_edges_of_mem_plaquettes_upperB hy)
  have hC (j : Axis) := shifted_face_sum κ Q A hκ hQ w j i i j i 0
    (fun y hy=>by simpa using U.mem_edges_of_mem_plaquettes_lowerB hy)
    (fun y hy=>U.mem_edges_of_mem_plaquettes_lowerA hy)
    (fun y hy=>U.mem_edges_of_mem_plaquettes_upperA hy)
  have hD (j : Axis) := shifted_face_sum κ Q A hκ hQ w j i i j i (unit j)
    (fun y hy=>U.mem_edges_of_mem_plaquettes_upperB hy)
    (fun y hy=>U.mem_edges_of_mem_plaquettes_lowerA hy)
    (fun y hy=>U.mem_edges_of_mem_plaquettes_upperA hy)
  -- Use the strict ordering of the two directions in the cell definition.
  simp only [sub_zero,neg_zero,zero_add,shiftedTranslate_zero] at hA hC
  dsimp only [U,T]
  simp only [hA,hB,hC,hD]
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  unfold streamFull
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _=>?_
  rcases lt_trichotomy i j with hj|rfl|hj
  · simp [hj,not_lt_of_ge hj.le]
    ring
  · have h0 (x : Site 3) : κ w.1 x i i=0 := by linarith only [hskew w.1 x i i]
    simp [h0]
  · simp [hj,not_lt_of_ge hj.le,hskew w.1 _ j i]
    ring

end OrientedLines

