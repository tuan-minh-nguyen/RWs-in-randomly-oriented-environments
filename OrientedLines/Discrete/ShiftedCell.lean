module

public import OrientedLines.Discrete.ContractionGeometry
public import Mathlib.Data.ZMod.Basic

/-! # The uniformly shifted partition into cubes -/

@[expose] public section
open Finset
namespace OrientedLines.Discrete

/-- The position of the origin modulo the side of a cube. -/
abbrev CellShift (R : ℕ) := Fin 3 → ZMod R

def cellResidue (R : ℕ) (x : Site 3) : CellShift R := fun i=>x i

@[simp] theorem cellResidue_add (R : ℕ) (x y : Site 3) :
    cellResidue R (x+y)=cellResidue R x+cellResidue R y := by
  funext i
  exact Int.cast_add (x i) (y i)

@[simp] theorem cellResidue_neg (R : ℕ) (x : Site 3) :
    cellResidue R (-x) = -cellResidue R x := by
  funext i
  exact Int.cast_neg (x i)

/-- The possible lower endpoints of an edge, expressed in their own cell. -/
noncomputable def shiftEdgeSet (R : ℕ) (θ : CellShift R) (i : Fin 3) : Finset (Site 3) :=
  ((Box.originCube R).edgeSet i).filter fun x=>cellResidue R x=θ

/-- The possible positions of a vertex, expressed in its own cell. -/
noncomputable def shiftVertexSet (R : ℕ) (θ : CellShift R) : Finset (Site 3) :=
  (Box.originCube R).vertices.filter fun x=>cellResidue R x=θ

private theorem lowerInterval_eq_singleton (R : ℕ) [NeZero R] (θ : ZMod R) :
    (Finset.Icc (0:ℤ) ((R:ℤ)-1)).filter (fun t : ℤ=>(t:ZMod R)=θ) = {(θ.val:ℤ)} := by
  have hθ := θ.val_lt
  ext t
  simp only [mem_filter,mem_Icc,mem_singleton]
  constructor
  · rintro ⟨⟨h0,hR⟩,ht⟩
    have hh := ZMod.val_intCast (n:=R) t
    rw [ht,Int.emod_eq_of_lt h0 (by omega)] at hh
    exact hh.symm
  · intro ht
    subst t
    refine ⟨⟨by positivity,by omega⟩,?_⟩
    exact_mod_cast ZMod.natCast_zmod_val θ

private theorem closedInterval_eq (R : ℕ) [NeZero R] (θ : ZMod R) :
    (Finset.Icc (0:ℤ) (R:ℤ)).filter (fun t : ℤ=>(t:ZMod R)=θ) =
      if θ=0 then {0,(R:ℤ)} else {(θ.val:ℤ)} := by
  have hR : 0<R := NeZero.pos R
  have he : Finset.Icc (0:ℤ) (R:ℤ) = insert (R:ℤ) (Finset.Icc 0 ((R:ℤ)-1)) := by
    ext t
    simp only [mem_Icc,mem_insert]
    omega
  rw [he,Finset.filter_insert,lowerInterval_eq_singleton]
  have hh : ((R:ℤ):ZMod R)=0 := by norm_cast; exact ZMod.natCast_self R
  rw [hh]
  by_cases hθ : θ=0
  · subst θ
    simp [Finset.pair_comm]
  · simp [hθ,Ne.symm hθ]

private theorem axisWeight_sum_shift (R : ℕ) [NeZero R] (j : Fin 3) (θ : ZMod R) :
    ∑ t ∈ (Finset.Icc (0:ℤ) (R:ℤ)).filter (fun t : ℤ=>(t:ZMod R)=θ),
      (Box.originCube R).axisWeight j t = 1 := by
  rw [closedInterval_eq]
  have hR : 0<R := NeZero.pos R
  by_cases hθ : θ=0
  · rw [if_pos hθ,Finset.sum_pair (by exact_mod_cast hR.ne'.symm)]
    norm_num [Box.axisWeight,Box.originCube]
  · rw [if_neg hθ,Finset.sum_singleton]
    have hval0 : θ.val≠0 := by
      intro h
      apply hθ
      rw [← ZMod.natCast_zmod_val θ,h,Nat.cast_zero]
    have hval := θ.val_lt
    have hvalR : (θ.val:ℤ)≠R := by omega
    simp only [Box.axisWeight,Box.originCube,Pi.zero_apply,zero_add]
    change (if (θ.val:ℤ)=0 ∨ (θ.val:ℤ)=R then (1:ℝ)/2 else 1)=1
    rw [if_neg (by push Not; exact ⟨by exact_mod_cast hval0,hvalR⟩)]

theorem sum_shiftEdgeWeight (R : ℕ) [NeZero R] (θ : CellShift R) (i : Fin 3) :
    ∑ x ∈ shiftEdgeSet R θ i,(Box.originCube R).edgeWeight x i = 1 := by
  classical
  let U := Box.originCube R
  let S := fun j : Fin 3=> (if j=i then Finset.Icc (0:ℤ) ((R:ℤ)-1)
      else Finset.Icc (0:ℤ) (R:ℤ)).filter fun t : ℤ=>(t:ZMod R)=θ j
  have hS : shiftEdgeSet R θ i = Fintype.piFinset S := by
    unfold shiftEdgeSet
    rw [Box.edgeSet_eq]
    ext x
    simp only [mem_filter,Fintype.mem_piFinset,S]
    rw [funext_iff]
    simp only [← forall_and]
    simp [Box.originCube,cellResidue]
  have hw (x : Site 3) :
      U.edgeWeight x i = ∏ j, (if j=i then (1:ℝ) else U.axisWeight j (x j)) := by
    rw [Box.edgeWeight,← Finset.prod_compl_mul_prod ({i}:Finset (Fin 3)),
      Finset.prod_singleton,if_pos rfl,mul_one]
    exact Finset.prod_congr rfl fun j hj=>by
      rw [if_neg (by simpa using hj),Box.faceWeight_eq_axisWeight]
  change ∑ x ∈ shiftEdgeSet R θ i,U.edgeWeight x i=1
  rw [hS,Finset.sum_congr rfl (fun x _=>hw x),← Finset.prod_univ_sum S (fun j (t:ℤ)=>if j=i then (1:ℝ) else U.axisWeight j t)]
  apply Finset.prod_eq_one
  intro j _
  by_cases hj : j=i
  · subst j
    simp [S,lowerInterval_eq_singleton]
  · simp only [if_neg hj,S]
    exact axisWeight_sum_shift R j (θ j)

theorem sum_shiftVertexWeight (R : ℕ) [NeZero R] (θ : CellShift R) :
    ∑ x ∈ shiftVertexSet R θ,(Box.originCube R).vertexWeight x = 1 := by
  classical
  let U := Box.originCube R
  let S := fun j : Fin 3=>(Finset.Icc (0:ℤ) (R:ℤ)).filter fun t : ℤ=>(t:ZMod R)=θ j
  have hS : shiftVertexSet R θ=Fintype.piFinset S := by
    ext x
    simp only [shiftVertexSet,mem_filter,Fintype.mem_piFinset,S,Box.mem_vertices,Finset.mem_Icc]
    rw [funext_iff]
    simp [Box.originCube,← forall_and,cellResidue]
  change ∑ x ∈ shiftVertexSet R θ,U.vertexWeight x=1
  rw [hS,Finset.sum_congr rfl (fun x _=>show U.vertexWeight x=∏ j,U.axisWeight j (x j) from rfl),
    ← Finset.prod_univ_sum]
  exact Finset.prod_eq_one fun j _=>axisWeight_sum_shift R j (θ j)

/-- The possible lower corners of a plaquette in the shifted partition. -/
noncomputable def shiftPlaquetteSet (R : ℕ) (θ : CellShift R) (i j : Fin 3) : Finset (Site 3) :=
  ((Box.originCube R).vertices).filter fun x=>
    (x,i,j)∈(Box.originCube R).plaquettes ∧ cellResidue R x=θ

theorem mem_shiftPlaquetteSet {R : ℕ} {θ : CellShift R} {i j : Fin 3} {x : Site 3} :
    x∈shiftPlaquetteSet R θ i j ↔ (x,i,j)∈(Box.originCube R).plaquettes ∧ cellResidue R x=θ := by
  constructor
  · exact fun h=>(Finset.mem_filter.mp h).2
  · exact fun h=>Finset.mem_filter.mpr ⟨((Box.originCube R).mem_plaquettes.mp h.1).1,h⟩

/-- The weights of all cells containing the same plaquette sum to one. -/
theorem sum_shiftPlaquetteWeight (R : ℕ) [NeZero R] (θ : CellShift R) {i j : Fin 3}
    (hij : i<j) : ∑ x∈shiftPlaquetteSet R θ i j,(Box.originCube R).plaquetteWeight x i j=1 := by
  classical
  let U := Box.originCube R
  let S := fun k : Fin 3=>(if k=i ∨ k=j then Finset.Icc (0:ℤ) ((R:ℤ)-1)
      else Finset.Icc (0:ℤ) (R:ℤ)).filter fun t : ℤ=>(t:ZMod R)=θ k
  have hS : shiftPlaquetteSet R θ i j=Fintype.piFinset S := by
    ext x
    rw [mem_shiftPlaquetteSet,U.mem_plaquettes,Fintype.mem_piFinset]
    simp only [U,Box.mem_vertices,Box.originCube,Pi.zero_apply,zero_add,Pi.add_apply,hij,true_and,
      funext_iff,cellResidue,S,Finset.mem_filter,← forall_and]
    apply forall_congr'
    intro k
    by_cases hi : k=i
    · subst k
      simp [unit_self,unit_of_ne hij.ne,Finset.mem_Icc]
      omega
    · by_cases hj : k=j
      · subst k
        simp [unit_self,unit_of_ne hij.ne.symm,Finset.mem_Icc]
        omega
      · simp [hi,hj,unit_of_ne,Finset.mem_Icc]
  have hw (x : Site 3) :
      U.plaquetteWeight x i j=∏ k, (if k=i ∨ k=j then (1:ℝ) else U.axisWeight k (x k)) := by
    rw [Box.plaquetteWeight,← Finset.prod_compl_mul_prod ({i,j}:Finset (Fin 3))]
    have hv : ∏ k∈({i,j}:Finset (Fin 3)), (if k=i ∨ k=j then (1:ℝ) else U.axisWeight k (x k))=1 := by
      apply Finset.prod_eq_one
      intro k hk
      rw [if_pos (by simpa using hk)]
    rw [hv,mul_one]
    exact Finset.prod_congr rfl fun k hk=>by
      rw [if_neg (by simpa using hk),Box.faceWeight_eq_axisWeight]
  change ∑ x∈shiftPlaquetteSet R θ i j,U.plaquetteWeight x i j=1
  rw [hS,Finset.sum_congr rfl (fun x _=>hw x),← Finset.prod_univ_sum S
    (fun k (t:ℤ)=>if k=i ∨ k=j then (1:ℝ) else U.axisWeight k t)]
  apply Finset.prod_eq_one
  intro k _
  by_cases hk : k=i ∨ k=j
  · simp [S,hk,lowerInterval_eq_singleton]
  · simp only [S,if_neg hk]
    exact axisWeight_sum_shift R k (θ k)

end OrientedLines.Discrete
