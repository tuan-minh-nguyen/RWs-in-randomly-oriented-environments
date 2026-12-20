module


public import OrientedLines.Discrete.UniformPartition
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Refinement of aligned uniform partitions. -/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (U : Box d)
variable (n m r : Fin d→ℕ) (hn : ∀ i,0<n i) (hm : ∀ i,0<m i) (hr : ∀ i,0<r i)
variable (hsize : ∀ i,U.size i=n i*m i*r i)

/-- A uniform partition with each slab comprising m_i fine intervals on axis i. -/
def coarseUniformPartition : Partition U :=
  U.uniformPartition n (fun i=>m i*r i) hn (fun i=>Nat.mul_pos (hm i) (hr i))
    (fun i=>by rw [hsize i,Nat.mul_assoc])

/-- The fine partition of the whole rectangle. -/
def fineUniformPartition : Partition U :=
  U.uniformPartition (fun i=>n i*m i) r (fun i=>Nat.mul_pos (hn i) (hm i)) hr hsize

/-- The fine cells inside one of the coarse cells. -/
noncomputable def subUniformPartition (k : (U.coarseUniformPartition n m r hn hm hr hsize).Index) :
    Partition ((U.coarseUniformPartition n m r hn hm hr hsize).cell k) :=
  ((U.coarseUniformPartition n m r hn hm hr hsize).cell k).uniformPartition m r hm hr
    (Partition.uniform_cell_size n (fun i=>m i*r i) hn (fun i=>Nat.mul_pos (hm i) (hr i))
      (fun i=>by rw [hsize i,Nat.mul_assoc]) k)

/-- The fine index is the combination of the coarse index and the index
inside that coarse cell. -/
def uniformRefinementIndex :
    (U.coarseUniformPartition n m r hn hm hr hsize).Index × (∀ i : Fin d,Fin (m i)) ≃
      (U.fineUniformPartition n m r hn hm hr hsize).Index where
  toFun k := fun i=>finProdFinEquiv (k.1 i,k.2 i)
  invFun j := (fun i=>(finProdFinEquiv.symm (j i)).1,fun i=>(finProdFinEquiv.symm (j i)).2)
  left_inv k := by
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (k.1 i,k.2 i))
    · exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k.1 i,k.2 i))
  right_inv j := by
    funext i
    exact finProdFinEquiv.apply_symm_apply (j i)

theorem uniformRefinement_cell (k : (U.coarseUniformPartition n m r hn hm hr hsize).Index)
    (j : ∀ i : Fin d,Fin (m i)) :
    (U.fineUniformPartition n m r hn hm hr hsize).cell
      (U.uniformRefinementIndex n m r hn hm hr hsize (k,j))=
      (U.subUniformPartition n m r hn hm hr hsize k).cell j := by
  let P := U.fineUniformPartition n m r hn hm hr hsize
  let S := U.coarseUniformPartition n m r hn hm hr hsize
  let Q := U.subUniformPartition n m r hn hm hr hsize k
  let idx := U.uniformRefinementIndex n m r hn hm hr hsize (k,j)
  have hb : ∀ i,(P.cell idx).corner i=(Q.cell j).corner i := by
    intro i
    change U.corner i+(((j i:ℕ)+m i*(k i:ℕ)):ℕ)*(r i:ℤ)=
      U.corner i+(k i:ℕ)*((m i*r i:ℕ):ℤ)+(j i:ℕ)*(r i:ℤ)
    push_cast
    ring
  have hs : ∀ i,(P.cell idx).size i=(Q.cell j).size i := by
    intro i
    exact (Partition.uniform_cell_size (fun i=>n i*m i) r (fun i=>Nat.mul_pos (hn i) (hm i)) hr hsize idx i).trans
      (Partition.uniform_cell_size m r hm hr
        (Partition.uniform_cell_size n (fun i=>m i*r i) hn (fun i=>Nat.mul_pos (hm i) (hr i))
          (fun i=>by rw [hsize i,Nat.mul_assoc]) k) j i).symm
  cases h₁ : P.cell idx
  cases h₂ : Q.cell j
  simp only [h₁,h₂] at hb hs ⊢
  congr
  · exact funext hb
  · exact funext hs

theorem uniformRefinement_cellFraction
    (k : (U.coarseUniformPartition n m r hn hm hr hsize).Index)
    (j : ∀ i : Fin d,Fin (m i)) :
    (U.fineUniformPartition n m r hn hm hr hsize).cellFraction
      (U.uniformRefinementIndex n m r hn hm hr hsize (k,j))=
      (U.coarseUniformPartition n m r hn hm hr hsize).cellFraction k*
        (U.subUniformPartition n m r hn hm hr hsize k).cellFraction j := by
  unfold Partition.cellFraction
  rw [U.uniformRefinement_cell n m r hn hm hr hsize]
  have hv : ((U.coarseUniformPartition n m r hn hm hr hsize).cell k).volume≠0 :=
    Nat.ne_of_gt ((U.coarseUniformPartition n m r hn hm hr hsize).cell_volume_pos k)
  field_simp [show (((U.coarseUniformPartition n m r hn hm hr hsize).cell k).volume:ℝ)≠0 from by exact_mod_cast hv]

end OrientedLines.Discrete.Box
