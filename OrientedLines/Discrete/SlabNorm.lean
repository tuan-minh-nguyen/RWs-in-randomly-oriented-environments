module


public import OrientedLines.Discrete.SmoothSlabCutoff
public import OrientedLines.Discrete.UniformRefinement

/-! # Summing the cutoff variance over the refined partition. -/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (U : Box d)
variable (n m r : Fin d→ℕ) (hn : ∀ i,0<n i) (hm : ∀ i,0<m i) (hr : ∀ i,0<r i)
variable (hsize : ∀ i,U.size i=n i*m i*r i)
local notation "S" => U.coarseUniformPartition n m r hn hm hr hsize
local notation "P" => U.fineUniformPartition n m r hn hm hr hsize
local notation "Q" => U.subUniformPartition n m r hn hm hr hsize
local notation "E" => U.uniformRefinementIndex n m r hn hm hr hsize

/-- The volume-weighted sum over the fine partition equals the sum of the
corresponding sums on the slabs. -/
theorem sum_uniformRefinement (F : Box d→ℝ) :
    (∑ j : (P).Index,(P).cellFraction j*F ((P).cell j)) =
    ∑ k : (S).Index,(S).cellFraction k*(∑ j : (Q k).Index,(Q k).cellFraction j*F ((Q k).cell j)) := by
  classical
  rw [←(E).sum_comp (fun j=>(P).cellFraction j*F ((P).cell j)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [U.uniformRefinement_cellFraction n m r hn hm hr hsize k j,
    U.uniformRefinement_cell n m r hn hm hr hsize k j]
  ring

/-- The full variance bound on the fine partition, combining the slab bounds. -/
theorem weightedEdgeSq_cutoff_center_le_energy
    (χ : (S).Index→Site d→ℝ) (z : Site d→ℝ)
    (hχ : ∀ k,χ k∈((S).cell k).zeroBoundary) (s : Fin d→ℝ) (hs : ∀ i,0≤s i)
    {B D T₁ T₂ : ℝ} (hB : 0≤B) (hD : 0≤D)
    (hgrad : ∀ k,∀ e∈((S).cell k).edges,s e.2*(grad (χ k) e.1 e.2)^2≤B)
    (hosc : ∀ k j,∀ e∈((Q k).cell j).edges,
      s e.2*(grad (χ k) e.1 e.2-((Q k).cell j).edgeMean (grad (χ k)) e.2)^2≤D)
    (hvar₁ : ∀ k j,((Q k).cell j).inner (fun y=>z y-((Q k).cell j).inner z 1)
      (fun y=>z y-((Q k).cell j).inner z 1)≤T₁*((Q k).cell j).edgeInner (grad z) (grad z))
    (hvar₂ : ∀ k,((S).cell k).inner (fun y=>z y-((S).cell k).inner z 1)
      (fun y=>z y-((S).cell k).inner z 1)≤T₂*((S).cell k).edgeInner (grad z) (grad z)) :
    (∑ j : (P).Index,(P).cellFraction j*((P).cell j).weightedEdgeSq s
      ((S).cutoffField χ z-constField (((P).cell j).edgeMean ((S).cutoffField χ z))))≤
      (2*d*B*T₁+2*d*D*T₂)*U.edgeInner (grad z) (grad z) := by
  let V := (S).cutoffField χ z
  let F := fun (W : Box d)=>W.weightedEdgeSq s (V-constField (W.edgeMean V))
  change (∑ j : (P).Index,(P).cellFraction j*F ((P).cell j))≤_
  rw [U.sum_uniformRefinement n m r hn hm hr hsize F]
  calc
    _ ≤ ∑ k : (S).Index,(S).cellFraction k*((2*d*B*T₁+2*d*D*T₂)*((S).cell k).edgeInner (grad z) (grad z)) := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      exact Partition.cutoffField_weightedEdgeSq_center_le_energy (S) χ z hχ k (Q k)
        s hs hB hD (hgrad k) (hosc k) (hvar₁ k) (hvar₂ k)
    _ = _ := by
      rw [←(S).sum_cells_edgeInner (grad z) (grad z),Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _=>by unfold Partition.cellFraction; ring

end OrientedLines.Discrete.Box
