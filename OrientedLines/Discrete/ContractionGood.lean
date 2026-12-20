module

public import OrientedLines.Discrete.AdjointLocalScaled
public import OrientedLines.Discrete.AlignedCubes

/-! # Good-event Poincare estimates on the contraction partition. -/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset
variable (U : Box 3)
variable (n m q : Fin 3→ℕ) {a : ℕ} (ha : 0<a)
variable (hn : ∀ i,0<n i) (hm : ∀ i,0<m i) (hq : ∀ i,0<q i)
variable (hsize : ∀ i,U.size i=n i*m i*(q i*a))
local notation "r" => (fun i=>q i*a)
local notation "hr" => (fun i=>Nat.mul_pos (hq i) ha)
local notation "S" => U.coarseUniformPartition n m r hn hm hr hsize
local notation "P" => U.fineUniformPartition n m r hn hm hr hsize
local notation "Q" => U.subUniformPartition n m r hn hm hr hsize
local notation "N" => (fun i=>n i*m i*q i)
local notation "hN" => (fun i=>Nat.mul_pos (Nat.mul_pos (hn i) (hm i)) (hq i))
theorem contraction_cube_grid_size (hsize : ∀ i,U.size i=n i*m i*(q i*a)) (i : Fin 3) : U.size i=n i*m i*q i*a := by
  rw [hsize i,Nat.mul_assoc (n i*m i)]
local notation "hsizeB" => U.contraction_cube_grid_size n m q hsize
local notation "B" => U.uniformPartition N (fun _=>a) hN (fun _=>ha) hsizeB

theorem fineUniformPartition_cell_aligned (j : (P).Index) :
    (∀ i,((P).cell j).size i=q i*a) ∧
    (∀ i,∃ k : ℕ,((P).cell j).corner i=U.corner i+(k:ℤ)*(a:ℤ)) := by
  constructor
  · exact Partition.uniform_cell_size (fun i=>n i*m i) r
      (fun i=>Nat.mul_pos (hn i) (hm i)) hr hsize j
  · intro i
    refine ⟨(j i:ℕ)*q i,?_⟩
    change U.corner i+(j i:ℕ)*(q i*a:ℕ)=_
    push_cast
    ring

theorem coarseUniformPartition_cell_aligned (k : (S).Index) :
    (∀ i,((S).cell k).size i=m i*q i*a) ∧
    (∀ i,∃ j : ℕ,((S).cell k).corner i=U.corner i+(j:ℤ)*(a:ℤ)) := by
  constructor
  · intro i
    rw [show ((S).cell k).size i=m i*(q i*a) from
      Partition.uniform_cell_size n (fun i=>m i*(q i*a)) hn
        (fun i=>Nat.mul_pos (hm i) (hr i)) (fun i=>by rw [hsize i,Nat.mul_assoc]) k i]
    ring
  · intro i
    refine ⟨(k i:ℕ)*m i*q i,?_⟩
    change U.corner i+(k i:ℕ)*(m i*(q i*a):ℕ)=_
    push_cast
    ring

/-- The Poincaré bounds on all the slabs and their fine cells, from one good
event on the aligned cube partition. -/
theorem good_adjoint_poincare_bounds
    {ν sbar C₀ ℓ L : ℝ} (hν : 0<ν) (hsbar : 0<sbar) (hC₀ : 0<C₀)
    (κ : Site 3→Fin 3→Fin 3→ℝ) (hκ : ∀ x i j,κ x i j= -κ x j i)
    (z : Site 3→ℝ) (hz : ∀ x∈U.interior,U.adjDiv (U.adjointFlux ν κ z) x=0)
    (s : Fin 3→ℝ) (hs : ∀ i,0<s i)
    (hsideQ : ∀ i,((q i*a:ℕ):ℝ)^2≤(ℓ^2/sbar)*s i)
    (hsideW : ∀ i,((m i*q i*a:ℕ):ℝ)^2≤(L^2/sbar)*s i)
    (hupper : ∀ k : (B).Index,
      ‖(((B).cell k).normalizedCoarseMatrix ((B).cell_volume_pos k) hν κ s).toEuclideanLin.toContinuousLinearMap‖≤C₀) :
    (∀ k j,((Q k).cell j).inner (fun y=>z y-((Q k).cell j).inner z 1)
      (fun y=>z y-((Q k).cell j).inner z 1)≤
      (63*(a:ℝ)^2+36*C₀*ν*ℓ^2/sbar)*((Q k).cell j).edgeInner (grad z) (grad z)) ∧
    (∀ k,((S).cell k).inner (fun y=>z y-((S).cell k).inner z 1)
      (fun y=>z y-((S).cell k).inner z 1)≤
      (63*(a:ℝ)^2+36*C₀*ν*L^2/sbar)*((S).cell k).edgeInner (grad z) (grad z)) := by
  constructor
  · intro k j
    let f := U.uniformRefinementIndex n m r hn hm hr hsize (k,j)
    have he : (P).cell f=(Q k).cell j := U.uniformRefinement_cell n m r hn hm hr hsize k j
    rw [←he]
    have h := U.fineUniformPartition_cell_aligned n m q ha hn hm hq hsize f
    have hh := U.adjoint_anisotropic_poincare_sq_aligned N q hN hq ha hsizeB ((P).cell f) h.1 h.2
      ((P).cell_vertices_subset f) hν hC₀ (show 0≤ℓ^2/sbar by positivity) κ hκ s hs
      (fun i=>by rw [h.1 i]; exact hsideQ i) hupper z hz
    norm_num at hh
    convert hh using 1; ring
  · intro k
    have h := U.coarseUniformPartition_cell_aligned n m q ha hn hm hq hsize k
    have hh := U.adjoint_anisotropic_poincare_sq_aligned N (fun i=>m i*q i) hN
      (fun i=>Nat.mul_pos (hm i) (hq i)) ha hsizeB ((S).cell k) h.1 h.2
      ((S).cell_vertices_subset k) hν hC₀ (show 0≤L^2/sbar by positivity) κ hκ s hs
      (fun i=>by rw [h.1 i]; exact hsideW i) hupper z hz
    norm_num at hh
    convert hh using 1; ring

end OrientedLines.Discrete.Box
