module

public import OrientedLines.Discrete.NormalizedUpper

/-! # Aligned cube partitions and the good-event Poincaré estimate. -/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (U : Box d)

/-- A cube aligned with the uniform grid and contained in the large box is one
of the cells of that grid. -/
theorem exists_uniform_cell_of_aligned (n : Fin d→ℕ) {a : ℕ}
    (hn : ∀ i,0<n i) (ha : 0<a) (hsize : ∀ i,U.size i=n i*a)
    (B : Box d) (hB : ∀ i,B.size i=a)
    (hcorner : ∀ i, ∃ k : ℕ,B.corner i=U.corner i+(k:ℤ)*(a:ℤ))
    (hupper : ∀ i,B.corner i+(a:ℤ)≤U.corner i+(U.size i:ℤ)) :
    ∃ k : (U.uniformPartition n (fun _=>a) hn (fun _=>ha) hsize).Index,
      (U.uniformPartition n (fun _=>a) hn (fun _=>ha) hsize).cell k=B := by
  classical
  choose k hk using hcorner
  have hlt (i : Fin d) : k i<n i := by
    have hh := hupper i
    rw [hk i,hsize i] at hh
    have hapos : (0:ℤ)<a := by exact_mod_cast ha
    push_cast at hh
    by_contra h
    have hle : (n i:ℤ)≤k i := by exact_mod_cast (Nat.le_of_not_gt h)
    nlinarith only [hh,hapos,mul_nonneg (sub_nonneg.mpr hle) hapos.le]
  let j : (U.uniformPartition n (fun _=>a) hn (fun _=>ha) hsize).Index := fun i=>⟨k i,hlt i⟩
  refine ⟨j,?_⟩
  have hc : ∀ i,((U.uniformPartition n (fun _=>a) hn (fun _=>ha) hsize).cell j).corner i=B.corner i := by
    intro i
    rw [Partition.uniform_cell_corner]
    exact (hk i).symm
  have hs : ∀ i,((U.uniformPartition n (fun _=>a) hn (fun _=>ha) hsize).cell j).size i=B.size i := by
    intro i
    rw [Partition.uniform_cell_size,hB]
  cases h' : (U.uniformPartition n (fun _=>a) hn (fun _=>ha) hsize).cell j
  cases h'' : B
  simp only [h',h''] at hc hs ⊢
  congr
  · exact funext hc
  · exact funext hs

/-- If a rectangular subcell begins on the global cube grid and has sides
which are multiples of the cube side, its own cubes are global cubes. -/
theorem sub_uniform_cell_is_global_cell (N n : Fin d→ℕ) {a : ℕ}
    (hN : ∀ i,0<N i) (hn : ∀ i,0<n i) (ha : 0<a)
    (hsize : ∀ i,U.size i=N i*a) (W : Box d) (hW : ∀ i,W.size i=n i*a)
    (hcorner : ∀ i,∃ k : ℕ,W.corner i=U.corner i+(k:ℤ)*(a:ℤ))
    (hsub : W.vertices⊆U.vertices)
    (j : (W.uniformPartition n (fun _=>a) hn (fun _=>ha) hW).Index) :
    ∃ k : (U.uniformPartition N (fun _=>a) hN (fun _=>ha) hsize).Index,
      (U.uniformPartition N (fun _=>a) hN (fun _=>ha) hsize).cell k=
        (W.uniformPartition n (fun _=>a) hn (fun _=>ha) hW).cell j := by
  let P := W.uniformPartition n (fun _=>a) hn (fun _=>ha) hW
  let B := P.cell j
  have hB : ∀ i,B.size i=a := Partition.uniform_cell_size n (fun _=>a) hn (fun _=>ha) hW j
  apply U.exists_uniform_cell_of_aligned N hN ha hsize B hB
  · intro i
    obtain ⟨k,hk⟩ := hcorner i
    refine ⟨k+(j i:ℕ),?_⟩
    rw [show B.corner i=W.corner i+(j i:ℕ)*(a:ℤ) from rfl,hk]
    push_cast
    ring
  · intro i
    let x : Site d := fun j=>B.corner j+B.size j
    have hx : x∈B.vertices := B.mem_vertices.mpr (fun j=>⟨by dsimp [x]; omega,le_rfl⟩)
    have hx' := U.mem_vertices.mp (hsub (P.cell_vertices_subset j hx)) i
    simpa only [x,hB] using hx'.2


/-- The anisotropic Poincaré estimate on an aligned subrectangle follows from
the good event on the global cube partition. -/
theorem adjoint_anisotropic_poincare_sq_aligned (N n : Fin d→ℕ) {a : ℕ}
    (hN : ∀ i,0<N i) (hn : ∀ i,0<n i) (ha : 0<a)
    (hsize : ∀ i,U.size i=N i*a) (W : Box d) (hW : ∀ i,W.size i=n i*a)
    (hcorner : ∀ i,∃ k : ℕ,W.corner i=U.corner i+(k:ℤ)*(a:ℤ))
    (hsub : W.vertices⊆U.vertices)
    {ν C ρ : ℝ} (hν : 0<ν) (hC : 0<C) (hρ : 0≤ρ)
    (κ : Site d→Fin d→Fin d→ℝ) (hκ : ∀ x i j,κ x i j= -κ x j i)
    (s : Fin d→ℝ) (hs : ∀ i,0<s i) (hside : ∀ i,(W.size i:ℝ)^2≤ρ*s i)
    (hupper : ∀ k : (U.uniformPartition N (fun _=>a) hN (fun _=>ha) hsize).Index,
      let B := (U.uniformPartition N (fun _=>a) hN (fun _=>ha) hsize).cell k
      ‖(B.normalizedCoarseMatrix ((U.uniformPartition N (fun _=>a) hN (fun _=>ha) hsize).cell_volume_pos k) hν κ s).toEuclideanLin.toContinuousLinearMap‖≤C)
    (z : Site d→ℝ) (hz : ∀ x∈U.interior,U.adjDiv (U.adjointFlux ν κ z) x=0) :
    W.inner (fun x=>z x-W.inner z 1) (fun x=>z x-W.inner z 1)≤
      (7*(d:ℝ)^2*(a:ℝ)^2+12*(d:ℝ)*C*ν*ρ)*W.edgeInner (grad z) (grad z) := by
  let P := W.uniformPartition n (fun _=>a) hn (fun _=>ha) hW
  let B := U.uniformPartition N (fun _=>a) hN (fun _=>ha) hsize
  have hsW (i : Fin d) : 0<W.size i := by rw [hW]; exact Nat.mul_pos (hn i) ha
  apply P.adjoint_anisotropic_poincare_sq ha hsW
    (Partition.uniform_cell_size n (fun _=>a) hn (fun _=>ha) hW)
    hν hC hρ κ hκ s hs hside _ z
  · intro x hx
    rw [U.adjDiv_adjointFlux_subcell W hκ hsub ν z hx]
    exact hz x (U.interior_subset_of_vertices_subset W hsub hx)

  · intro k p q
    obtain ⟨j,hj⟩ := U.sub_uniform_cell_is_global_cell N n hN hn ha hsize W hW hcorner hsub k
    rw [←hj]
    exact (B.cell j).coarseForm_le_of_normalizedCoarseMatrix_norm_le (B.cell_volume_pos j) hν κ s hs (hupper j) p q

end OrientedLines.Discrete.Box
