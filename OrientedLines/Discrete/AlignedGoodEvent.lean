module

public import OrientedLines.Discrete.AlignedCubes

/-! # Measurability of the good event and coarse form bound on aligned rectangles. -/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset MeasureTheory Matrix

variable {d : ℕ} (U : Box d)
variable (N n : Fin d→ℕ) {a : ℕ}
variable (hN : ∀ i,0<N i) (hn : ∀ i,0<n i) (ha : 0<a)
variable (hsize : ∀ i,U.size i=N i*a)
local notation "B" => U.uniformPartition N (fun _=>a) hN (fun _=>ha) hsize

theorem measurable_normalizedCoarseMatrix_norm {Ω : Type*} [MeasurableSpace Ω]
    (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ : Ω→Site d→Fin d→Fin d→ℝ) (s : Fin d→ℝ)
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j) :
    Measurable fun ω=>‖(U.normalizedCoarseMatrix hU hν (κ ω) s).toEuclideanLin.toContinuousLinearMap‖ := by
  classical
  let M : Ω→Matrix (Fin d⊕Fin d) (Fin d⊕Fin d) ℝ := fun ω=>U.normalizedCoarseMatrix hU hν (κ ω) s
  have hm (i j : Fin d⊕Fin d) : Measurable fun ω=>M ω i j := by
    let P := datumEquiv d (Pi.single i 1)
    let Q := datumEquiv d (Pi.single j 1)
    have hc : Measurable fun ω=>U.coarseBil hU (fun _ _=>hν) (κ ω) P Q := by
      have hp := ((U.measurable_coarseForm (fun _ _=>hν.le) hκm (P+Q)).sub
        (U.measurable_coarseForm (fun _ _=>hν.le) hκm P)).sub
        (U.measurable_coarseForm (fun _ _=>hν.le) hκm Q)
      convert hp.const_mul (1/2:ℝ) using 1
      funext ω
      rw [U.coarseBil_polarization]
      simp only [Pi.sub_apply]
      ring
    have hv := (hc.const_mul (normalizationWeight s i)).const_mul (normalizationWeight s j)
    convert hv using 1
    funext ω
    dsimp [M,normalizedCoarseMatrix]
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,coarseMatrix,
      LinearMap.BilinForm.toMatrix'_apply]
    change normalizationWeight s i * U.coarseBil hU (fun _ _=>hν) (κ ω) P Q * normalizationWeight s j = _
    ring
  let T : (Fin d⊕Fin d → Fin d⊕Fin d → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d⊕Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d⊕Fin d)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  let L := T.toContinuousLinearMap
  have hM : Measurable fun ω i j=>M ω i j :=
    measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun j=>hm i j
  exact (L.continuous.measurable.comp hM).norm

/-- The good event is expressed by the finitely many normalized matrix norms. -/
def coarseGoodEvent {Ω : Type*} (ν : ℝ) (hν : 0<ν)
    (κ : Ω→Site d→Fin d→Fin d→ℝ) (s : Fin d→ℝ) (C : ℝ) : Set Ω :=
  {ω | ∀ k : (B).Index,
    ‖(((B).cell k).normalizedCoarseMatrix ((B).cell_volume_pos k) hν (κ ω) s).toEuclideanLin.toContinuousLinearMap‖≤C}

theorem measurableSet_coarseGoodEvent {Ω : Type*} [MeasurableSpace Ω] (ν : ℝ) (hν : 0<ν)
    (κ : Ω→Site d→Fin d→Fin d→ℝ) (s : Fin d→ℝ) (C : ℝ)
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j) :
    MeasurableSet (U.coarseGoodEvent N hN ha hsize ν hν κ s C) := by
  unfold coarseGoodEvent
  rw [show {ω | ∀ k : (B).Index,
    ‖(((B).cell k).normalizedCoarseMatrix ((B).cell_volume_pos k) hν (κ ω) s).toEuclideanLin.toContinuousLinearMap‖≤C}=
    ⋂ k : (B).Index,{ω | ‖(((B).cell k).normalizedCoarseMatrix ((B).cell_volume_pos k) hν (κ ω) s).toEuclideanLin.toContinuousLinearMap‖≤C}
    from by ext ω; simp]
  apply MeasurableSet.iInter
  intro k
  apply measurableSet_le _ measurable_const
  exact ((B).cell k).measurable_normalizedCoarseMatrix_norm ((B).cell_volume_pos k) hν κ s hκm

/-- Coarse form upper bound on any aligned subrectangle on the good event. -/
theorem coarseForm_upper_of_aligned (hn : ∀ i,0<n i) (W : Box d) (hW : ∀ i,W.size i=n i*a)
    (hcorner : ∀ i,∃ k : ℕ,W.corner i=U.corner i+(k:ℤ)*(a:ℤ))
    (hsub : W.vertices⊆U.vertices)
    {ν C : ℝ} (hν : 0<ν) (κ : Site d→Fin d→Fin d→ℝ)
    (s : Fin d→ℝ) (hs : ∀ i,0<s i)
    (hupper : ∀ k : (B).Index,
      ‖(((B).cell k).normalizedCoarseMatrix ((B).cell_volume_pos k) hν κ s).toEuclideanLin.toContinuousLinearMap‖≤C)
    (p q : Fin d→ℝ) :
    W.coarseForm (fun _ _=>ν) κ p q≤C*(∑ i,(s i*p i^2+(s i)⁻¹*q i^2)) := by
  let P := W.uniformPartition n (fun _=>a) hn (fun _=>ha) hW
  have hsW (i : Fin d) : 0<W.size i := by rw [hW]; exact Nat.mul_pos (hn i) ha
  apply P.coarseForm_upper_of_cells hsW (W.volume_pos_iff.mpr hsW) hν κ s _ p q
  intro k p' q'
  obtain ⟨j,hj⟩ := U.sub_uniform_cell_is_global_cell N n hN hn ha hsize W hW hcorner hsub k
  rw [←hj]
  exact ((B).cell j).coarseForm_le_of_normalizedCoarseMatrix_norm_le ((B).cell_volume_pos j) hν κ s hs (hupper j) p' q'

end OrientedLines.Discrete.Box
