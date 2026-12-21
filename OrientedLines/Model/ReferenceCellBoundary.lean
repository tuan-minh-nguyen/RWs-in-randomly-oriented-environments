module

public import OrientedLines.Model.StreamBoundary

/-! # Restricting the full stream to one cell in Lemma 4.6 -/

@[expose] public section
namespace OrientedLines.Discrete.Box
open Finset
variable (U : Box 3)

/-- The difference of the incident plaquette weights, relative to the edge
weight. Only plaquettes incident to the edge contribute. -/
noncomputable def streamBoundaryFactor (x y : Site 3) (i j : Fin 3) : ℝ :=
  if y = x ∨ y = x-unit j then 1 - 2*U.streamWeight x y i j else 0

theorem streamBoundaryFactor_abs_le (x y : Site 3) (i j : Fin 3) :
    |U.streamBoundaryFactor x y i j| ≤ 1 := by
  unfold streamBoundaryFactor
  split
  · rename_i h
    have ht : U.streamWeight x y i j ∈ Set.Icc (0:ℝ) 1 := by
      rcases h with rfl|rfl
      · exact U.streamWeight_self_mem_Icc _ _ _
      · exact U.streamWeight_sub_mem_Icc _ _ _
    exact abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  · norm_num

private theorem streamNum_pair (κ : Site 3 → Fin 3 → Fin 3 → ℝ)
    (hκ : ∀ x i j, κ x i j = -κ x j i) (F : Site 3 → Fin 3 → ℝ) (z : Site 3) (i j : Fin 3) :
    (if (z,i,j) ∈ U.plaquettes then U.plaquetteWeight z i j * κ z i j * faceB F z i j/2 else 0) -
    (if (z,j,i) ∈ U.plaquettes then U.plaquetteWeight z j i * κ z j i * faceA F z j i/2 else 0) =
      U.retainedPlaquetteWeight z i j * κ z i j * faceB F z i j/2 := by
  rw [U.plaquetteWeight_swap z i j,hκ z j i,retainedPlaquetteWeight,
    show faceA F z j i = faceB F z i j from rfl]
  by_cases ha : (z,i,j) ∈ U.plaquettes
  · have hb : (z,j,i) ∉ U.plaquettes := fun hb =>
      (not_lt_of_gt (U.mem_plaquettes.1 ha).2.1) (U.mem_plaquettes.1 hb).2.1
    simp [ha,hb]
  · by_cases hb : (z,j,i) ∈ U.plaquettes
    · simp [ha,hb]
      ring
    · simp [ha,hb]

theorem streamFull_sub_streamOp (κ : Site 3 → Fin 3 → Fin 3 → ℝ)
    (hκ : ∀ x i j, κ x i j = -κ x j i) (F : Site 3 → Fin 3 → ℝ)
    (x : Site 3) (i : Fin 3) :
    streamFull κ F x i - U.streamOp κ F x i =
      streamFull (fun y k j => U.streamBoundaryFactor x y k j * κ y k j) F x i := by
  classical
  rw [streamOp,U.streamNum_eq_sum]
  simp only [Finset.sum_filter,streamFull]
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    Finset.sum_div,Finset.sum_div,Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hregroup (a b c e : ℝ) : a+b-c-e = (a-c)+(b-e) := by ring
  rw [hregroup,U.streamNum_pair κ hκ F x i j,U.streamNum_pair κ hκ F (x-unit j) i j]
  simp only [streamBoundaryFactor,or_true,true_or,if_true,streamWeight,faceB]
  ring

theorem streamFull_sub_streamOp_zero (κ : Site 3 → Fin 3 → Fin 3 → ℝ)
    (hκ : ∀ x i j, κ x i j = -κ x j i) (F : Site 3 → Fin 3 → ℝ)
    (e : Site 3 × Fin 3) (he : e ∈ U.edges) (hne : e ∉ U.boundaryStripEdges 1) :
    streamFull κ F e.1 e.2 - U.streamOp κ F e.1 e.2 = 0 := by
  have hx : e.1 ∈ U.interior := by
    rw [U.mem_interior]
    intro i
    constructor
    · by_contra! h
      exact hne (mem_filter.2 ⟨he,⟨i,Or.inl (by omega)⟩⟩)
    · by_contra! h
      exact hne (mem_filter.2 ⟨he,⟨i,Or.inr (by omega)⟩⟩)
  exact sub_eq_zero.mpr (U.streamOp_eq_streamFull_of_interior hx e.2 (Or.inl rfl) κ hκ F).symm

end OrientedLines.Discrete.Box
