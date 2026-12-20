module

public import OrientedLines.Discrete.SlabGeometry
public import OrientedLines.Discrete.SlabNorm

/-! # Weighted estimates for the product cutoff. -/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (U : Box d)

theorem weighted_grad_slabCutoff_sq_le {C B : ℝ} (hC : 0≤C)
    (hder : ∀ x,|deriv slabProfile x|≤C)
    (s : Fin d→ℝ) (hs : ∀ i,0≤s i) (hB : ∀ i,s i/(U.size i:ℝ)^2≤B)
    (x : Site d) (i : Fin d) (hi : 0<U.size i) :
    s i*(grad U.slabCutoff x i)^2≤C^2*B := by
  have h := U.abs_grad_slabCutoff_le hC hder x i hi
  have hsiz : (0:ℝ)<U.size i := by exact_mod_cast hi
  have hsq : (grad U.slabCutoff x i)^2≤(C/(U.size i:ℝ))^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc
    _ ≤ s i*(C/(U.size i:ℝ))^2 := mul_le_mul_of_nonneg_left hsq (hs i)
    _ = C^2*(s i/(U.size i:ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB i) (sq_nonneg _)

theorem weighted_grad_slabCutoff_sub_edgeMean_sq_le (Q : Box d)
    (hsize : ∀ j,0<Q.size j) {C ρ B : ℝ} (hC : 0≤C) (hρ : 0≤ρ)
    (hder : ∀ x,|deriv slabProfile x|≤C) (hder₂ : ∀ x,|deriv (deriv slabProfile) x|≤C)
    (s : Fin d→ℝ) (hs : ∀ i,0≤s i) (hB : ∀ i,s i/(U.size i:ℝ)^2≤B)
    (x : Site d) (i : Fin d) (hx : (x,i)∈Q.edges) (hi : 0<U.size i)
    (hq : ∀ j,(Q.size j:ℝ)/(U.size j:ℝ)≤ρ) :
    s i*(grad U.slabCutoff x i-Q.edgeMean (grad U.slabCutoff) i)^2≤
      (C*(1+(d:ℝ)*C)*ρ)^2*B := by
  have h := U.abs_grad_slabCutoff_sub_edgeMean_le Q hsize hC hρ hder hder₂ x i hx hi hq
  have hsq : (grad U.slabCutoff x i-Q.edgeMean (grad U.slabCutoff) i)^2≤
      ((C*(1+(d:ℝ)*C)*ρ)/(U.size i:ℝ))^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc
    _ ≤ s i*((C*(1+(d:ℝ)*C)*ρ)/(U.size i:ℝ))^2 := mul_le_mul_of_nonneg_left hsq (hs i)
    _ = (C*(1+(d:ℝ)*C)*ρ)^2*(s i/(U.size i:ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB i) (sq_nonneg _)

variable (n m r : Fin d→ℕ) (hn : ∀ i,0<n i) (hm : ∀ i,0<m i) (hr : ∀ i,0<r i)
variable (hsize : ∀ i,U.size i=n i*m i*r i)
local notation "S" => U.coarseUniformPartition n m r hn hm hr hsize
local notation "P" => U.fineUniformPartition n m r hn hm hr hsize
local notation "Q" => U.subUniformPartition n m r hn hm hr hsize

/-- The weighted cutoff norm and weighted fine-cell variance, with the
constants from the actual slab profile. -/
theorem slabCutoffs_weightedEdgeSq_bounds (z : Site d→ℝ)
    (s : Fin d→ℝ) (hs : ∀ i,0≤s i)
    {C ρ B T₁ T₂ : ℝ} (hC : 0≤C) (hρ : 0≤ρ) (hB : 0≤B)
    (hder : ∀ x,|deriv slabProfile x|≤C) (hder₂ : ∀ x,|deriv (deriv slabProfile) x|≤C)
    (hweight : ∀ k i,s i/((S).cell k).size i^2≤B)
    (hratio : ∀ k j i,(((Q k).cell j).size i:ℝ)/(((S).cell k).size i:ℝ)≤ρ)
    (hvar₁ : ∀ k j,((Q k).cell j).inner (fun y=>z y-((Q k).cell j).inner z 1)
      (fun y=>z y-((Q k).cell j).inner z 1)≤T₁*((Q k).cell j).edgeInner (grad z) (grad z))
    (hvar₂ : ∀ k,((S).cell k).inner (fun y=>z y-((S).cell k).inner z 1)
      (fun y=>z y-((S).cell k).inner z 1)≤T₂*((S).cell k).edgeInner (grad z) (grad z)) :
    U.weightedEdgeSq s ((S).cutoffField (S).slabCutoffs z)≤
      d*(C^2*B)*T₂*U.edgeInner (grad z) (grad z) ∧
    (∑ j : (P).Index,(P).cellFraction j*((P).cell j).weightedEdgeSq s
      ((S).cutoffField (S).slabCutoffs z-constField (((P).cell j).edgeMean ((S).cutoffField (S).slabCutoffs z))))≤
      (2*d*(C^2*B)*T₁+2*d*((C*(1+(d:ℝ)*C)*ρ)^2*B)*T₂)*U.edgeInner (grad z) (grad z) := by
  have hgrad (k : (S).Index) (e : Site d×Fin d) (_ : e∈((S).cell k).edges) :
      s e.2*(grad ((S).slabCutoffs k) e.1 e.2)^2≤C^2*B := by
    exact ((S).cell k).weighted_grad_slabCutoff_sq_le hC hder s hs (hweight k) e.1 e.2 ((S).cell_size_pos k e.2)
  constructor
  · exact (S).cutoffField_weightedEdgeSq_le_energy (S).slabCutoffs z (S).slabCutoffs_mem_zeroBoundary s
      (mul_nonneg (sq_nonneg _) hB) hgrad hvar₂
  · apply U.weightedEdgeSq_cutoff_center_le_energy n m r hn hm hr hsize (S).slabCutoffs z
      (S).slabCutoffs_mem_zeroBoundary s hs (mul_nonneg (sq_nonneg _) hB)
      (mul_nonneg (sq_nonneg _) hB) hgrad _ hvar₁ hvar₂
    intro k j e he
    exact ((S).cell k).weighted_grad_slabCutoff_sub_edgeMean_sq_le ((Q k).cell j)
      ((Q k).cell_size_pos j) hC hρ hder hder₂ s hs (hweight k) e.1 e.2 he
      ((S).cell_size_pos k e.2) (hratio k j)

end OrientedLines.Discrete.Box
