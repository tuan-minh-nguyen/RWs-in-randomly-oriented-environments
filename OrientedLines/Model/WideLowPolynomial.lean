module

public import OrientedLines.Model.LowCellForms

/-! # Normalized cell polynomials with covariance cancellation -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

open MvPolynomial
open LocalQuadratic

variable {S ν : ℝ}

/-- The six normalized data are polynomials of line variables supported
strictly below the fine cutoff, up to null sets on the transverse tori. -/
theorem HasScaledPolynomial.low {d : ℕ} {hs : 0 < S} {hν : 0 < ν} {l n : ℕ}
    {U Q : Box 3} {p q : Axis → ℝ} {m : ℝ}
    (hQ : 0 < Q.volume) (h : HasScaledPolynomial d hs hν l n U p q Q m) :
    let X := cellDatum (referenceLocalGradient d hs hν l n U p q)
      (referenceLocalResidual d hs hν l n U p q) Q
    0 < m ∧ ∃ (v : Index (↥Q.plaquettes) → lp (fun _ : LineIndex d => ℝ) 2)
      (P : (Axis ⊕ Axis) → MvPolynomial (Index (↥Q.plaquettes)) ℝ),
      (∀ k, ‖v k‖^2 ≤ 1) ∧
      (∀ k b, |v k b| ≤ ((2:ℝ)^l)⁻¹) ∧
      (∀ k (x : Lattice) i j, ⟪v k,streamLineCoeffs (dyadicMultipliers d hs hν l) x i j⟫ = 0) ∧
      (∀ i, (P i).totalDegree ≤ 2) ∧ (∀ i, coeffAbsSum (P i) ≤ S^3) ∧
      ∀ᵐ ω ∂environmentLaw d, ∀ i, X ω i = m * eval (fun k => lineField d (v k) ω) (P i) := by
  intro X
  obtain ⟨hm,v,P,hv,ht,hp,hp',he⟩ := h
  have hlow (k : Index (↥Q.plaquettes)) : v k ∈ lowLineCoeffs d ((2:ℝ)^l) :=
    (referenceForms_low Q d hs hν l n U p q hQ k).normalized_mem _ _
      (ht k).1 (ht k).2
  refine ⟨hm,v,P,hv,?_,?_,hp,hp',he⟩
  · intro k b
    have hnorm : ‖v k‖ ≤ 1 := by nlinarith only [hv k,norm_nonneg (v k)]
    have hR : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
    exact (lowLineCoeffs_abs_le hR (hlow k) b).trans
      ((div_le_div_of_nonneg_right hnorm (by positivity)).trans_eq (one_div _))
  · intro k x i j
    have e : dyadicMultipliers d hs hν l =
        lineCutoffMultipliers (lineStreamDiagonal d S ν) (lineStreamDiagonal_pos hs hν)
          (inv_pos.mpr (show 0 < (2:ℝ)^l by positivity)) := by
      unfold dyadicMultipliers dyadicStreamCutoff
      congr 1
      rw [inv_pow]
    rw [e]
    exact lowLineCoeffs_orthogonal_cutoff (by positivity : 0 < (2:ℝ)^l)
      (lineStreamDiagonal d S ν) (lineStreamDiagonal_pos hs hν) (hlow k) x i j

end OrientedLines
