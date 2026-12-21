module

public import OrientedLines.Model.ReferenceBand
public import OrientedLines.Model.FreeEnergy

/-! # Admissible boundary corrections for the stationary reference pair -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ}


variable (U : Box 3)

/-- The gradient term of the admissible pair at scale ρ. -/
noncomputable def referenceCutGradient (ρ : ℕ) (f : EnvL2 dfix) (ω : Environment dfix) : Box.EdgeField 3 :=
  grad (fun x => U.cubeCutoff ρ x * stationaryField f ω x)

theorem referenceCutGradient_mem (ρ : ℕ) (hρ : 0 < ρ) (f : EnvL2 dfix) (ω : Environment dfix) :
    referenceCutGradient U ρ f ω ∈ U.potZero := by
  apply U.grad_mem_potZero
  intro x hx
  have h : U.cubeCutoff ρ x = 0 := by
    by_contra hn
    apply hx
    apply U.mem_interior.mpr
    intro j
    obtain ⟨h₁,h₂⟩ := U.cubeCutoff_nonzero_interior ρ
      (by exact_mod_cast (show 1 ≤ ρ from hρ)) x hn j
    omega
  exact mul_eq_zero_of_left h _

/-- Projection onto the space of fluxes orthogonal to all gradients in U. -/
noncomputable def referenceCutFlux (V : Box.EdgeField 3) : Box.EdgeField 3 :=
  U.weightedEdgeExtend (U.weightedEdgeRestrict V - U.gradientProjection (U.weightedEdgeRestrict V))

theorem referenceCutFlux_mem (hU : 0 < U.volume) (V : Box.EdgeField 3) :
    referenceCutFlux U V ∈ U.solZero :=
  U.weightedEdgeExtend_mem_solZero_of_orthogonal hU _
    (Submodule.sub_starProjection_mem_orthogonal _)

theorem referenceCutFlux_error (hU : 0 < U.volume) (V : Box.EdgeField 3) :
    U.weightedEdgeRestrict (referenceCutFlux U V - V) =
      -U.gradientProjection (U.weightedEdgeRestrict V) := by
  rw [referenceCutFlux,map_sub,U.weightedEdgeRestrict_weightedEdgeExtend hU]
  abel

/-- The reference trial pair in Step 3 for a finite collection of bands. -/
noncomputable def referenceBoundaryPair (s : Finset ℕ) (p q : Axis → ℝ)
    (f : ℕ → EnvL2 dfix) (V : ℕ → Environment dfix → Box.EdgeField 3) (ω : Environment dfix) :
    EdgePair 3 :=
  (constField p + ∑ k ∈ s, referenceCutGradient U (2^k) (f k) ω,
   constField q + ∑ k ∈ s, referenceCutFlux U (V k ω))

theorem referenceBoundaryPair_admissible (hU : 0 < U.volume) (s : Finset ℕ) (p q : Axis → ℝ)
    (f : ℕ → EnvL2 dfix) (V : ℕ → Environment dfix → Box.EdgeField 3) (ω : Environment dfix) :
    U.IsAdmissible p q (referenceBoundaryPair U s p q f V ω) := by
  simp only [Box.IsAdmissible,referenceBoundaryPair,add_sub_cancel_left]
  exact ⟨U.potZero.sum_mem (fun k _ => referenceCutGradient_mem U _ (by positivity) (f k) ω),
    U.solZero.sum_mem (fun k _ => referenceCutFlux_mem U hU (V k ω))⟩

/-- The boundary error in the norm weighted by the diagonal matrix. -/
noncomputable def referenceGradientError (ρ : ℕ) (a : Axis → ℝ) (f : EnvL2 dfix)
    (ω : Environment dfix) (x : Lattice) (j : Axis) : ℝ :=
  Real.sqrt (a j) * (referenceCutGradient U ρ f ω x j - grad (stationaryField f ω) x j)

theorem referenceGradientError_eq (ρ : ℕ) (a : Axis → ℝ) (f : EnvL2 dfix)
    (ω : Environment dfix) (x : Lattice) (j : Axis) :
    referenceGradientError U ρ a f ω x j = Real.sqrt (a j) *
      ((U.cubeCutoff ρ (x+unit j)-1) * grad (stationaryField f ω) x j +
       (U.cubeCutoff ρ (x+unit j)-U.cubeCutoff ρ x) * stationaryField f ω x) := by
  unfold referenceGradientError referenceCutGradient grad
  ring

theorem referenceGradientError_zero (ρ : ℕ) (hρ : 0 < ρ) (a : Axis → ℝ) (f : EnvL2 dfix)
    (e : Lattice × Axis) (he : e ∈ U.edges) (hn : e ∉ U.boundaryStripEdges (3*ρ))
    (ω : Environment dfix) : referenceGradientError U ρ a f ω e.1 e.2 = 0 := by
  have hfar (j : Axis) : U.corner j + ((3*ρ:ℕ):ℤ) < e.1 j ∧
      e.1 j + ((3*ρ:ℕ):ℤ) < U.corner j + U.size j := by
    have h := fun h : e.1 j ≤ U.corner j+(3*ρ:ℕ) ∨ U.corner j+U.size j ≤ e.1 j+(3*ρ:ℕ) =>
      hn (Finset.mem_filter.2 ⟨he,⟨j,h⟩⟩)
    exact ⟨lt_of_not_ge (fun hj => h (Or.inl hj)),lt_of_not_ge (fun hj => h (Or.inr hj))⟩
  have hx := U.cubeCutoff_eq_one ρ hρ e.1 (fun j => ⟨(hfar j).1.le,(hfar j).2.le⟩)
  have hy : U.cubeCutoff ρ (e.1+unit e.2) = 1 := by
    apply U.cubeCutoff_eq_one ρ hρ
    intro j
    have h := hfar j
    simp only [Pi.add_apply]
    by_cases hj : j = e.2
    · subst j
      rw [unit_self]
      omega
    · rw [unit_of_ne hj]
      omega
  simp [referenceGradientError_eq,hx,hy]

end OrientedLines
