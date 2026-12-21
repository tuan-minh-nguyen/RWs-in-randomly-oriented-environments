module

public import OrientedLines.Model.WideOscillation

/-! # Linearity of the projected flux in the reference trial pair -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

/-- Each projected flux entry is a deterministic finite linear combination
of entries on the box. -/
theorem referenceCutFlux_linear_combination (U : Box 3) (x : Lattice) (i : Axis) :
    ∃ c : ↥U.edges → ℝ, ∀ V : Box.EdgeField 3,
      referenceCutFlux U V x i = ∑ e, c e * V e.val.1 e.val.2 := by
  classical
  let L : U.EdgeSpace →ₗ[ℝ] ℝ :=
    { toFun := fun v => U.weightedEdgeExtend (v - U.gradientProjection v) x i
      map_add' := by
        intro u v
        rw [map_add,add_sub_add_comm,map_add]
        rfl
      map_smul' := by
        intro r v
        rw [map_smul,← smul_sub,map_smul]
        rfl }
  let B := EuclideanSpace.basisFun (↥U.edges) ℝ
  have hL (v : U.EdgeSpace) : L v = ∑ e, L (B e) * v e := by
    conv => lhs; rw [← B.sum_repr v,map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  refine ⟨fun e => L (B e) * U.edgeScale e,?_⟩
  intro V
  change L (U.weightedEdgeRestrict V) = _
  rw [hL]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [U.weightedEdgeRestrict_apply,mul_assoc]

/-- Projecting the weighted edge field preserves linearity in the line variables. -/
theorem isLineForm_referenceCutFlux (U : Box 3) (V : Environment dfix → Box.EdgeField 3)
    (hV : ∀ x j, IsLineForm (fun ω => V ω x j)) (x : Lattice) (i : Axis) :
    IsLineForm (fun ω => referenceCutFlux U (V ω) x i) := by
  obtain ⟨c,hc⟩ := referenceCutFlux_linear_combination U x i
  simp_rw [hc]
  exact IsLineForm.finset_sum _ _ (fun e _ => (hV e.val.1 e.val.2).const_mul (c e))

variable (d : ℕ) (U : Box 3) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (p q : Axis → ℝ)

theorem isLineForm_bandFluxField (k : ℕ) (x : Lattice) (j : Axis) :
    IsLineForm (fun ω : Environment d => bandFluxField hs hν p k ω x j) := by
  have hr : 0 < ((2:ℝ)^k)⁻¹ := by positivity
  let K := referenceCutoffs d hs hν hr (2/2^k)
  let P := referenceGradientData d S ν p
  obtain ⟨a,ha⟩ := isLineForm_referenceFlux d hs hν p hr (2/2^k) x j
  exact ⟨a,((ae_referenceFluxLp K P x j).trans
    (coeFn_transLp x (referenceFluxLp K P j))).symm.trans ha⟩

theorem trial_flux_affine (x : Lattice) (j : Axis) :
    IsLineForm (fun ω => (referenceTrialPair d U l (l+n) hs hν p q ω).2 x j -
      Real.sqrt (lineWeights d S ν j) * q j) := by
  simp only [referenceTrialPair,referenceBoundaryPair,Pi.add_apply,constField,
    Finset.sum_apply,add_sub_cancel_left]
  exact IsLineForm.finset_sum _ _ (fun k _ =>
    isLineForm_referenceCutFlux U _ (isLineForm_bandFluxField d hs hν p k) x j)

end OrientedLines
