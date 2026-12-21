module

public import OrientedLines.Model.ReferenceCellIntegrals

/-! # Comparison of the trial flux on a cell with the stationary flux -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (U : Box 3) (p q : Axis → ℝ)

noncomputable def referenceFluxError (Q : Box 3) (ω : Environment d) (x : Lattice) (i : Axis) : ℝ :=
  let z := referenceTrialPair d U l (l+n) hs hν p q ω
  let z₀ := dyadicReferencePair d l (l+n) hs hν p q ω
  let κ := multiplierPlaquette (referenceStream d hs hν l n) ω
  (Real.sqrt (lineWeights d S ν i))⁻¹ *
    ((z.2 x i - Q.streamOp κ z.1 x i) - (z₀.2 x i - streamFull κ z₀.1 x i))

theorem referenceFluxError_eq (Q : Box 3) (ω : Environment d) :
    referenceFluxError d hs hν l n U p q Q ω =
      Box.mulHom (fun _ i => (Real.sqrt (lineWeights d S ν i))⁻¹)
        (referenceDeltaFlux d hs hν l n U p q ω) -
      referenceLocalStreamError d hs hν l n U p q Q ω +
      referenceCellDifference Q d hs hν l n p q ω := by
  let z := referenceTrialPair d U l (l+n) hs hν p q ω
  let z₀ := dyadicReferencePair d l (l+n) hs hν p q ω
  let κ := multiplierPlaquette (referenceStream d hs hν l n) ω
  have he := Q.streamOp_add κ (z.1 - z₀.1) z₀.1
  rw [sub_add_cancel] at he
  funext x i
  simp only [referenceFluxError,referenceLocalStreamError,referenceCellDifference,
    referenceDeltaF,referenceDeltaFlux,Box.mulHom_apply,Pi.add_apply,Pi.sub_apply]
  unfold z z₀ κ at he
  simp only [he,Pi.add_apply]
  ring

theorem memLp_referenceFluxError (hd : d = 2 ∨ d = 3) (Q : Box 3) (x : Lattice) (i : Axis) :
    MemLp (fun ω => referenceFluxError d hs hν l n U p q Q ω x i) 2 (environmentLaw d) := by
  simp_rw [referenceFluxError_eq]
  exact (((memLp_referenceDeltaFlux d hs hν l n U p q x i).const_mul _).sub
    (memLp_referenceLocalStreamError d hs hν l n U p q Q x i)).add
    (reference_cell_edge_estimate Q d hs hν l n p q hd x i).1

include hν in
private theorem normalized_flux_le (hS : ν ≤ S) (Q : Box 3) (B : Box.EdgeField 3) :
    let A := Box.mulHom (fun _ i => (Real.sqrt (lineWeights d S ν i))⁻¹) B
    Q.edgeInner A A ≤ Q.edgeInner B B / ν := by
  intro A
  unfold Box.edgeInner
  rw [div_right_comm _ (Q.volume:ℝ) ν]
  conv_rhs => lhs; rw [Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun e _ => ?_
  have ha : ν ≤ lineWeights d S ν e.2 := by unfold lineWeights; split <;> first | assumption | exact le_rfl
  have hh := Q.edgeWeight_pos e.1 e.2
  simp only [A,Box.mulHom_apply,mul_assoc,← sq,mul_pow,inv_pow,Real.sq_sqrt (hν.le.trans ha)]
  rw [← div_eq_inv_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) hν ha

include hν in
private theorem three_flux_terms (hS : ν ≤ S) (Q : Box 3) (B G D : Box.EdgeField 3) :
    let A := Box.mulHom (fun _ i => (Real.sqrt (lineWeights d S ν i))⁻¹) B
    Q.edgeInner (A-G+D) (A-G+D) ≤
      4 * (Q.edgeInner B B / ν + Q.edgeInner G G + Q.edgeInner D D) := by
  intro A
  have h := Q.edgeInner_add_self_young 1 one_pos (A-G) D
  rw [inv_one] at h
  have hA : Q.edgeInner A A ≤ Q.edgeInner B B / ν := normalized_flux_le d hν hS Q B
  linarith only [h,hA,Q.edgeInner_sub_self_le A G,Q.edgeInner_self_nonneg D]

theorem reference_cell_error (hS : ν ≤ S) (hd : d = 2 ∨ d = 3) (Q : Box 3) :
    let E := referenceFluxError d hs hν l n U p q Q
    let B := referenceDeltaFlux d hs hν l n U p q
    let G := referenceLocalStreamError d hs hν l n U p q Q
    let D := referenceCellDifference Q d hs hν l n p q
    (∫ ω, Q.edgeInner (E ω) (E ω) ∂environmentLaw d) ≤
      4 * ((∫ ω, Q.edgeInner (B ω) (B ω) ∂environmentLaw d)/ν +
        (∫ ω, Q.edgeInner (G ω) (G ω) ∂environmentLaw d) +
        ∫ ω, Q.edgeInner (D ω) (D ω) ∂environmentLaw d) := by
  intro E B G D
  have hi := (Q.integrable_edgeInner_self_of_memLp_two B
    (memLp_referenceDeltaFlux d hs hν l n U p q)).div_const ν
  have hj := Q.integrable_edgeInner_self_of_memLp_two G
    (memLp_referenceLocalStreamError d hs hν l n U p q Q)
  have hk := Q.integrable_edgeInner_self_of_memLp_two D
    (fun x i => (reference_cell_edge_estimate Q d hs hν l n p q hd x i).1)
  have hij : Integrable (fun ω => Q.edgeInner (B ω) (B ω) / ν + Q.edgeInner (G ω) (G ω))
      (environmentLaw d) := hi.add hj
  rw [← integral_div,← integral_add hi hj,← integral_add hij hk,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => Q.edgeInner_self_nonneg _)
    ((hij.add hk).const_mul _) (ae_of_all _ fun ω => ?_)
  simp only [E,referenceFluxError_eq]
  exact three_flux_terms d hν hS Q (B ω) (G ω) (D ω)

end OrientedLines
