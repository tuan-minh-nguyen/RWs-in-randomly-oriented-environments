module

public import OrientedLines.Model.CellSecondMoment
public import OrientedLines.Model.ReferenceStationaryCells

/-! # Normalized local data of the admissible trial pair -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (U : Box 3) (p q : Axis → ℝ)

noncomputable def referenceLocalGradient (_Q : Box 3) (ω : Environment d) (x : Lattice) (i : Axis) : ℝ :=
  Real.sqrt (lineWeights d S ν i) * (referenceTrialPair d U l (l+n) hs hν p q ω).1 x i

noncomputable def referenceLocalResidual (Q : Box 3) (ω : Environment d) (x : Lattice) (i : Axis) : ℝ :=
  let z := referenceTrialPair d U l (l+n) hs hν p q ω
  let κ := multiplierPlaquette (referenceStream d hs hν l n) ω
  (Real.sqrt (lineWeights d S ν i))⁻¹ * (z.2 x i - Q.streamOp κ z.1 x i)

/-- Equality with the datum c_Q in (local.data), with the normalization
outside both means. -/
theorem reference_local_data_eq (Q : Box 3) (ω : Environment d) :
    let z := referenceTrialPair d U l (l+n) hs hν p q ω
    let κ := multiplierPlaquette (referenceStream d hs hν l n) ω
    let a := lineWeights d S ν
    cellDatum (referenceLocalGradient d hs hν l n U p q)
      (referenceLocalResidual d hs hν l n U p q) Q ω =
      Sum.elim (fun i => Real.sqrt (a i)*Q.edgeMean z.1 i)
        (fun i => (Real.sqrt (a i))⁻¹ * Q.edgeMean (z.2 - Q.streamOp κ z.1) i) := by
  intro z κ a
  funext i
  cases i <;> simp only [cellDatum,Sum.elim_inl,Sum.elim_inr,referenceLocalGradient,
    referenceLocalResidual,z,κ,a,Box.edgeMean,Pi.sub_apply,← mul_div_assoc,Finset.mul_sum] <;>
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem referenceLocalGradient_eq :
    referenceLocalGradient d hs hν l n U p q =
      fun _ ω => normalizedStationaryGradient d hs hν l n p q ω +
        Box.mulHom (fun _ i => Real.sqrt (lineWeights d S ν i))
          (referenceDeltaF d hs hν l n U p q ω) := by
  funext Q ω x i
  simp only [referenceLocalGradient,normalizedStationaryGradient,Pi.add_apply,Box.mulHom_apply,
    referenceDeltaF,Pi.sub_apply,mul_sub,add_sub_cancel]

theorem referenceLocalResidual_eq :
    referenceLocalResidual d hs hν l n U p q =
      fun Q ω => normalizedStationaryResidual d hs hν l n p q ω +
        referenceFluxError d hs hν l n U p q Q ω := by
  funext Q ω x i
  simp only [referenceLocalResidual,normalizedStationaryResidual,Pi.add_apply,referenceFluxError]
  ring

variable {d U}

theorem reference_local_moments (hd : d = 2 ∨ d = 3) (P : Partition U) (hU : 0 < U.volume)
    {A B : ℝ} (hb₀ : 0 < B) (ha : stationaryReferenceEnergy d hs hν l n p q ≤ A)
    (hb :
      let D := fun ω => Box.mulHom (fun _ i => Real.sqrt (lineWeights d S ν i))
        (referenceDeltaF d hs hν l n U p q ω)
      cellSecondMoment P (fun _ => D) + cellSecondMoment P (referenceFluxError d hs hν l n U p q) ≤ B) :
    let F := referenceLocalGradient d hs hν l n U p q
    let G := referenceLocalResidual d hs hν l n U p q
    Real.sqrt (cellDatumMoment P F G) ≤ Real.sqrt (cellSecondMoment P F + cellSecondMoment P G) ∧
    Real.sqrt (cellSecondMoment P F + cellSecondMoment P G) ≤ Real.sqrt A + Real.sqrt B := by
  rw [referenceLocalGradient_eq,referenceLocalResidual_eq]
  rw [← reference_stationary_cells d hs hν l n p q hd P hU] at ha
  exact cellSecondMoment_pair_le P _ _ (fun _ => memLp_normalizedStationaryGradient d hs hν l n p q)
    (fun _ => memLp_normalizedStationaryResidual d hs hν l n p q hd) _ _
    (fun _ x i => ((isLineForm_referenceGradientDifference d hs hν p q U l (l+n) x i).const_mul
      (Real.sqrt (lineWeights d S ν i))).memLp_two)
    (memLp_referenceFluxError d hs hν l n U p q hd) ha hb hb₀

end OrientedLines
