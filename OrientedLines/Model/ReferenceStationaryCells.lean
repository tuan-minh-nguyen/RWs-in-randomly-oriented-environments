module

public import OrientedLines.Model.ReferencePartitionError

/-! # The stationary reference energy averaged over the partition -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix
variable {U : Box 3}

theorem cellSecondMoment_stationary (P : Partition U) (hU : 0 < U.volume)
    (F : Environment dfix → Box.EdgeField 3) (hF : ∀ x i, MemLp (fun ω => F ω x i) 2 μ)
    (hstat : ∀ ω x i, F ω x i = F (translate x ω) 0 i) :
    cellSecondMoment P (fun _ => F) = ∑ i, ∫ ω, (F ω 0 i)^2 ∂μ := by
  rw [cellSecondMoment_const P F hF]
  have hv : (U.volume:ℝ) ≠ 0 := by positivity
  have h (x : Lattice) (i : Axis) :
      (∫ ω, (F ω x i)^2 ∂μ) = ∫ ω, (F ω 0 i)^2 ∂μ := by
    rw [← integral_translate_stationary x (fun ω => (F ω 0 i)^2)]
    exact integral_congr_ae (ae_of_all _ fun ω => congrArg (· ^ 2) (hstat ω x i))
  simp only [Box.edgeInner,mul_assoc,← sq]
  rw [integral_div,integral_finsetSum _ (fun e _ =>
    ((hF e.1 e.2).integrable_sq).const_mul _)]
  simp_rw [integral_const_mul,h]
  rw [U.sum_edges (fun x i => U.edgeWeight x i * ∫ ω, (F ω 0 i)^2 ∂μ),Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul,U.sum_edgeWeight_edgeSet j (U.volume_pos_iff.mp hU),
    mul_comm,mul_div_cancel_right₀ _ hv]

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (p q : Axis → ℝ)

/-- The two normalized stationary fields in the energy (referr). -/
noncomputable def normalizedStationaryGradient (ω : Environment d) (x : Lattice) (i : Axis) : ℝ :=
  Real.sqrt (lineWeights d S ν i) * (dyadicReferencePair d l (l+n) hs hν p q ω).1 x i

noncomputable def normalizedStationaryResidual (ω : Environment d) (x : Lattice) (i : Axis) : ℝ :=
  let z := dyadicReferencePair d l (l+n) hs hν p q ω
  let κ := multiplierPlaquette (referenceStream d hs hν l n) ω
  (Real.sqrt (lineWeights d S ν i))⁻¹ * (z.2 x i - streamFull κ z.1 x i)

private theorem memLp_const_add {f : Environment dfix → ℝ} (c : ℝ) (h : MemLp f 2 μ) :
    MemLp (fun ω => c + f ω) 2 μ :=
  (show MemLp (fun _ : Environment dfix => c) 2 μ from memLp_const c).add h

theorem memLp_normalizedStationaryGradient (x : Lattice) (i : Axis) :
    MemLp (fun ω => normalizedStationaryGradient d hs hν l n p q ω x i) 2 (environmentLaw d) := by
  simp only [normalizedStationaryGradient,dyadicReferencePair,referencePair]
  apply MemLp.const_mul
  apply memLp_const_add
  exact (isLineForm_referenceGrad d hs hν q _ _ x i).memLp_two

theorem memLp_normalizedStationaryResidual (hd : d = 2 ∨ d = 3) (x : Lattice) (i : Axis) :
    MemLp (fun ω => normalizedStationaryResidual d hs hν l n p q ω x i) 2 (environmentLaw d) := by
  simp only [normalizedStationaryResidual,reference_residual_eq d hs hν l n p q]
  apply MemLp.const_mul
  refine MemLp.sub ?_ (referenceStreamGradient_variance d hs hν l n q hd x i).1
  apply memLp_const_add
  apply MemLp.const_mul
  exact (isLineForm_referenceGrad d hs hν p _ _ x i).memLp_two

theorem normalizedStationaryGradient_translate (ω : Environment d) (x : Lattice) (i : Axis) :
    normalizedStationaryGradient d hs hν l n p q ω x i =
      normalizedStationaryGradient d hs hν l n p q (translate x ω) 0 i := by
  simp only [normalizedStationaryGradient,dyadicReferencePair,referencePair,grad_stationaryField,
    stationaryField_apply,translate_zero]

theorem normalizedStationaryResidual_translate (ω : Environment d) (x : Lattice) (i : Axis) :
    normalizedStationaryResidual d hs hν l n p q ω x i =
      normalizedStationaryResidual d hs hν l n p q (translate x ω) 0 i := by
  have h₁ (j : Axis) : 0-unit j + x = x-unit j := by abel
  have h₂ (j : Axis) : 0-unit j + unit i + x = x-unit j + unit i := by abel
  simp only [normalizedStationaryResidual,reference_residual_eq d hs hν l n p q]
  simp only [referenceStreamGradient,
    streamFull,grad_stationaryField,stationaryField_apply,multiplierPlaquette,stationaryPlaquette,
    translate_translate,h₁,h₂,zero_add,add_comm (unit i) x]

theorem reference_stationary_cells (hd : d = 2 ∨ d = 3) (P : Partition U) (hU : 0 < U.volume) :
    cellSecondMoment P (fun _ => normalizedStationaryGradient d hs hν l n p q) +
    cellSecondMoment P (fun _ => normalizedStationaryResidual d hs hν l n p q) =
      stationaryReferenceEnergy d hs hν l n p q := by
  rw [cellSecondMoment_stationary P hU _ (memLp_normalizedStationaryGradient d hs hν l n p q)
    (normalizedStationaryGradient_translate d hs hν l n p q),
    cellSecondMoment_stationary P hU _ (memLp_normalizedStationaryResidual d hs hν l n p q hd)
    (normalizedStationaryResidual_translate d hs hν l n p q)]
  unfold stationaryReferenceEnergy
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [normalizedStationaryGradient,mul_pow,Real.sq_sqrt (lineWeights_pos d hs hν i).le,
      integral_const_mul]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [normalizedStationaryResidual,mul_pow,inv_pow,Real.sq_sqrt (lineWeights_pos d hs hν i).le,
      integral_const_mul,div_eq_inv_mul]

end OrientedLines
