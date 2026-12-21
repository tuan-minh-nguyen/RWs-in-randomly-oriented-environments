module

public import OrientedLines.Model.LowDriftRestriction
public import OrientedLines.Model.TransportRestrictionTransfer

/-! # Finite-line measurability of the truncated correction current -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

theorem measurable_restrictedLowDrift_translate {R : ℕ} {D : ℝ} (hD : (R:ℝ)≤D)
    {σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ}
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) {y : Site 3}
    (hy : y∈(Box.originCube R).vertices) (x : Site 3) (j : Axis) :
    Measurable[finiteLineSigma dfix R D] (fun w : ShiftedEnvironment dfix R=>
      restrictedLowDrift (Box.originCube R) D K (translate (-y) w.1) x j) := by
  unfold restrictedLowDrift
  refine Finset.measurable_sum _ fun b hb=>measurable_const.mul ?_
  let c : nearbyLines dfix D := ⟨⟨b.1,planeShift b.1.1 (-y) b.2⟩,
    shifted_retainedLine_nearby hD hy b ((finite_retainedLines _ _).mem_toFinset.mp hb)⟩
  exact measurable_finiteLine_var R D c

/-- Both the low-frequency drift and the minimizing potential are computed
from the same finite collection of orientations. -/
theorem measurable_restrictedTransportDensity_finiteLines {R : ℕ} {D : ℝ}
    (hD : (R:ℝ)≤D) (hU : 0<(Box.originCube R).volume)
    (m : StreamMultipliers dfix (2*Real.pi))
    {σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ}
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (P : Datum 3) :
    let U := Box.originCube R
    let u' := fun ω=>(U.minimisingPotential hU (fun _ _=>zero_lt_one) (restrictedPlaquette m U D ω) P : Site 3→ℝ)
    let c' := fun ω x j=>-restrictedLowDrift U D K ω x j*edgeAvg (u' ω) x j
    Measurable[finiteLineSigma dfix R D] (fun w=>2*shiftedVertexDensity (R:=R) (fun ω x j=>c' ω x j^2) w) := by
  dsimp only
  let U := Box.originCube R
  let u' := fun ω=>(U.minimisingPotential hU (fun _ _=>zero_lt_one) (restrictedPlaquette m U D ω) P : Site 3→ℝ)
  let c' := fun ω x j=>-restrictedLowDrift U D K ω x j*edgeAvg (u' ω) x j
  have hm {y : Site 3} (hy : y∈U.vertices) (x : Site 3) (j : Axis) :
      Measurable[finiteLineSigma dfix R D] (fun w : ShiftedEnvironment dfix R=>
        c' (translate (-y) w.1) x j^2) := by
    let ms := finiteLineSigma dfix R D
    let κ := fun w : ShiftedEnvironment dfix R=>restrictedPlaquette m U D (translate (-y) w.1)
    have hκ := measurable_restrictedPlaquette_translate hD m hy
    have hu (z : Site 3) : Measurable[ms] (fun w : ShiftedEnvironment dfix R=>u' (translate (-y) w.1) z) :=
      @Box.measurable_minimisingPotential_apply 3 U (ShiftedEnvironment dfix R) ms hU _ (fun _ _=>zero_lt_one) κ hκ P z
    have hv := measurable_restrictedLowDrift_translate hD K hy x j
    unfold c'
    apply Measurable.pow_const
    apply Measurable.mul hv.neg
    exact @Box.measurable_edgeAvg_family 3 (ShiftedEnvironment dfix R) ms _ hu x j
  apply Measurable.const_mul
  unfold shiftedVertexDensity
  refine (Finset.measurable_sum _ fun j _=>Measurable.add ?_ ?_).div_const 2
  · simp only [shiftedEdgeField,shiftEdgeSet,Finset.sum_filter]
    refine Finset.measurable_sum _ fun x hx=>?_
    have hs := U.mem_edgeSet_iff.mp hx
    apply Measurable.ite _ (measurable_const.mul (hm hs.1 x j)) measurable_const
    have h := measurable_finiteLine_phase (dfix:=dfix) R D (measurableSet_singleton (cellResidue R x))
    convert h using 1
    ext w; exact eq_comm
  · simp only [shiftedEdgeField_incoming_eq]
    refine Finset.measurable_sum _ fun x hx=>?_
    have hs := U.mem_edgeSet_iff.mp hx
    apply Measurable.ite _ (measurable_const.mul (hm hs.2 x j)) measurable_const
    have h := measurable_finiteLine_phase (dfix:=dfix) R D (measurableSet_singleton (cellResidue R (x+unit j)))
    convert h using 1
    ext w; exact eq_comm

end OrientedLines
