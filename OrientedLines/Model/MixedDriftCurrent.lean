module
public import OrientedLines.Model.MixedBracketEstimates

/-! # The current density in the corrected-walk drift -/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete Analysis
variable {dfix R : ℕ} [NeZero R]

theorem shifted_correctedDrift_currentDensity_le
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ) {s : ℝ} (hs : 0<s)
    (v : Environment dfix→Axis→ℝ) (i : Axis) (hi : i.val<dfix)
    (w : ShiftedEnvironment dfix R) :
    let U := Box.originCube R
    let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
    let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
    let r := shiftedEdgeField (R:=R) (fun ω=>U.correctorDifference hU (κ ω) P)
    let u := shiftedCorrector (R:=R) κ P
    let c := shiftedTransportCurrent v u
    let g := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
    let a := shiftedTransportDensity v u
    shiftedCurrentDensity (fun j w=>-r w j/2+c w j) w≤2*s*g w+2*a w := by
  dsimp only
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>NeZero.pos R
  let p : Axis→ℝ := Pi.single i 1
  let P : Datum 3 := (p,s • p)
  let r := shiftedEdgeField (R:=R) (fun ω=>U.correctorDifference hU (κ ω) P)
  let u := shiftedCorrector (R:=R) κ P
  let c := shiftedTransportCurrent v u
  let g := shiftedVertexDensity (R:=R) (fun ω=>U.localDefectDensity hU (κ ω) (lineWeights dfix s 1))
  let a := shiftedTransportDensity v u
  have hp (j : Axis) (hj : dfix≤j.val) : p j=0 := by
    apply Pi.single_eq_of_ne
    intro he
    subst j
    omega
  have hp₂ : (∑ j,p j^2)=1 := by
    classical
    rw [Finset.sum_eq_single i]
    · simp [p]
    · intro j _ hj
      simp [p,Pi.single_eq_of_ne hj]
    · simp
  have hr := shifted_correctorDifference_sq_le κ hs p hp w
  dsimp only at hr
  change (∑ j : Axis,(r w j^2+r (shiftedTranslate (-unit j) w) j^2))≤4*s*(∑ j,p j^2)*g w at hr
  rw [hp₂,mul_one] at hr
  change shiftedCurrentDensity (fun j w=>-r w j/2+c w j) w≤2*s*g w+2*a w
  unfold shiftedCurrentDensity
  have hpoint (w' : ShiftedEnvironment dfix R) (j : Axis) :
      (-r w' j/2+c w' j)^2≤r w' j^2/2+2*c w' j^2 := by
    nlinarith only [sq_nonneg (r w' j/2+c w' j)]
  calc
    _ ≤ ∑ j : Axis,((r w j^2/2+2*c w j^2)+(r (shiftedTranslate (-unit j) w) j^2/2+2*c (shiftedTranslate (-unit j) w) j^2)) :=
      Finset.sum_le_sum fun j _=>add_le_add (hpoint w j) (hpoint _ j)
    _ = (∑ j : Axis,(r w j^2+r (shiftedTranslate (-unit j) w) j^2))/2+2*a w := by
      dsimp only [a,shiftedTransportDensity,c]
      simp only [Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum]
      ring
    _ ≤ _ := by linarith only [hr]

end OrientedLines
