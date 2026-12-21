module

public import OrientedLines.Model.ReferenceTrialPair
public import OrientedLines.Model.TrialOscillationMoments

/-! # Linearity of the gradients of the stationary and admissible reference pairs -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (p q : Axis → ℝ)

theorem isLineForm_referenceCorrector {r : ℝ} (hr : 0 < r) (R : ℝ) (x : Lattice) :
    IsLineForm (fun ω => stationaryField (referenceCorrector d hs hν hr R q) ω x) := by
  let K := referenceCutoffs d hs hν hr R
  let P := referenceGradientData d S ν q
  let c := ∑ i : OrientedAxis d, P i.1 • ((2:ℝ) • multiplierLineCoeffs i
    (charMul (transversePart i.1 x) (inverseCutLp (K i))))
  have he : lineField d c = transLp x (referenceCorrector d hs hν hr R q) := by
    simp only [c,referenceCorrector,referencePotential,referenceAxisPotential,map_sum,map_smul,
      lineField_multiplierLineCoeffs,← realPartLp_translate,translateLpC_multiplierField]
    rfl
  exact ⟨c,by rw [he]; exact (coeFn_transLp _ _).symm⟩

theorem isLineForm_referenceGrad {r : ℝ} (hr : 0 < r) (R : ℝ) (x : Lattice) (j : Axis) :
    IsLineForm (fun ω => grad (stationaryField (referenceCorrector d hs hν hr R q) ω) x j) :=
  (isLineForm_referenceCorrector d hs hν q hr R (x+unit j)).sub
    (isLineForm_referenceCorrector d hs hν q hr R x)

theorem isLineForm_referenceCutGradient (U : Box 3) (k : ℕ) (x : Lattice) (j : Axis) :
    IsLineForm (fun ω => referenceCutGradient U (2^k) (bandCorrector d hs hν q k) ω x j) := by
  have h := isLineForm_referenceCorrector d hs hν q
    (by positivity : 0 < ((2:ℝ)^k)⁻¹) (2/2^k)
  exact ((h (x+unit j)).const_mul (U.cubeCutoff (2^k:ℕ) (x+unit j))).sub
    ((h x).const_mul (U.cubeCutoff (2^k:ℕ) x))

/-- Each entry of ΔF is a centered linear form of the same line variables
as the stream on the cell. -/
theorem isLineForm_referenceGradientDifference (U : Box 3) (l N : ℕ) (x : Lattice) (j : Axis) :
    IsLineForm (fun ω =>
      ((referenceTrialPair d U l N hs hν p q ω).1 - (dyadicReferencePair d l N hs hν p q ω).1) x j) := by
  simp only [referenceTrialPair,referenceBoundaryPair,dyadicReferencePair,referencePair,
    Pi.sub_apply,Pi.add_apply,constField,Finset.sum_apply,add_sub_add_left_eq_sub]
  refine IsLineForm.sub ?_ (isLineForm_referenceGrad d hs hν q _ _ x j)
  exact IsLineForm.finset_sum _ _ fun k _ => isLineForm_referenceCutGradient d hs hν q U k x j

/-- The fluctuating part of the stationary flux is linear in the line variables. -/
theorem isLineForm_referenceFlux {r : ℝ} (hr : 0 < r) (R : ℝ) (x : Lattice) (j : Axis) :
    IsLineForm (fun ω => referenceFlux (referenceCutoffs d hs hν hr R)
      (referenceGradientData d S ν p) ω x j) := by
  let K := referenceCutoffs d hs hν hr R
  let P := referenceGradientData d S ν p
  let m := fun i k => cutLp (K i) k
  let c := ∑ i, multiplierLineCoeffs i
    (charMul (transversePart i.1 x) (referenceFluxMultiplier m P j i))
  have he : lineField d c = transLp x (referenceFluxLp K P j) := by
    rw [referenceFluxLp_representation]
    simp only [c,m,map_sum,lineField_multiplierLineCoeffs,← realPartLp_translate,
      translateLpC_multiplierField]
  exact ⟨c,by rw [he]; exact ae_referenceFluxLp K P x j⟩

end OrientedLines
