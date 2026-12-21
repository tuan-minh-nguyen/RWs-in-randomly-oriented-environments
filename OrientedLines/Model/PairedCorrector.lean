module

public import OrientedLines.Model.StationaryLocalEnergy

/-! # Pointwise comparison of the paired minimizing fields -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

/-- The physical datum is the stated sum of the normalized gradient and
flux data, with each coefficient equal to the corresponding entry of p
times the square root of the diffusivity. -/
theorem physicalDatum_eq_normalized_sum {S : ℝ} (hS : 0<S) (p : Axis→ℝ)
    (hp : ∀ i : Axis,dfix ≤ i.val → p i=0) :
    (p,S • p) = ∑ i : Axis,(Real.sqrt S*p i) •
      (gradientDatum (lineWeights dfix S 1) i+fluxDatum (lineWeights dfix S 1) i) := by
  have hp' (j : Axis) : p j=Real.sqrt S*p j*(Real.sqrt (lineWeights dfix S 1 j))⁻¹ := by
    by_cases hj : j.val<dfix
    · rw [lineWeights,if_pos hj]
      field_simp [(Real.sqrt_pos.2 hS).ne']
    · simp [hp j (Nat.le_of_not_gt hj)]
  have hq' (j : Axis) : S*p j=Real.sqrt S*p j*Real.sqrt (lineWeights dfix S 1 j) := by
    by_cases hj : j.val<dfix
    · rw [lineWeights,if_pos hj]
      rw [show Real.sqrt S*p j*Real.sqrt S=(Real.sqrt S)^2*p j by ring,Real.sq_sqrt hS.le]
    · simp [hp j (Nat.le_of_not_gt hj)]
  apply Prod.ext
  · funext j
    simp only [← LinearMap.fst_apply (R:=ℝ),map_sum, map_smul,map_add,LinearMap.fst_apply,
      gradientDatum,fluxDatum,add_zero,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simpa using hp' j
    · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
    · simp
  · funext j
    simp only [← LinearMap.snd_apply (R:=ℝ),map_sum,map_smul,map_add,LinearMap.snd_apply,
      gradientDatum,fluxDatum,zero_add,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simpa using hq' j
    · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
    · simp

namespace Discrete.Box
variable (U : Box 3)

/-- The difference between the gradient and the second gradient is a linear
function of the datum, at rate one. -/
noncomputable def correctorDifference (hU : 0<U.volume)
    (κ : Site 3→Axis→Axis→ℝ) : Datum 3→ₗ[ℝ] Site 3→Axis→ℝ :=
  ((LinearMap.fst ℝ _ _)-(U.residualHom κ)).comp (U.minimiser hU (fun _ _=>zero_lt_one) κ)

theorem correctorDifference_apply (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    (κ : Site 3→Axis→Axis→ℝ) (P : Datum 3) {x : Site 3} {j : Axis} (he : (x,j)∈U.edges) :
    U.correctorDifference hU κ P x j =
      (U.minimiser hU (fun _ _=>zero_lt_one) κ P).1 x j -
        grad (U.secondMinimisingPotential hU zero_lt_one κ P) x j := by
  have hh := (U.secondMinimisingPotential_spec hsize hU zero_lt_one κ P).1 (x,j) he
  rw [hh]
  simp [correctorDifference,residual,mulHom_apply]

/-- The pointwise estimate (pairpoint) in the manuscript for every edge,
including those on the cell boundary. -/
theorem physical_corrector_difference_sq_le (hsize : ∀ i,0<U.size i)
    (hU : 0<U.volume) (κ : Site 3→Axis→Axis→ℝ) {S : ℝ} (hS : 0<S)
    (p : Axis→ℝ) (hp : ∀ i : Axis,dfix ≤ i.val → p i=0)
    {x : Site 3} {j : Axis} (he : (x,j)∈U.edges) :
    (U.correctorDifference hU κ (p,S • p) x j)^2≤
      2*S*(∑ i,p i^2)*U.localDefectDensity hU κ (lineWeights dfix S 1) x j := by
  let A := lineWeights dfix S 1
  let P := gradientDatum A
  let Q := fluxDatum A
  let F := fun D => (U.minimiser hU (fun _ _=>zero_lt_one) κ D).1 x j
  let G := fun D => grad (U.secondMinimisingPotential hU zero_lt_one κ D) x j
  have heq : U.correctorDifference hU κ (p,S • p) x j =
      ∑ i : Axis,(Real.sqrt S*p i)*((F (P i)-G (Q i))+(F (Q i)-G (P i))) := by
    rw [physicalDatum_eq_normalized_sum hS p hp,map_sum]
    simp only [map_smul,map_add,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    refine Finset.sum_congr rfl fun i _=>?_
    rw [U.correctorDifference_apply hsize hU κ _ he,U.correctorDifference_apply hsize hU κ _ he]
    dsimp only [F,G,P,Q,A]
    ring
  rw [heq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Axis=>Real.sqrt S*p i)
    (fun i => (F (P i)-G (Q i))+(F (Q i)-G (P i)))
  have hsum : (∑ i : Axis,((F (P i)-G (Q i))+(F (Q i)-G (P i)))^2)≤
      2*U.localDefectDensity hU κ A x j := by
    unfold localDefectDensity
    simp only [Finset.sum_apply,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _=>?_
    change ((F (P i)-G (Q i))+(F (Q i)-G (P i)))^2≤
      2*((F (Q i)-G (P i))*(F (Q i)-G (P i))+(F (P i)-G (Q i))*(F (P i)-G (Q i)))
    nlinarith only [sq_nonneg ((F (P i)-G (Q i))-(F (Q i)-G (P i)))]
  have hp2 : (∑ i : Axis,(Real.sqrt S*p i)^2)=S*∑ i,p i^2 := by
    simp_rw [mul_pow,Real.sq_sqrt hS.le,← Finset.mul_sum]
  rw [hp2] at hcs
  exact hcs.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))

end Discrete.Box
end OrientedLines
