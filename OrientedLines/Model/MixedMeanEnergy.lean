module
public import OrientedLines.Model.StationaryLocalBounds
public import OrientedLines.Model.MeanMatrixBounds

/-! # Exact mean-energy bound for the physical datum -/
@[expose] public section
open MeasureTheory Matrix Finset Filter
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem dyadic_physical_mean_bounds {dfix : ℕ} (hd : 0<dfix) (l : ℕ) (p : Axis→ℝ)
    (hp : ∀ i : Axis,dfix ≤ i.val → p i=0) :
    let s := dyadicDiffusivity hd zero_lt_one l
    let m := dyadicMultipliers dfix (dyadicDiffusivity_pos hd zero_lt_one l) zero_lt_one l
    let U := dyadicBox l
    let A := U.meanCoarseBil (environmentLaw dfix) (dyadicBox_pos l) (fun _ _=>zero_lt_one) (multiplierPlaquette m)
    0≤A (p,s • p) (p,s • p)/2-s*(∑ i,p i^2) ∧
    A (p,s • p) (p,s • p)/2-s*(∑ i,p i^2)≤s*dyadicDefect hd zero_lt_one l*(∑ i,p i^2)/2 := by
  dsimp only
  let s := dyadicDiffusivity hd zero_lt_one l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos hd zero_lt_one l) zero_lt_one l
  let U := dyadicBox l
  let a := lineWeights dfix s 1
  let A := U.meanCoarseBil (environmentLaw dfix) (dyadicBox_pos l) (fun _ _=>zero_lt_one) (multiplierPlaquette m)
  have ha (i : Axis) : 0<a i := lineWeights_pos _ (dyadicDiffusivity_pos hd zero_lt_one l) zero_lt_one _
  have hcan := dyadic_canonical hd zero_lt_one l (dyadicDiffusivity_pos hd zero_lt_one l)
  have H := normalized_mean_matrix_bounds U (dyadicBox_pos l) zero_lt_one m a ha hcan.1 hcan.2
  let x : Axis⊕Axis→ℝ := Sum.elim (fun i=>Real.sqrt (a i)*p i) 0
  have hx := H.2.1 x
  have hdata : datumEquiv 3 (Box.normalizationWeight a*x)=(p,0) := by
    dsimp only [x]
    rw [normalizedDatum_eq]
    apply Prod.ext <;> funext i
    · exact mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (ha i)).ne'
    · simp
  have hf : (∑ i,x i^2)=s*(∑ i,p i^2) := by
    dsimp only [x]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero,add_zero,
      mul_pow]
    simp_rw [Real.sq_sqrt (ha _).le]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val<dfix
    · simp [a,lineWeights,hi]
    · rw [hp i (Nat.le_of_not_gt hi)];simp
  have hbil : x ⬝ᵥ ((fun i j=>∫ ω,U.normalizedCoarseMatrix (dyadicBox_pos l) zero_lt_one
      (multiplierPlaquette m ω) a i j ∂environmentLaw dfix) *ᵥ x) = A (p,0) (p,0) := by
    rw [dot_expected_normalizedCoarseMatrix U (dyadicBox_pos l) zero_lt_one m a x]
    simp_rw [Box.dot_normalizedCoarseMatrix_eq_coarseForm,hdata]
    change (∫ ω,U.coarseForm (fun _ _=>1) (multiplierPlaquette m ω) p 0 ∂environmentLaw dfix)=_
    apply integral_congr_ae
    exact Eventually.of_forall fun ω=>U.coarseForm_eq_coarseBil (dyadicBox_pos l) (fun _ _=>zero_lt_one) (multiplierPlaquette m ω) (p,0)
  rw [hf,hbil] at hx
  have hl : s*(∑ i,p i^2)≤A (p,0) (p,0) := hx.1
  have hu : A (p,0) (p,0)≤(1+dyadicDefect hd zero_lt_one l)*(s*(∑ i,p i^2)) := hx.2
  have he := dyadic_physical_mean hd l p hp
  change A (p,s • p) (p,s • p)=A (p,0) (p,0)+s*∑ i,p i^2 at he
  change 0≤A (p,s • p) (p,s • p)/2-s*(∑ i,p i^2) ∧
    A (p,s • p) (p,s • p)/2-s*(∑ i,p i^2)≤s*dyadicDefect hd zero_lt_one l*(∑ i,p i^2)/2
  rw [he]
  constructor <;> nlinarith only [hl,hu]
end OrientedLines
