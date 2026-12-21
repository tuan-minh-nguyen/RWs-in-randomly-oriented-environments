module

public import OrientedLines.Model.DyadicTrialMoments

/-! # Two-sided comparison for the normalized energy on a rectangle -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter Matrix
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem trial_norm_sq_le {H : Type*} [NormedAddCommGroup H] (Y E D : H)
    {α : ℝ} (hα : 0 < α) :
    ‖Y + E - D‖^2 ≤ (1+α)*‖Y‖^2 + 2*(1+α⁻¹)*(‖E‖^2 + ‖D‖^2) := by
  have h : ‖Y + E - D‖ ≤ ‖Y‖ + (‖E‖ + ‖D‖) := by
    rw [add_sub_assoc]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have he : (‖E‖ + ‖D‖)^2 ≤ 2*(‖E‖^2 + ‖D‖^2) := by nlinarith [sq_nonneg (‖E‖-‖D‖)]
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + α⁻¹ by positivity)
  have h' := mul_nonneg (inv_nonneg.mpr hα.le) (sq_nonneg (α*‖Y‖ - (‖E‖ + ‖D‖)))
  have hid : α⁻¹ * (α*‖Y‖ - (‖E‖ + ‖D‖))^2 =
      α*‖Y‖^2 - 2*‖Y‖*(‖E‖+‖D‖) + α⁻¹*(‖E‖+‖D‖)^2 := by field_simp; ring
  rw [hid] at h'
  linarith only [hh,h']

namespace Discrete.Box
variable (U : Box 3)

/-- The quadratic form of the normalized coarse matrix minus the identity. -/
noncomputable def normalizedEnergyError (ν : ℝ) (κ : Site 3 → Axis → Axis → ℝ)
    (a p q : Axis → ℝ) : ℝ :=
  U.coarseForm (fun _ _ => ν) κ (fun i => p i / Real.sqrt (a i)) (fun i => Real.sqrt (a i) * q i) -
    (∑ i, (p i)^2 + ∑ i, (q i)^2)

/-- Testing the dual variational formula at the exchanged normalized
datum bounds the negative deviation by the opposite positive deviation. -/
theorem neg_normalizedEnergyError_le (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (κ : Site 3 → Axis → Axis → ℝ) (a : Axis → ℝ) (ha : ∀ i, 0 < a i) (p q : Axis → ℝ) :
    - U.normalizedEnergyError ν κ a p q ≤ U.normalizedEnergyError ν κ a q p := by
  let T := fun (p q : Axis → ℝ) =>
    ((fun i => p i / Real.sqrt (a i)),(fun i => Real.sqrt (a i) * q i))
  have hsize := U.volume_pos_iff.mp hU
  have hd := (U.le_invForm hsize hU (fun _ _ => hν) κ (swapPair (T p q)) (T q p)).trans
    (U.dualForm_le_coarseForm hsize hU (fun _ _ => hν) κ (T p q))
  have he : datumDot (swapPair (T p q)) (T q p) = ∑ i, (q i)^2 + ∑ i, (p i)^2 := by
    simp only [T,datumDot,swapPair,dotProduct]
    congr 1 <;> apply sum_congr rfl <;> intro i _ <;> have := ha i <;> field_simp
  rw [he,← U.coarseForm_eq_coarseBil] at hd
  unfold normalizedEnergyError
  dsimp only [T] at hd
  linarith only [hd]

/-- Squared norm of the constant correction E in the trial. -/
noncomputable def oscillationEnergy (ν : ℝ) (m : StreamMultipliers dfix (2*Real.pi))
    (a p : Axis → ℝ) (ω : Environment dfix) : ℝ :=
  let F := U.streamOp (multiplierPlaquette m ω) (constField (fun i => p i / Real.sqrt (a i)))
  let E := fun x i => Real.sqrt ν⁻¹ * (F x i - U.edgeMean F i)
  U.edgeInner E E

theorem coarseForm_shifted_trial_le (hU : 0 < U.volume) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (m₀ m : StreamMultipliers dfix (2*Real.pi)) (a : Axis → ℝ) (ha : ∀ i, 0 < a i)
    (p q : Axis → ℝ) (ω : Environment dfix) :
    U.coarseForm (fun _ _ => ν) (multiplierPlaquette m₀ ω + multiplierPlaquette m ω)
      (fun i => p i / Real.sqrt (a i)) (fun i => Real.sqrt (a i) * q i) ≤
      (1+α)*U.shiftedFineEnergy hU hν m₀ m a p q ω +
        2*(1+α⁻¹)*(U.oscillationEnergy ν m a p ω + U.projectionEnergy hU hν m₀ m a p q ω) := by
  let p' := fun i => p i / Real.sqrt (a i)
  let q' := fun i => Real.sqrt (a i) * q i
  let F := U.streamOp (multiplierPlaquette m ω) (constField p')
  let c := Sum.elim p (fun i => q i - U.bandShift m a p ω i)
  have he : datumEquiv 3 (normalizationWeight a * c) = (p',q'-U.edgeMean F) := by
    unfold c
    rw [normalizedDatum_eq]
    congr 1
    funext i
    change Real.sqrt (a i) * (q i - (Real.sqrt (a i))⁻¹*U.edgeMean F i) =
      Real.sqrt (a i)*q i - U.edgeMean F i
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.2 (ha i)).ne',one_mul]
  let E := U.secondResponse (-(Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict (F-constField (U.edgeMean F)))
  have hE : U.oscillationEnergy ν m a p ω = ‖E‖^2 := by
    unfold E
    rw [U.norm_sq_secondResponse,← map_smul,U.norm_sq_weightedEdgeRestrict]
    unfold oscillationEnergy edgeInner
    dsimp only
    congr 1
    apply sum_congr rfl
    intro e _
    simp only [F,p',Pi.smul_apply,smul_eq_mul,Pi.sub_apply,constField,Real.sqrt_inv]
    ring
  unfold shiftedFineEnergy projectionEnergy
  dsimp only
  rw [he,hE,U.fineResponse_eq,U.projectedResponse_eq]
  exact (U.coarseForm_le_corrected_response hU hν _ _ p' q').trans (trial_norm_sq_le _ _ _ hα)

end Discrete.Box

theorem Discrete.Partition.cellFraction_eq_inv_card {U : Box 3} (P : Partition U)
    (hU : 0 < U.volume) (heq : ∀ j k, (P.cell j).size = (P.cell k).size) (j : P.Index) :
    P.cellFraction j = (Fintype.card P.Index:ℝ)⁻¹ := by
  have he (k : P.Index) : P.cellFraction k = P.cellFraction j := by
    unfold cellFraction Box.volume
    rw [heq k j]
  have h := P.sum_cellFraction (U.volume_pos_iff.mp hU)
  simp_rw [he] at h
  rw [Finset.sum_const,card_univ,nsmul_eq_mul] at h
  exact eq_inv_of_mul_eq_one_right h

/-- We apply Young's inequality with a deterministic positive parameter α
on every fine cell, and then sum the trial energies. -/
theorem ae_normalizedEnergyError_le {U : Box 3} (P : Partition U)
    (hU : 0 < U.volume) (heq : ∀ j k, (P.cell j).size = (P.cell k).size)
    {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (m₀ m₁ : StreamMultipliers dfix (2*Real.pi)) (a : Axis → ℝ) (ha : ∀ i, 0 < a i)
    (p q : Axis → ℝ) (hpq : ∑ i, (p i)^2 + ∑ i, (q i)^2 ≤ 1) :
    let z := (Fintype.card P.Index:ℝ)⁻¹
    let m := m₁ - m₀
    let F := fun ω => z * (∑ j, (P.cell j).shiftedFineEnergy (P.cell_volume_pos j) hν m₀ m a p q ω) -
      (∑ i, (p i)^2 + ∑ i, (q i)^2)
    let E := fun ω => z * ∑ j, (P.cell j).oscillationEnergy ν m a p ω
    let Y := fun ω => z * ∑ j, (P.cell j).projectionEnergy (P.cell_volume_pos j) hν m₀ m a p q ω
    ∀ᵐ ω ∂environmentLaw dfix, U.normalizedEnergyError ν (multiplierPlaquette m₁ ω) a p q ≤
      (1+α)*F ω + 2*(1+α⁻¹)*(E ω + Y ω) + α := by
  intro z m F E Y
  filter_upwards [ae_multiplierPlaquette_sub m₁ m₀] with ω hω
  have hκ : multiplierPlaquette m₁ ω = multiplierPlaquette m₀ ω + multiplierPlaquette m ω := by
    unfold m
    rw [hω]
    abel
  let κ := multiplierPlaquette m₀ ω + multiplierPlaquette m ω
  let T : Datum 3 := (fun i => p i / Real.sqrt (a i),fun i => Real.sqrt (a i) * q i)
  have h := P.coarseForm_le_sum_coarseForm hU (fun _ _ => hν) κ
    (U.isAdmissible_minimiser hU (fun _ _ => hν) κ T)
    (fun _ hw => U.energy_minimiser_le hU (fun _ _ => hν) κ T hw)
    (fun j => (P.cell j).isAdmissible_minimiser (P.cell_volume_pos j) (fun _ _ => hν) κ T)
    (fun j _ hw => (P.cell j).energy_minimiser_le (P.cell_volume_pos j) (fun _ _ => hν) κ T hw)
  simp_rw [P.cellFraction_eq_inv_card hU heq] at h
  rw [← Finset.mul_sum] at h
  have hsum := h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    (P.cell j).coarseForm_shifted_trial_le (P.cell_volume_pos j) hν hα m₀ m a ha p q ω) (by positivity))
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib] at hsum
  unfold Box.normalizedEnergyError
  rw [hκ]
  refine (sub_le_sub_right hsum _).trans ?_
  unfold F E Y z
  linarith only [mul_le_mul_of_nonneg_left hpq hα.le]

end OrientedLines
