module

public import OrientedLines.Model.RectangularTrial

/-! # Moment estimates for the quadratic form of a rectangular cell -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter Matrix
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℝ≥0∞}

theorem lpNorm_le_of_majorant {X G : Ω → ℝ} {B : ℝ}
    (hm : AEStronglyMeasurable X μ) (hG : MemLp G k μ) (hb : lpNorm G k μ ≤ B)
    (h : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ G ω) :
    MemLp X k μ ∧ lpNorm X k μ ≤ B := by
  refine ⟨hG.mono' hm h,le_trans ?_ hb⟩
  rw [← toReal_eLpNorm hm, ← toReal_eLpNorm hG.aestronglyMeasurable]
  exact ENNReal.toReal_mono hG.eLpNorm_ne_top (eLpNorm_mono_ae_real h)

private theorem lpNorm_two_sided {X G H : Ω → ℝ} {B : ℝ} (hk : 1 ≤ k)
    (hm : AEStronglyMeasurable X μ)
    (hG : MemLp G k μ ∧ lpNorm G k μ ≤ B ∧ ∀ᵐ ω ∂μ, X ω ≤ G ω)
    (hH : MemLp H k μ ∧ lpNorm H k μ ≤ B ∧ ∀ᵐ ω ∂μ, -X ω ≤ H ω) :
    MemLp X k μ ∧ lpNorm X k μ ≤ 2*B := by
  refine lpNorm_le_of_majorant hm (hG.1.norm.add hH.1.norm) ?_ ?_
  · refine (lpNorm_add_le hG.1.norm hk).trans ?_
    rw [lpNorm_norm hG.1.aestronglyMeasurable,lpNorm_norm hH.1.aestronglyMeasurable,two_mul]
    exact add_le_add hG.2.1 hH.2.1
  · filter_upwards [hG.2.2,hH.2.2] with ω h h'
    rw [Real.norm_eq_abs,Pi.add_apply,abs_le]
    constructor
    · exact neg_le.mp ((h'.trans (le_abs_self _)).trans
        (le_add_of_nonneg_left (norm_nonneg (G ω))))
    · exact (h.trans (le_abs_self _)).trans (le_add_of_nonneg_right (norm_nonneg (H ω)))

private theorem lpNorm_trial_upper [IsProbabilityMeasure μ] (hk : 1 ≤ k)
    {α B T D : ℝ} (hα : 0 < α) {F E Y : Ω → ℝ}
    (hF : MemLp F k μ ∧ lpNorm F k μ ≤ B) (hE : MemLp E k μ ∧ lpNorm E k μ ≤ T)
    (hY : MemLp Y k μ ∧ lpNorm Y k μ ≤ D) :
    let G := fun ω => (1+α)*F ω + 2*(1+α⁻¹)*(E ω + Y ω) + α
    MemLp G k μ ∧ lpNorm G k μ ≤ (1+α)*B + 2*(1+α⁻¹)*(T+D) + α := by
  let X := (1+α) • F
  let W := (2*(1+α⁻¹)) • (E+Y)
  let A : Ω → ℝ := fun _ => α
  have hx : MemLp X k μ := hF.1.const_smul _
  have hw : MemLp W k μ := (hE.1.add hY.1).const_smul _
  change MemLp (X + W + A) k μ ∧ lpNorm (X + W + A) k μ ≤ _
  refine ⟨(hx.add hw).add (memLp_const _),(lpNorm_add_le (hx.add hw) hk).trans
    (add_le_add ((lpNorm_add_le hx hk).trans (add_le_add ?_ ?_)) ?_)⟩
  · unfold X
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hF.2 (by positivity)
  · unfold W
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((lpNorm_add_le hE.1 hk).trans (add_le_add hE.2 hY.2)) (by positivity)
  · unfold A
    rw [lpNorm_const (zero_lt_one.trans_le hk).ne' (IsProbabilityMeasure.ne_zero μ),
      Real.norm_eq_abs,abs_of_pos hα,probReal_univ,Real.one_rpow,mul_one]

end

theorem lpNorm_rectangle_oscillation_le {U : Box 3} (P : Partition U)
    (l n : ℕ) (hsize : ∀ j i, (P.cell j).size i = 2^l)
    {S ν k : ℝ} (hν : 3 ≤ ν) (hS : ν ≤ S) (hd : dfix = 2 ∨ dfix = 3)
    (p : Axis → ℝ) (hp : ∑ i, (p i)^2 ≤ 1) (hk : 2 ≤ k) :
    let a := fun i : Axis => if i.val < dfix then S else ν
    let σ := lineStreamDiagonal dfix S ν
    let hσ := lineStreamDiagonal_pos (dfix:=dfix) (by linarith : 0 < S) (by linarith : 0 < ν)
    let m := dyadicStreamCutoff σ hσ (l+n) - dyadicStreamCutoff σ hσ l
    let E := fun ω => (Fintype.card P.Index:ℝ)⁻¹ * ∑ j, (P.cell j).oscillationEnergy ν m a p ω
    MemLp E (ENNReal.ofReal k) (environmentLaw dfix) ∧
      lpNorm E (ENNReal.ofReal k) (environmentLaw dfix) ≤
        82944*(Real.exp 2)^2*Real.pi*Real.log 2*k*meanStepT dfix S ν := by
  intro a σ hσ m E
  let _ : Nonempty P.Index := ⟨fun i => ⟨0,P.pos i⟩⟩
  let r := ⌈k⌉₊
  have hkr : k ≤ (r:ℝ) := Nat.le_ceil k
  have hrk : (r:ℝ) ≤ 2*k := by linarith only [Nat.ceil_lt_add_one (by linarith : 0 ≤ k),hk]
  have hr : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by linarith only [hkr,hk])
  have horder : ENNReal.ofReal k ≤ (r:ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hkr
  refine lpNorm_le_of_order_le horder (lpNorm_fintype_average_le
    (by exact_mod_cast hr : 1 ≤ (r:ℝ≥0∞)) (fun j => (P.cell j).oscillationEnergy ν m a p) ?_)
  intro j
  have h := (lpNorm_cutoff_oscillation_le (P.cell j) l n (hsize j) hν hS hd p hr).2
  have hs : 0 < S := by linarith
  have ht : 0 ≤ meanStepT dfix S ν := by unfold meanStepT; split <;> positivity
  refine ⟨h.1,h.2.trans ((mul_le_of_le_one_right (by positivity) hp).trans ?_)⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrk
    (by positivity : 0 ≤ 41472*(Real.exp 2)^2*Real.pi*Real.log 2)) ht).trans_eq (by ring)

/-- The two-sided bound for each deterministic normalized datum follows
from the three trial estimates, also tested at the exchanged datum. -/
theorem lpNorm_trial_quadratic {U : Box 3} (P : Partition U)
    (hU : 0 < U.volume) (heq : ∀ j k, (P.cell j).size = (P.cell k).size)
    {ν α B T D : ℝ} (hν : 0 < ν) (hα : 0 < α) {k : ℝ≥0∞} (hk : 1 ≤ k)
    (m₀ m₁ : StreamMultipliers dfix (2*Real.pi)) (a : Axis → ℝ) (ha : ∀ i, 0 < a i) :
    let μ := environmentLaw dfix
    let z := (Fintype.card P.Index:ℝ)⁻¹
    let m := m₁ - m₀
    let F := fun p q ω => z * (∑ j, (P.cell j).shiftedFineEnergy (P.cell_volume_pos j) hν m₀ m a p q ω) -
      (∑ i, (p i)^2 + ∑ i, (q i)^2)
    let E := fun p ω => z * ∑ j, (P.cell j).oscillationEnergy ν m a p ω
    let Y := fun p q ω => z * ∑ j, (P.cell j).projectionEnergy (P.cell_volume_pos j) hν m₀ m a p q ω
    (∀ p : Axis → ℝ, (∑ i, (p i)^2) ≤ 1 → MemLp (E p) k μ ∧ lpNorm (E p) k μ ≤ T) →
    (∀ p q : Axis → ℝ, (∑ i, (p i)^2) + (∑ i, (q i)^2) ≤ 1 →
      (MemLp (F p q) k μ ∧ lpNorm (F p q) k μ ≤ B) ∧ (MemLp (Y p q) k μ ∧ lpNorm (Y p q) k μ ≤ D)) →
    ∀ x : Axis⊕Axis → ℝ, (∑ i, (x i)^2) ≤ 1 →
      let X := fun ω => x ⬝ᵥ ((U.normalizedCoarseMatrix hU hν (multiplierPlaquette m₁ ω) a - 1) *ᵥ x)
      MemLp X k μ ∧ lpNorm X k μ ≤ 2*((1+α)*B + 2*(1+α⁻¹)*(T+D) + α) := by
  intro μ z m F E Y hE hFY x hx X
  let G := fun p q ω => (1+α)*F p q ω + 2*(1+α⁻¹)*(E p ω + Y p q ω) + α
  let R := fun p q ω => U.normalizedEnergyError ν (multiplierPlaquette m₁ ω) a p q
  have hG (p q : Axis → ℝ) (hpq : ∑ i, (p i)^2 + ∑ i, (q i)^2 ≤ 1) :
      MemLp (G p q) k μ ∧ lpNorm (G p q) k μ ≤ (1+α)*B + 2*(1+α⁻¹)*(T+D) + α ∧
        ∀ᵐ ω ∂μ, R p q ω ≤ G p q ω := by
    have hp : ∑ i, (p i)^2 ≤ 1 :=
      le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)) hpq
    obtain ⟨hf,hy⟩ := hFY p q hpq
    have h := lpNorm_trial_upper hk hα hf (hE p hp) hy
    exact ⟨h.1,h.2,ae_normalizedEnergyError_le P hU heq hν hα m₀ m₁ a ha p q hpq⟩
  let p := fun i => x (Sum.inl i)
  let q := fun i => x (Sum.inr i)
  have hpq : ∑ i, (p i)^2 + ∑ i, (q i)^2 ≤ 1 := by rw [Fintype.sum_sum_type] at hx; exact hx
  have he : X = R p q := by
    funext ω
    unfold X R Box.normalizedEnergyError
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,U.dot_normalizedCoarseMatrix_eq_coarseForm]
    have hc : x = Sum.elim p q := by funext i; cases i <;> rfl
    rw [hc,normalizedDatum_eq]
    simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,pow_two]
  rw [he]
  have hm : AEStronglyMeasurable (R p q) μ := by
    have h := U.measurable_coarseForm (fun _ _ => hν.le) (measurable_multiplierPlaquette m₁)
      (fun i => p i / Real.sqrt (a i),fun i => Real.sqrt (a i)*q i)
    exact (h.sub measurable_const).aestronglyMeasurable
  have h := hG q p (by rw [add_comm]; exact hpq)
  exact lpNorm_two_sided hk hm (hG p q hpq) ⟨h.1,h.2.1,h.2.2.mono fun ω hω =>
    (U.neg_normalizedEnergyError_le hU hν (multiplierPlaquette m₁ ω) a ha p q).trans hω⟩

end OrientedLines
