module

public import OrientedLines.Model.TrialMeans

/-! # The fine energy and its mean for the randomly shifted datum -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter Matrix
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem lpNorm_fintype_average_le {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [Nonempty J]
    {μ : Measure Ω} {k : ℝ≥0∞} (hk : 1 ≤ k) (X : J → Ω → ℝ) {B : ℝ}
    (hX : ∀ j, MemLp (X j) k μ ∧ lpNorm (X j) k μ ≤ B) :
    let Y := fun ω => (Fintype.card J:ℝ)⁻¹ * ∑ j, X j ω
    MemLp Y k μ ∧ lpNorm Y k μ ≤ B := by
  intro Y
  have he : Y = (Fintype.card J:ℝ)⁻¹ • (∑ j, X j) := by
    funext ω
    rw [Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  rw [he]
  refine ⟨(memLp_finsetSum' _ (fun j _ => (hX j).1)).const_smul _,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h := (lpNorm_sum_le (s:=univ) (fun j _ => (hX j).1) hk).trans (sum_le_sum fun j _ => (hX j).2)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Fintype.card J:ℝ)⁻¹)).trans_eq ?_
  rw [Finset.sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

theorem lpNorm_le_of_order_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p q : ℝ≥0∞} (hpq : p ≤ q) {X : Ω → ℝ} {B : ℝ} (hX : MemLp X q μ ∧ lpNorm X q μ ≤ B) :
    MemLp X p μ ∧ lpNorm X p μ ≤ B := by
  refine ⟨hX.1.mono_exponent hpq,le_trans ?_ hX.2⟩
  rw [← toReal_eLpNorm hX.1.aestronglyMeasurable,← toReal_eLpNorm hX.1.aestronglyMeasurable]
  exact ENNReal.toReal_mono hX.1.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hpq hX.1.aestronglyMeasurable)

/-- The squared fine response at the shifted datum in the trial inequality. -/
noncomputable def Discrete.Box.shiftedFineEnergy (U : Box 3) (hU : 0 < U.volume)
    {ν : ℝ} (hν : 0 < ν) (m₀ m : StreamMultipliers dfix (2*Real.pi))
    (a p q : Axis → ℝ) (ω : Environment dfix) : ℝ :=
  let c := Sum.elim p (fun i => q i - U.bandShift m a p ω i)
  ‖U.fineResponse hU hν (multiplierPlaquette m₀ ω)
    (datumEquiv 3 (Box.normalizationWeight a * c))‖^2

/-- We add the mean part at the random datum to the centered estimate.
The mean matrix and its defect are taken on one fixed reference cube. -/
theorem lpNorm_shiftedFineEnergy_sub_le {U : Box 3} (P : Partition U) (Q : Box 3)
    (hQ : 0 < Q.volume) (hsize : ∀ j, Q.size = (P.cell j).size)
    {ν : ℝ} (hν : 0 < ν) (m₀ m : StreamMultipliers dfix (2*Real.pi))
    (a : Axis → ℝ) (ha : ∀ i, 0 < a i) (hcan : Q.CanonicalMean hQ hν m₀ a)
    (p q : Axis → ℝ) (hpq : ∑ i, (p i)^2 + ∑ i, (q i)^2 ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) {V ε : ℝ} :
    let μ := environmentLaw dfix
    let H := fun j => (P.cell j).bandShift m a p
    let c := fun j ω => Sum.elim p (fun i => q i - H j ω i)
    let N : P.Index → Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun j i l =>
      ∫ ω, (P.cell j).normalizedCoarseMatrix (P.cell_volume_pos j) hν (multiplierPlaquette m₀ ω) a i l ∂μ
    let Y := fun j => (P.cell j).shiftedFineEnergy (P.cell_volume_pos j) hν m₀ m a p q
    let X := fun ω => (Fintype.card P.Index:ℝ)⁻¹ *
      ∑ j, (Y j ω - c j ω ⬝ᵥ (N j *ᵥ c j ω))
    (∀ j, (∫ ω, ∑ i, (H j ω i)^2 ∂μ) ≤ V) →
    (MemLp X k μ ∧ lpNorm X k μ ≤ ε) →
    let F := fun ω => (Fintype.card P.Index:ℝ)⁻¹ * (∑ j, Y j ω) - (∑ i, (p i)^2 + ∑ i, (q i)^2)
    MemLp F k μ ∧ lpNorm F k μ ≤ Q.meanGradientDefect hQ hν m₀ a +
      2*Real.exp 2*Real.sqrt k*Real.sqrt V + 2*(Real.exp 2)^2*k*V + ε := by
  intro μ H c N Y X hV hX F
  let _ : Nonempty P.Index := ⟨fun i => ⟨0,P.pos i⟩⟩
  let Z := fun j ω => c j ω ⬝ᵥ (N j *ᵥ c j ω) - (∑ i, (p i)^2 + ∑ i, (q i)^2)
  let B := Q.meanGradientDefect hQ hν m₀ a + 2*Real.exp 2*Real.sqrt k*Real.sqrt V + 2*(Real.exp 2)^2*k*V
  have hZ (j : P.Index) : MemLp (Z j) k μ ∧ lpNorm (Z j) k μ ≤ B := by
    obtain ⟨hc,hd⟩ := Q.canonicalMean_of_size_eq hQ hν m₀ a (P.cell j) (P.cell_volume_pos j) (hsize j) hcan
    have h := lpNorm_shifted_expected_fine_energy_le (P.cell j) (P.cell_volume_pos j)
      hν m₀ a ha hc.1 hc.2 p q hpq (H j) (isLineForm_bandShift _ _ _ _) hk
    refine ⟨h.1,h.2.trans ?_⟩
    unfold B
    rw [← hd]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hV j))
      (by positivity))) (mul_le_mul_of_nonneg_left (hV j) (by positivity))
  have hk' : 1 ≤ (k:ℝ≥0∞) := by exact_mod_cast hk
  have h := lpNorm_fintype_average_le hk' Z hZ
  have he : F = (fun ω => (Fintype.card P.Index:ℝ)⁻¹ * ∑ j, Z j ω) + X := by
    funext ω
    simp only [F,X,Z,Pi.add_apply,sum_sub_distrib,Finset.sum_const,card_univ,nsmul_eq_mul]
    rw [mul_sub,inv_mul_cancel_left₀ (by positivity)]
    ring
  rw [he]
  exact ⟨h.1.add hX.1,(lpNorm_add_le h.1 hk').trans (add_le_add h.2 hX.2)⟩

end OrientedLines
