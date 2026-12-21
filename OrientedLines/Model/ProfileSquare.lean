module

public import OrientedLines.Model.FourierProjection

/-! # Summation of squared low-frequency fields over a rectangular partition -/

@[expose] public section
open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Analysis

/-- The same Taylor coefficients work for every cell. We first take
Cauchy–Schwarz in the Taylor series, then sum the averages of the squares.
The factors `y` may depend on the field. -/
theorem exists_profile_square_majorant {Ω J : Type*} [MeasurableSpace Ω]
    [Fintype J] {V : J → Type*} [∀ j, Fintype (V j)] {μ : Measure Ω}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {B : ℝ} (hB : 0 ≤ B)
    (e : ℕ ≃ ℕ × ℕ × ℕ)
    (f y : (j : J) → V j → Ω → ℝ) (A : J → Ω → ℝ)
    (hy : ∀ j x ω, 0 ≤ y j x ω)
    (hA : ∀ j ω, ∑ x, y j x ω ≤ 18 * A j ω)
    (a : J → ℕ → Ω → ℝ) (w : (j : J) → ℕ → V j → ℝ)
    (hw : ∀ j n x, |w j n x| ≤ 1)
    (hf : ∀ j x, ∀ᵐ ω ∂μ, HasSum
      (fun n => lineProfileWeight e n * w j n x * a j n ω) (f j x ω))
    (hbound : ∀ n,
      let Z := fun ω => (Fintype.card J : ℝ)⁻¹ * ∑ j, (a j n ω)^2 * A j ω
      MemLp Z p μ ∧ lpNorm Z p μ ≤ B) :
    ∃ G : Ω → ℝ, MemLp G p μ ∧ lpNorm G p μ ≤ 18 * (Real.exp 3)^2 * B ∧
      ∀ᵐ ω ∂μ, (Fintype.card J : ℝ)⁻¹ * (∑ j, ∑ x, (f j x ω)^2 * y j x ω) ≤ G ω := by
  let t := lineProfileWeight e
  have ht (n : ℕ) : 0 ≤ t n := (lineProfileWeight_pos e n).le
  have ht' := hasSum_lineProfileWeight e
  let c := (Fintype.card J : ℝ)⁻¹
  let Z := fun n ω => c * ∑ j, (a j n ω)^2 * A j ω
  have hm (n : ℕ) : MemLp (t n • Z n) p μ := (hbound n).1.const_smul _
  have hb (n : ℕ) : lpNorm (t n • Z n) p μ ≤ t n * B := by
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (ht n)]
    exact mul_le_mul_of_nonneg_left (hbound n).2 (ht n)
  obtain ⟨H,hH,hH'⟩ := exists_profile_tail_majorant hp (fun n => t n • Z n)
    (fun n => t n * B) (fun n => mul_nonneg (ht n) hB) (ht'.mul_right B).summable hm hb
  let C := 18 * Real.exp 3
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C • (H : Ω → ℝ), (Lp.memLp H).const_smul _, ?_, ?_⟩
  · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hC,
      ← toReal_eLpNorm (Lp.memLp H).aestronglyMeasurable, ← Lp.norm_def]
    rw [(ht'.mul_right B).tsum_eq] at hH'
    exact (mul_le_mul_of_nonneg_left hH' hC).trans_eq (by dsimp [C]; ring)
  filter_upwards [hH,ae_all_iff.2 fun j => ae_all_iff.2 (hf j)] with ω hmaj hω
  let u := fun (m : ℕ) (j : J) (x : V j) =>
    ∑ n ∈ range m, t n * w j n x * a j n ω
  have hu (m : ℕ) (j : J) (x : V j) :
      u m j x ^ 2 ≤ Real.exp 3 * ∑ n ∈ range m, t n * (a j n ω)^2 := by
    have h := ht'.summable.sum_le_tsum (range m) (fun n _ => ht n)
    rw [ht'.tsum_eq] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h
      (sum_nonneg fun n _ => mul_nonneg (ht n) (sq_nonneg (a j n ω))))
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun n _ => ht n
    · exact fun n _ => mul_nonneg (ht n) (sq_nonneg _)
    · intro n _
      rw [mul_pow,mul_pow,←mul_assoc,←pow_two]
      have hsq : (w j n x)^2 ≤ 1 := by nlinarith [sq_abs (w j n x), hw j n x, abs_nonneg (w j n x)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hsq) (sq_nonneg _)
  have hl : Tendsto (fun m => c * ∑ j, ∑ x, u m j x ^ 2 * y j x ω) atTop
      (𝓝 (c * ∑ j, ∑ x, (f j x ω)^2 * y j x ω)) :=
    tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun x _ =>
      ((hω j x).tendsto_sum_nat.pow 2).mul tendsto_const_nhds)
  apply le_of_tendsto hl
  filter_upwards with m
  have hcell (j : J) :
      ∑ x, u m j x ^ 2 * y j x ω ≤ C * ∑ n ∈ range m, t n * ((a j n ω)^2 * A j ω) := by
    refine (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hu m j x) (hy j x ω))).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hA j ω)
      (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun n _ => mul_nonneg (ht n) (sq_nonneg _)))).trans_eq ?_
    simp only [C,Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun n _ => by ring
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => hcell j))
    (show 0 ≤ c by dsimp [c]; positivity)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm,Pi.smul_apply,smul_eq_mul,hmaj.2]
  have hsum := hmaj.1.sum_le_tsum (range m) (fun n _ => abs_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hC)
  rw [mul_left_comm c, Finset.mul_sum (range m)]
  apply mul_le_mul_of_nonneg_left _ hC
  apply sum_le_sum
  intro n _
  rw [← Finset.mul_sum,mul_left_comm]
  exact le_abs_self _

open Discrete
open scoped RealInnerProductSpace
variable {dfix : ℕ}
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Pointwise expansion of the actual scaled drift band. Each normalized
form is orthogonal to every fine plaquette, including those in other cells. -/
theorem exists_ae_scaled_band_profiles (e : ℕ ≃ ℕ × ℕ × ℕ)
    (U : Box 3) {R L : ℝ} (hR : 1 ≤ R) (hRL : R ≤ L) (hsize : ∀ i, (U.size i:ℝ) ≤ R)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (hσ : ∀ i j, 0 < σ i j) (i : OrientedAxis dfix) :
    let hR₀ := zero_lt_one.trans_le hR
    let hL₀ := hR₀.trans_le hRL
    let m₀ := lineCutoffMultipliers σ hσ (inv_pos.mpr hR₀)
    let m := scaledBandDriftMultiplier (σ i) (hσ i) hR₀ hL₀
    ∃ (a : ℕ → lp (fun _ : LineIndex dfix => ℝ) 2) (w : ℕ → ↥U.vertices → ℝ),
      (∀ n, ‖a n‖^2 ≤ 1) ∧ (∀ n b, |a n b| ≤ 1/R) ∧
      (∀ n x l r, ⟪a n,streamLineCoeffs m₀ x l r⟫ = 0) ∧
      (∀ n x, |w n x| ≤ 1) ∧
      ∀ x : ↥U.vertices, ∀ᵐ ω ∂environmentLaw dfix,
        HasSum (fun n => lineProfileWeight e n * w n x * lineField dfix (a n) ω)
          (realPartLp (translateLpC x.val (multiplierField i m)) ω) := by
  let hR₀ := zero_lt_one.trans_le hR
  let hL₀ := hR₀.trans_le hRL
  let m₀ := lineCutoffMultipliers σ hσ (inv_pos.mpr hR₀)
  let m := scaledBandDriftMultiplier (σ i) (hσ i) hR₀ hL₀
  let KR := ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr hR₀)
  have hcard : Fintype.card {j : Axis // j ≠ i.1} = 2 := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]; decide
  let e' : Fin 2 ≃ {j : Axis // j ≠ i.1} := Fintype.equivOfCardEq (by simp [hcard])
  have hreal (j) k : (torusCoeff (m₀ i j) k).im = 0 :=
    cutLp_coeff_real _ (ballComplCutoff_neg_mem (hσ i) (inv_pos.mpr hR₀)) j k
  have hhigh (j : {j : Axis // j ≠ i.1}) :
      ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} (2*Real.pi),
        ∑ k, ‖θ k‖^2 < (R⁻¹)^2 → m₀ i j θ = 0 := by
    filter_upwards [(memLp_cutMul (σ i) KR.measurableSet' KR.bound_pos KR.le_denom j 2).coeFn_toLp]
      with θ hθ hθ'
    rw [show m₀ i j θ = _ from hθ,cutMul,Set.indicator_of_notMem]
    simpa [KR,ballComplCutoff_set] using not_le_of_gt hθ'
  obtain ⟨a,w,ha,hb,hc,hw,hf⟩ := exists_global_line_profile_expansion_on_box e m₀ U R hR hsize
    i e' m (norm_scaledBandDriftMultiplier_le hcard (σ i) (hσ i) hR hRL)
    (ae_scaledBandDriftMultiplier_support (σ i) (hσ i) hR₀ hL₀ hRL) hreal hhigh
  refine ⟨a,w,ha,hb,hc,hw,?_⟩
  intro x
  let g := fun n => (lineProfileWeight e n * w n x) • lineField dfix (a n)
  have hg : Summable (fun n => ‖g n‖) := (hasSum_lineProfileWeight e).summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => by
      dsimp [g]
      rw [norm_smul,Real.norm_eq_abs,abs_mul,(lineField dfix).norm_map,
        abs_of_pos (lineProfileWeight_pos e n)]
      have hn : ‖a n‖ ≤ 1 := by nlinarith [ha n,norm_nonneg (a n)]
      exact mul_le_of_le_one_right (mul_nonneg (lineProfileWeight_pos e n).le (abs_nonneg _))
        hn |>.trans (mul_le_of_le_one_right (lineProfileWeight_pos e n).le (hw n x)))
  have h := Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hg)
  rw [(hf x).tsum_eq] at h
  filter_upwards [h,ae_all_iff.2 (fun n => Lp.coeFn_smul
    (lineProfileWeight e n * w n x) (lineField dfix (a n)))] with ω hω hω'
  exact hω.congr_fun (fun n => by simpa only [g,Pi.smul_apply,smul_eq_mul] using (hω' n).symm)

end OrientedLines
