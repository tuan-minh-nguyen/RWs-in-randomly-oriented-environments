module

public import OrientedLines.Model.TransverseOccupationMoments
public import OrientedLines.Model.OneDirectionAxialQV
import OrientedLines.Analysis.FourierEnergy

/-!
# A positive discrete heat majorant for the low-frequency cutoff

The sharp Fourier mask is dominated by three times an even step
multiplier power. This replaces the oscillatory cutoff convolution
by the nonnegative transition law of the original transverse chain.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set Filter OrientedLines.Analysis
open scoped ENNReal NNReal Topology
namespace OrientedLines

local instance lowFrequencyPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private abbrev Free := {j : Axis // j ≠ 0}
private abbrev Torus := Free → AddCircle (2 * Real.pi)
private noncomputable abbrev μT := torusMeasure Free (2 * Real.pi)

/-- The even integer heat time used to dominate the sharp cutoff. -/
noncomputable def lowFreqHeatTime (R : ℝ) : ℕ := 2 * ⌈R ^ 2⌉₊

private theorem denom_half_le_torusNorm (θ : Torus) :
    denom (fun _ => (1 / 2 : ℝ)) θ ≤ (∑ j, ‖θ j‖ ^ 2) / 2 := by
  let x (j : Free) := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (θ j) : ℝ)
  have hx (j : Free) : |x j| ≤ Real.pi := by
    have H := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (θ j)).2
    change -Real.pi < x j ∧ x j ≤ -Real.pi + 2 * Real.pi at H
    exact abs_le.mpr ⟨H.1.le, by linarith only [H.2]⟩
  have hθ : (fun j => (x j : AddCircle (2 * Real.pi))) = θ :=
    funext fun _ => AddCircle.coe_equivIoc
  have hn (j : Free) : ‖θ j‖ ^ 2 = x j ^ 2 := by
    have he : ‖θ j‖ = |x j| := by
      rw [← congrFun hθ j]
      apply (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).2
      simpa [abs_of_pos (show 0 < 2 * Real.pi by positivity)] using hx j
    rw [he, sq_abs]
  rw [← hθ, denom_half_coe]
  have hn' (j : Free) : ‖(x j : AddCircle (2 * Real.pi))‖ ^ 2 = x j ^ 2 := by
    rw [congrFun hθ, hn]
  simp_rw [hn']
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  have hsin : Real.sin (x j / 2) ^ 2 ≤ (x j / 2) ^ 2 := by
    have hA := Real.abs_sin_le_abs (x := x j / 2)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hA 2
  have he := Real.cos_two_mul' (x j / 2)
  rw [show 2 * (x j / 2) = x j by ring] at he
  rw [he]
  nlinarith only [hsin, Real.sin_sq_add_cos_sq (x j / 2)]

/-- Outside the high-frequency region, the discrete heat multiplier at an even
time of order (R^2) is bounded below by (1/3). -/
theorem lowFreqHeatTime_multiplier_ge {R : ℝ} (hR : 1 ≤ R) (θ : {j : Axis // j ≠ 0} → AddCircle (2 * Real.pi))
    (hθ : ∑ j, ‖θ j‖ ^ 2 ≤ R⁻¹ ^ 2) :
    1 / 3 ≤ (1 - denom (fun _ => (1 / 2 : ℝ)) θ / 3) ^ lowFreqHeatTime R := by
  let D := denom (fun _ => (1 / 2 : ℝ)) θ
  have hD : 0 ≤ D := (transverse_denom_bounds θ).1
  have hD' : D ≤ R⁻¹ ^ 2 / 2 :=
    (denom_half_le_torusNorm θ).trans (div_le_div_of_nonneg_right hθ (by norm_num))
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hR2 : 1 ≤ R ^ 2 := by nlinarith only [hR, sq_nonneg (R-1)]
  have hceil : (⌈R ^ 2⌉₊ : ℝ) ≤ 2 * R ^ 2 :=
    (Nat.ceil_lt_add_one (sq_nonneg R)).le.trans (by linarith only [hR2])
  have hsmall : D / 3 ≤ 1 / (6 * R ^ 2) := by
    refine (div_le_div_of_nonneg_right hD' (by norm_num : (0 : ℝ) ≤ 3)).trans_eq ?_
    field_simp [hRpos.ne']
    norm_num
  have h2r : ((lowFreqHeatTime R : ℕ) : ℝ) ≤ 4 * R ^ 2 := by
    dsimp [lowFreqHeatTime]
    push_cast
    linarith only [hceil]
  have hterm : (lowFreqHeatTime R : ℝ) * (D / 3) ≤ 2 / 3 := by
    calc
      _ ≤ (4 * R ^ 2) * (1 / (6 * R ^ 2)) :=
        mul_le_mul h2r hsmall (by positivity) (by positivity)
      _ = _ := by field_simp [hRpos.ne']; ring
  have hinv : R⁻¹ ≤ 1 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1) hR
  have hbern : (-2 : ℝ) ≤ -D / 3 := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr hRpos.le) hinv 2
    norm_num at h
    rw [inv_pow] at hD'
    linarith only [hD', h]
  have h := one_add_mul_le_pow hbern (lowFreqHeatTime R)
  rw [show 1 + -D / 3 = 1 - D / 3 by ring] at h
  have h' : (1 / 3 : ℝ) ≤ 1 + (lowFreqHeatTime R : ℝ) * (-D / 3) := by
    nlinarith only [hterm]
  exact h'.trans h

private theorem lowFreqMultiplier_mae (K : Cutoff (fun _ : Free => (1 / 2 : ℝ)) (2 * Real.pi)) :
    (torusCharLp (T := 2 * Real.pi) (0 : TorusIndex 0) - indicatorLp K) =ᵐ[μT]
      K.setᶜ.indicator (fun _ => (1 : ℂ)) := by
  have h0 := (memLp_torusChar (T := 2 * Real.pi) (0 : TorusIndex 0) 2).coeFn_toLp
  have hK : indicatorLp K =ᵐ[μT] K.set.indicator (fun _ => (1 : ℂ)) := MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_sub (torusCharLp (T := 2 * Real.pi) (0 : TorusIndex 0)) (indicatorLp K),
    h0, hK] with θ h₁ h₂ h₃
  rw [h₁, Pi.sub_apply]
  change torusCharLp (T := 2 * Real.pi) (0 : TorusIndex 0) θ = torusChar 0 θ at h₂
  rw [h₂, h₃, torusChar_zero]
  by_cases hθ : θ ∈ K.set <;> simp [hθ]

/-- Domination of the sharp residual multiplier by a positive heat kernel. -/
theorem ae_lowFreqMultiplier_sq_le_heat {R : ℝ} (hR : 1 ≤ R) :
    let K := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ 0} => by norm_num :
        ∀ _ : {j : Axis // j ≠ 0}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le hR))
    let m := torusCharLp (T := 2 * Real.pi) (0 : TorusIndex 0) - indicatorLp K
    ∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ 0} (2 * Real.pi),
      ‖m θ‖ ^ 2 ≤ 3 * (1 - denom (fun _ => (1 / 2 : ℝ)) θ / 3) ^ lowFreqHeatTime R := by
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : Free => by norm_num : ∀ _ : Free, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  filter_upwards [lowFreqMultiplier_mae K] with θ hθ
  rw [hθ]
  by_cases h : θ ∈ K.set
  · have h' : θ ∉ K.setᶜ := by simpa using h
    rw [indicator_of_notMem h', norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    unfold lowFreqHeatTime
    rw [pow_mul]
    positivity
  · have h' : θ ∈ K.setᶜ := h
    rw [indicator_of_mem h', norm_one, one_pow]
    have he := lowFreqHeatTime_multiplier_ge hR θ (by
      change θ ∉ K.set at h
      rw [ballComplCutoff_set] at h
      exact (not_le.mp h).le)
    linarith only [he]

private theorem norm_sq_charSum (y : ℕ → TorusIndex 0) (N : ℕ) (θ : Torus) :
    ((‖∑ k ∈ Finset.range N, torusChar (y k) θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, torusChar (y k - y l) θ := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    by rw [mul_comm]; exact torusChar_conj_mul (y l) (y k) θ

private theorem integral_heat_charSum (q : ℕ) (y : ℕ → TorusIndex 0) (N : ℕ) :
    (∫ θ, (1 - denom (fun _ => (1 / 2 : ℝ)) θ / 3) ^ q *
      ‖∑ k ∈ Finset.range N, torusChar (y k) θ‖ ^ 2 ∂μT) =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, transverseMarkMass q (y l - y k) := by
  let F (k l : ℕ) (θ : Torus) :=
    torusChar (y k - y l) θ * (1 - (denom (fun _ => (1 / 2 : ℝ)) θ : ℂ) / 3) ^ q
  have hF (k l : ℕ) : Integrable (F k l) μT := by
    have hc : Continuous (F k l) :=
      (continuous_torusChar _).mul ((continuous_const.sub
        ((Complex.continuous_ofReal.comp (continuous_denom _)).div_const 3)).pow q)
    refine Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun θ => ?_)
    dsimp only [F]
    rw [norm_mul, norm_torusChar, one_mul, norm_pow, ← Complex.ofReal_ofNat 3, ← Complex.ofReal_div,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h := transverse_denom_bounds θ
    have ha : |1 - denom (fun _ => (1 / 2 : ℝ)) θ / 3| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [h.2], by linarith only [h.1]⟩
    exact pow_le_one₀ (abs_nonneg _) ha
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  have he (θ : Torus) :
      ((1 - (denom (fun _ => (1 / 2 : ℝ)) θ : ℂ) / 3) ^ q) *
        ((‖∑ k ∈ Finset.range N, torusChar (y k) θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, F k l θ := by
    rw [norm_sq_charSum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
  simp_rw [← Complex.ofReal_pow ‖∑ k ∈ Finset.range N, torusChar (y k) _‖ 2, he]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hF k l]
  simp_rw [integral_finsetSum _ fun l _ => hF _ l, transverseMarkMass_fourier]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    simp [F, neg_sub]

private theorem lineField_shiftSum_eq (m : Lp ℂ 2 μT) (y : ℕ → TorusIndex 0) (N : ℕ) :
    let i : OrientedAxis 1 := ⟨0, by decide⟩
    realPartLp (multiplierField i (∑ k ∈ Finset.range N, charMul (y k) m)) =
      ∑ k ∈ Finset.range N,
        transLp (liftMarkPlane (y k)) (realPartLp (multiplierField i m)) := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  change realPartLp (multiplierField i (∑ k ∈ Finset.range N, charMul (y k) m)) = _
  rw [multiplierField_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← realPartLp_translate, translateLpC_multiplierField, transversePart_liftMarkPlane]

theorem ae_lineField_shiftSum_eq (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ 0} (2 * Real.pi))) (y : ℕ → TorusIndex 0) (N : ℕ) :
    let i : OrientedAxis 1 := ⟨0, by decide⟩
    realPartLp (multiplierField i (∑ k ∈ Finset.range N, charMul (y k) m)) =ᵐ[environmentLaw 1]
      fun ω => ∑ k ∈ Finset.range N, realPartLp (multiplierField i m) (translate (liftMarkPlane (y k)) ω) := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let g := realPartLp (multiplierField i m)
  change realPartLp (multiplierField i (∑ k ∈ Finset.range N, charMul (y k) m)) =ᵐ[environmentLaw 1] _
  rw [lineField_shiftSum_eq]
  have h₁ := Lp.coeFn_finsetSum (s := Finset.range N) (fun k => transLp (liftMarkPlane (y k)) g)
  have h₂ := ae_all_iff.2 (fun k : ℕ => coeFn_transLp (liftMarkPlane (y k)) g)
  filter_upwards [h₁, h₂] with ω hh ht
  rw [hh, Finset.sum_apply]
  change (∑ k ∈ Finset.range N, transLp (liftMarkPlane (y k)) g ω) =
    ∑ k ∈ Finset.range N, g (translate (liftMarkPlane (y k)) ω)
  exact Finset.sum_congr rfl fun k _ => ht k

/-- Given any deterministic transverse path, the (L^2) energy of the
sum of shifted residual multipliers is bounded by the heat-smoothed
intersection count of that path. -/
theorem lowFreq_shift_sum_energy_le {R : ℝ} (hR : 1 ≤ R) (y : ℕ → TorusIndex 0) (N : ℕ) :
    let K := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ 0} => by norm_num :
        ∀ _ : {j : Axis // j ≠ 0}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le hR))
    let m := torusCharLp (T := 2 * Real.pi) (0 : TorusIndex 0) - indicatorLp K
    ‖∑ k ∈ Finset.range N, charMul (y k) m‖ ^ 2 ≤
      3 * ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        transverseMarkMass (lowFreqHeatTime R) (y l - y k) := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : Free => by norm_num : ∀ _ : Free, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  let m := torusCharLp (T := 2 * Real.pi) (0 : TorusIndex 0) - indicatorLp K
  let U : Lp ℂ 2 μT := ∑ k ∈ Finset.range N, charMul (y k) m
  let h (θ : Torus) : ℝ := (1 - denom (fun _ => (1 / 2 : ℝ)) θ / 3) ^ lowFreqHeatTime R
  let S (θ : Torus) : ℂ := ∑ k ∈ Finset.range N, torusChar (y k) θ
  change ‖U‖ ^ 2 ≤ _
  rw [norm_torusLp_sq i, ← integral_heat_charSum, ← integral_const_mul]
  have hi : Integrable (fun θ => ‖U θ‖ ^ 2) μT :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  have hC : Continuous (fun θ => 3 * (h θ * ‖S θ‖ ^ 2)) := by
    have hs : Continuous S := continuous_finsetSum _ fun k _ => continuous_torusChar _
    have hh : Continuous h := (continuous_const.sub ((continuous_denom _).div_const 3)).pow _
    exact continuous_const.mul (hh.mul (hs.norm.pow _))
  have hci : Integrable (fun θ => 3 * (h θ * ‖S θ‖ ^ 2)) μT :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply integral_mono_ae hi hci
  have hU₁ := coeFn_finset_sum (Finset.range N) (fun k => charMul (y k) m)
  have hU₂ := ae_all_iff.2 (fun k : ℕ => coeFn_charMul (y k) m)
  filter_upwards [hU₁, hU₂, ae_lowFreqMultiplier_sq_le_heat hR] with θ h₁ h₂ h₃
  have he : U θ = S θ * m θ := by
    rw [h₁]
    simp_rw [h₂]
    exact (Finset.sum_mul _ _ _).symm
  rw [he, norm_mul, mul_pow]
  have hD := mul_le_mul_of_nonneg_left h₃ (sq_nonneg ‖S θ‖)
  exact hD.trans_eq (by dsimp only [h]; ring)

end OrientedLines
