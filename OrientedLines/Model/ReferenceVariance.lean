module

public import OrientedLines.Model.ReferencePair

/-! # Single-band estimates for the reference corrector in Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

variable {r R : ℝ}

/-- On the annulus, λ = denom/2 is at least νr²/8. -/
theorem reference_denom_lower {ι : Type*} [Fintype ι] {σ : ι → ℝ}
    (hν : 0 < ν) (hσ : ∀ j, ν ≤ σ j) (hr : 0 < r) {θ : ι → AddCircle (2*Real.pi)}
    (hθ : θ ∈ (annulusCutoff (fun j => hν.trans_le (hσ j)) hr R).set) :
    ν*r^2/4 ≤ denom σ θ := by
  have h := denom_torusRadius_lower (fun j => σ j/ν) (fun j => (one_le_div₀ hν).mpr (hσ j)) θ
  have he : denom (fun j => σ j/ν) θ = denom σ θ / ν := by
    rw [denom,denom,Finset.sum_div]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he,torusRadius_sq,le_div_iff₀ hν] at h
  have h₁ : r^2 < ∑ j, ‖θ j‖^2 := hθ.1
  nlinarith [mul_le_mul_of_nonneg_right h₁.le hν.le]

theorem reference_inverse_norm_le {ι : Type*} [Fintype ι] {σ : ι → ℝ}
    (hν : 0 < ν) (hσ : ∀ j, ν ≤ σ j) (hr : 0 < r) (R : ℝ) :
    let h := fun j => hν.trans_le (hσ j)
    ‖inverseCutLp (annulusCutoff h hr R)‖^2 ≤
      2/(ν*r^2) * referenceIntegral h hr R := by
  intro h
  let K := annulusCutoff h hr R
  let μ := torusMeasure ι (2*Real.pi)
  let g := fun θ => K.set.indicator (fun θ => 2 / denom σ θ) θ
  have hg (θ) : g θ = 2 * ‖inverseCutMul K θ‖ := by
    by_cases hθ : θ ∈ K.set
    · have hd := reference_denom_lower hν hσ hr (R:=R) hθ
      have hp : 0 ≤ denom σ θ := (by positivity : 0 ≤ ν*r^2/4).trans hd
      simp [g,inverseCutMul,Set.indicator_of_mem hθ,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg hp,div_eq_mul_inv]
    · simp [g,inverseCutMul,Set.indicator_of_notMem hθ]
  have hg' : Integrable g μ := by
    rw [funext hg]
    exact ((memLp_inverseCutMul K).integrable (by norm_num)).norm.const_mul 2
  rw [l2_norm_sq_eq_integral,referenceIntegral,← integral_indicator K.measurableSet',← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun θ => sq_nonneg _) (hg'.const_mul _)
  filter_upwards [(memLp_inverseCutMul K).coeFn_toLp] with θ hθ
  change ‖inverseCutLp K θ‖^2 ≤ _ * g θ
  rw [inverseCutLp,hθ,hg θ]
  by_cases hm : θ ∈ K.set
  · have hd := reference_denom_lower hν hσ hr (R:=R) hm
    have hp : 0 < denom σ θ := (by positivity : 0 < ν*r^2/4).trans_le hd
    have hx : ‖inverseCutMul K θ‖ ≤ 4/(ν*r^2) := by
      simp only [inverseCutMul,Set.indicator_of_mem hm,norm_inv,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hp]
      rw [inv_le_iff_one_le_mul₀ hp,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith
    nlinarith only [mul_le_mul_of_nonneg_right hx (norm_nonneg (inverseCutMul K θ)),
      show 4/(ν*r^2) * ‖inverseCutMul K θ‖ = 2/(ν*r^2) * (2*‖inverseCutMul K θ‖) by ring]
  · simp [inverseCutMul,Set.indicator_of_notMem hm]

theorem referencePotential_norm_le {a : Axis → ℝ}
    (Ks : ∀ i : OrientedAxis dfix, Cutoff (fun j : {j : Axis // j ≠ i.1} => a j.1) (2*Real.pi))
    (p : Axis → ℝ) :
    ‖referencePotential Ks p‖^2 ≤ ∑ i : OrientedAxis dfix, (2*p i.1)^2 * ‖inverseCutLp (Ks i)‖^2 := by
  let m := fun i : OrientedAxis dfix => (2*p i.1 : ℝ) • inverseCutLp (Ks i)
  have he : referencePotential Ks p = realPartLp (∑ i, multiplierField i (m i)) := by
    rw [map_sum,referencePotential]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [referenceAxisPotential,smul_smul,mul_comm]
    unfold m
    rw [← map_smul]
    congr 1
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),← multiplierField_smul,
      ← RCLike.real_smul_eq_coe_smul]
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_realPartLp_le _) 2).trans ?_
  rw [norm_sq_sum_multiplierField]
  simp only [m,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,le_refl]


theorem oriented_sum_sq_le (dfix : ℕ) (p : Axis → ℝ) :
    (∑ i : OrientedAxis dfix, p i.1^2) ≤ ∑ j, p j^2 := by
  rw [← Finset.sum_subtype (univ.filter fun j : Axis => (j:ℕ)<dfix)
    (by simp) (fun j => p j^2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

theorem log_band_ratio_le (hr : 0 < r) (hR : r ≤ R) (h₂ : R ≤ 2*r) : Real.log (R/r) ≤ 1 := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos (hr.trans_le hR) hr)
  linarith [(div_le_iff₀ hr).mpr h₂]

variable (hs : 0 < S) (hν : 0 < ν) (hr : 0 < r)
  (hdim : dfix = 2 ∨ dfix = 3) (hR : r ≤ R) (hR' : R ≤ 1) (h₂ : R ≤ 2*r)

include hdim hR hR' h₂ in
theorem band_referenceIntegral_le (i : OrientedAxis dfix) :
    referenceIntegral (lineStreamDiagonal_pos hs hν i) hr R ≤ ν*meanStepT dfix S ν := by
  obtain ⟨_,h⟩ := line_referenceIntegral_bounds hdim hs hν hr hR hR' i
  have ht : 0 < meanStepT dfix S ν := by unfold meanStepT; split <;> positivity
  let c := ν*meanStepT dfix S ν / Real.pi
  have hc : 0 ≤ c := by unfold c; positivity
  have h₁ : c * Real.log (R/r) ≤ c := mul_le_of_le_one_right hc (log_band_ratio_le hr hR h₂)
  have h₃ : c * R^2 ≤ c := mul_le_of_le_one_right hc
    (pow_le_one₀ (hr.le.trans hR) hR')
  have h₄ : 3*c ≤ ν*meanStepT dfix S ν := by
    unfold c
    rw [← mul_div_assoc,div_le_iff₀ Real.pi_pos,mul_comm 3]
    exact mul_le_mul_of_nonneg_left Real.pi_gt_three.le (by positivity)
  change _ - c * Real.log (R/r) ≤ c * R^2 / 4 at h
  linarith

include hdim hR hR' h₂ in
theorem band_reference_gradient_le (p : Axis → ℝ) (hp : ∑ j, p j^2 ≤ 1) :
    (∑ j, lineWeights dfix S ν j * ‖gradientLp j (referenceCorrector dfix hs hν hr R p)‖^2) ≤
      2 * ν * meanStepT dfix S ν / S := by
  let i : OrientedAxis dfix := ⟨0,by change 0 < dfix; omega⟩
  have ht : 0 < meanStepT dfix S ν := by unfold meanStepT; split <;> positivity
  have hI := band_referenceIntegral_le hs hν hr hdim hR hR' h₂ i
  rw [stationary_gradient hs hν hr hdim hR hR' p i,mul_assoc 2 ν]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hI (by norm_num : (0:ℝ) ≤ 2)) hs.le)
    (by positivity)).trans (mul_le_of_le_one_right (by positivity) ((oriented_sum_sq_le dfix p).trans hp))

include hdim hR hR' h₂ in
theorem band_reference_corrector_le (hsν : ν ≤ S) (p : Axis → ℝ) (hp : ∑ j, p j^2 ≤ 1) :
    S*r^2 * ‖referenceCorrector dfix hs hν hr R p‖^2 ≤ 8 * meanStepT dfix S ν := by
  let K := referenceCutoffs dfix hs hν hr R
  have ht : 0 < meanStepT dfix S ν := by unfold meanStepT; split <;> positivity
  have hinv (i : OrientedAxis dfix) : ‖inverseCutLp (K i)‖^2 ≤ 2/(ν*r^2) * (ν*meanStepT dfix S ν) := by
    have ha (j) : ν ≤ lineStreamDiagonal dfix S ν i j := by
      unfold lineStreamDiagonal
      split <;> first | exact hsν | exact le_rfl
    exact (reference_inverse_norm_le hν ha hr R).trans (mul_le_mul_of_nonneg_left
      (band_referenceIntegral_le hs hν hr hdim hR hR' h₂ i) (by positivity))
  refine (mul_le_mul_of_nonneg_left (referencePotential_norm_le K (referenceGradientData dfix S ν p))
    (by positivity : 0 ≤ S*r^2)).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity : 0 ≤ 8*meanStepT dfix S ν)
    ((oriented_sum_sq_le dfix p).trans hp))
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [referenceGradientData_oriented]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hinv i)
    (sq_nonneg _)) (by positivity)).trans ?_
  rw [mul_pow,div_pow,Real.sq_sqrt hs.le]
  exact le_of_eq (by field_simp; ring)

end OrientedLines
