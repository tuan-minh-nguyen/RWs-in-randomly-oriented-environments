module

public import OrientedLines.Model.OneDirectionMixedQV
import OrientedLines.Model.WalkMean

/-!
# Fourth moments of jumps of the corrected skeleton martingale

The martingale differences are the actual centred rewards. Each jump
is bounded by the fourth-power envelope of the local gradient, and not
by the size of the corrector itself.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set Filter OrientedLines.Analysis
open scoped NNReal ENNReal Topology
namespace OrientedLines

local instance lindebergPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private abbrev Free := {j : Axis // j ≠ 0}

private noncomputable def gradientFourthEnvelope (u : EnvL2 1) (ω : Environment 1) : ℝ :=
  1 + ∑ j : Free,
    let g := transLp (unitVec j.1) u - u
    (g ω ^ 4 + g (translate (-unitVec j.1) ω) ^ 4)

private theorem gradientFourthEnvelope_nonneg (u : EnvL2 1) (ω : Environment 1) :
    0 ≤ gradientFourthEnvelope u ω := by
  dsimp [gradientFourthEnvelope]
  positivity

private theorem gradientFourthEnvelope_ge (u : EnvL2 1) (ω : Environment 1) (j : Free) :
    let g := transLp (unitVec j.1) u - u
    g ω ^ 4 + g (translate (-unitVec j.1) ω) ^ 4 ≤ gradientFourthEnvelope u ω := by
  let F : Free → ℝ := fun k =>
    let h := transLp (unitVec k.1) u - u
    h ω ^ 4 + h (translate (-unitVec k.1) ω) ^ 4
  change F j ≤ 1 + ∑ k, F k
  have hf (k : Free) : 0 ≤ F k := by dsimp only [F]; positivity
  exact (Finset.single_le_sum (s := Finset.univ) (f := F) (fun k _ => hf k)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left (by norm_num))

private theorem correctedJump_four_le_envelope_pointwise (u : EnvL2 1) (ω : Environment 1)
    (hp : u ω = u (translate (unitVec 0) ω)) (hm : u ω = u (translate (-unitVec 0) ω))
    (hg : ∀ a, let g := transLp (unitVec a) u - u
      g ω = u (translate (unitVec a) ω) - u ω ∧
        g (translate (-unitVec a) ω) = u ω - u (translate (-unitVec a) ω))
    (c : Choice) (j : Axis) :
    correctedJump u ω c j ^ 4 ≤ gradientFourthEnvelope u ω := by
  classical
  have hbase : 1 ≤ gradientFourthEnvelope u ω := by
    dsimp [gradientFourthEnvelope]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  change correctedJump u ω c j ^ 4 ≤ gradientFourthEnvelope u ω
  by_cases hj : j = 0
  · subst j
    obtain ⟨a,b⟩ := c
    by_cases ha : a = 0
    · subst a
      have h : u (translate (spatialJump (0, b)) ω) = u ω := by
        cases b
        · simpa [spatialJump, sgn] using hm.symm
        · simpa [spatialJump, sgn] using hp.symm
      have H : correctedJump u ω (0,b) 0 = (spatialJump (0,b) 0 : ℝ) := by
        simp [correctedJump, h]
      rw [H, ← show ∀ x : ℝ, |x| ^ 4 = x ^ 4 by
        intro x; rw [← abs_pow, abs_of_nonneg (by positivity)]]
      exact (pow_le_one₀ (abs_nonneg _) (abs_spatialJump_le _ _) : _).trans hbase
    · let a' : Free := ⟨a, ha⟩
      let g := transLp (unitVec a) u - u
      have hle : g ω ^ 4 + g (translate (-unitVec a) ω) ^ 4 ≤ gradientFourthEnvelope u ω :=
        gradientFourthEnvelope_ge u ω a'
      have hz : (spatialJump (a,b) 0 : ℝ) = 0 := by
        simp [spatialJump, unitVec, Pi.smul_apply, Ne.symm ha]
      rw [correctedJump, if_pos rfl, hz, zero_add]
      cases b
      · simp only [spatialJump, sgn, Bool.false_eq_true, if_false, neg_one_zsmul]
        have H : u (translate (-unitVec a) ω) - u ω = -g (translate (-unitVec a) ω) := by
          rw [(hg a).2]; ring
        rw [H, show ∀ x : ℝ, (-x) ^ 4 = x ^ 4 by intro; ring]
        exact (le_add_of_nonneg_left (by positivity)).trans hle
      · simp only [spatialJump, sgn, if_true, one_zsmul]
        rw [← (hg a).1]
        exact (le_add_of_nonneg_right (by positivity)).trans hle
  · rw [correctedJump, if_neg hj, add_zero, ← show ∀ x : ℝ, |x| ^ 4 = x ^ 4 by
      intro x; rw [← abs_pow, abs_of_nonneg (by positivity)]]
    exact (pow_le_one₀ (abs_nonneg _) (abs_spatialJump_le _ _) : _).trans hbase

private theorem ae_correctedJump_four_le_envelope {P : ℝ} [Fact (0 < P)]
    (K : Cutoff (fun _ : Free => (1 / 2 : ℝ)) P) :
    let i : OrientedAxis 1 := ⟨0, by decide⟩
    let u := realFourierCorrector i K
    ∀ᵐ ω ∂environmentLaw 1, ∀ c : Choice, ∀ j : Axis,
      correctedJump u ω c j ^ 4 ≤ gradientFourthEnvelope u ω := by
  classical
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let u := realFourierCorrector i K
  have hpE : transLp (unitVec (0 : Axis)) u = u := transLp_self_realFourierCorrector (i := i) K
  have hmE : transLp (-unitVec (0 : Axis)) u = u := transLp_neg_self_realFourierCorrector (i := i) K
  have hplus : ∀ᵐ ω ∂environmentLaw 1, u ω = u (translate (unitVec 0) ω) := by
    have h := coeFn_transLp (unitVec (0 : Axis)) u
    rw [hpE] at h
    exact h.mono fun _ hω => hω
  have hminus : ∀ᵐ ω ∂environmentLaw 1, u ω = u (translate (-unitVec 0) ω) := by
    have h := coeFn_transLp (-unitVec (0 : Axis)) u
    rw [hmE] at h
    exact h.mono fun _ hω => hω
  have hg : ∀ᵐ ω ∂environmentLaw 1, ∀ a : Axis, let g := transLp (unitVec a) u - u
      g ω = u (translate (unitVec a) ω) - u ω ∧
        g (translate (-unitVec a) ω) = u ω - u (translate (-unitVec a) ω) :=
    ae_all_iff.2 fun a => ae_realFourierCorrector_gradient i K a
  filter_upwards [hplus, hminus, hg] with ω hp hm hg c j
  exact correctedJump_four_le_envelope_pointwise u ω hp hm hg c j


private theorem centered_four_le {u : EnvL2 1} {ω : Environment 1} {c : Choice} {i : Axis}
    (h : ∀ b, correctedJump u ω b i ^ 4 ≤ gradientFourthEnvelope u ω) :
    (correctedJump u ω c i - ∫ b, correctedJump u ω b i ∂(choicePMF ω 0).toMeasure) ^ 4 ≤
      16 * gradientFourthEnvelope u ω := by
  let H := gradientFourthEnvelope u ω
  let r := Real.sqrt (Real.sqrt H)
  have h0 : 0 ≤ H := gradientFourthEnvelope_nonneg u ω
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have h₄ : r ^ 4 = H := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    dsimp [r]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt h0]
  have habs (b : Choice) : |correctedJump u ω b i| ≤ r := by
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) hr
    rw [← abs_pow, abs_of_nonneg (by positivity), h₄]
    exact h b
  have hmean : |∫ b, correctedJump u ω b i ∂(choicePMF ω 0).toMeasure| ≤ r := by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (choicePMF ω 0).toMeasure)
        (f := fun b => correctedJump u ω b i) (C := r)
        (Filter.Eventually.of_forall fun b => by simpa only [Real.norm_eq_abs] using habs b))
  have hsub : |correctedJump u ω c i - ∫ b, correctedJump u ω b i ∂(choicePMF ω 0).toMeasure| ≤
      2 * r := by
    refine (abs_sub_le _ 0 _).trans ?_
    rw [sub_zero, zero_sub, abs_neg, two_mul]
    exact add_le_add (habs c) hmean
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hsub 4
  rw [mul_pow, h₄, ← abs_pow, abs_of_nonneg (by positivity)] at hpow
  norm_num at hpow
  exact hpow

private theorem integrable_gradientFourthEnvelope (u : EnvL2 1)
    (h₄ : ∀ j : Free, MemLp (transLp (unitVec j.1) u - u) 4 (environmentLaw 1)) :
    Integrable (gradientFourthEnvelope u) (environmentLaw 1) := by
  have hi (j : Free) : Integrable (fun ω => (transLp (unitVec j.1) u - u) ω ^ 4)
      (environmentLaw 1) := by
    have h := (h₄ j).integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)
    simpa only [Real.norm_eq_abs, show ∀ x : ℝ, |x| ^ 4 = x ^ 4 by
      intro x; rw [← abs_pow, abs_of_nonneg (by positivity)]] using h
  change Integrable (fun ω => 1 + ∑ j : Free,
    ((transLp (unitVec j.1) u - u) ω ^ 4 +
      (transLp (unitVec j.1) u - u) (translate (-unitVec j.1) ω) ^ 4)) (environmentLaw 1)
  exact (integrable_const _).add (integrable_finsetSum _ fun j _ =>
    (hi j).add ((measurePreserving_translate (-unitVec j.1)).integrable_comp_of_integrable (hi j)))

private theorem integral_gradientFourthEnvelope (u : EnvL2 1)
    (h₄ : ∀ j : Free, MemLp (transLp (unitVec j.1) u - u) 4 (environmentLaw 1)) :
    (∫ ω, gradientFourthEnvelope u ω ∂environmentLaw 1) =
      1 + 2 * ∑ j : Free, ∫ ω, (transLp (unitVec j.1) u - u) ω ^ 4 ∂environmentLaw 1 := by
  let g (j : Free) := transLp (unitVec j.1) u - u
  have hi (j : Free) : Integrable (fun ω => g j ω ^ 4) (environmentLaw 1) := by
    simpa only [Real.norm_eq_abs, show ∀ x : ℝ, |x| ^ 4 = x ^ 4 by
      intro x; rw [← abs_pow, abs_of_nonneg (by positivity)]] using
        (h₄ j).integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)
  have hT (j : Free) := measurePreserving_translate (dfix := 1) (-unitVec j.1)
  have hshift (j : Free) :
      (∫ ω, g j (translate (-unitVec j.1) ω) ^ 4 ∂environmentLaw 1) =
        ∫ ω, g j ω ^ 4 ∂environmentLaw 1 := by
    have h := integral_map (μ := environmentLaw 1) (f := fun ω => g j ω ^ 4)
      (hT j).measurable.aemeasurable ((hT j).map_eq.symm ▸ (hi j).aestronglyMeasurable)
    rw [(hT j).map_eq] at h
    exact h.symm
  change (∫ ω, 1 + ∑ j : Free, (g j ω ^ 4 + g j (translate (-unitVec j.1) ω) ^ 4)
    ∂environmentLaw 1) = _
  have hb (j : Free) : Integrable (fun ω => g j (translate (-unitVec j.1) ω) ^ 4)
      (environmentLaw 1) := (hT j).integrable_comp_of_integrable (hi j)
  let H (j : Free) (ω : Environment 1) :=
    g j ω ^ 4 + g j (translate (-unitVec j.1) ω) ^ 4
  have hI (j : Free) : Integrable (H j) (environmentLaw 1) := (hi j).add (hb j)
  have hT' (j : Free) : (∫ ω, H j ω ∂environmentLaw 1) =
      2 * ∫ ω, g j ω ^ 4 ∂environmentLaw 1 := by
    change (∫ ω, g j ω ^ 4 + g j (translate (-unitVec j.1) ω) ^ 4
      ∂environmentLaw 1) = _
    rw [integral_add (hi j) (hb j), hshift, two_mul]
  change (∫ ω, 1 + ∑ j : Free, H j ω ∂environmentLaw 1) = _
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hI j),
    integral_finsetSum _ fun j _ => hI j]
  simp_rw [hT', ← Finset.mul_sum]
  simp [g]

/-- A jointly measurable representative of the corrected jump increment. -/
noncomputable def correctedObservedIncrement (R : ℝ) (hR : 1 ≤ R)
    (j : Axis) (n : ℕ) (p : Environment 1 × (ℕ → Choice)) : ℝ :=
  correctedJump (axialCorrectorAt R hR) (envAtSkeleton n p) (p.2 n) j -
    if j = 0 then axialLowFreqAt R hR (envAtSkeleton n p) / 3 else 0

private theorem aestronglyMeasurable_correctedObservedIncrement {R : ℝ} (hR : 1 ≤ R)
    (j : Axis) (n : ℕ) :
    AEStronglyMeasurable (correctedObservedIncrement R hR j n) (annealedSkeletonLaw 1 0) := by
  let u := axialCorrectorAt R hR
  let v := axialLowFreqAt R hR
  have hp (k : ℕ) : MeasurePreserving (envAtSkeleton k) (annealedSkeletonLaw 1 0)
      (environmentLaw 1) := ⟨measurable_envAtSkeleton k, map_envAtSkeleton k⟩
  have hm (k : ℕ) : AEStronglyMeasurable (fun p => u (envAtSkeleton k p))
      (annealedSkeletonLaw 1 0) := (Lp.aestronglyMeasurable u).comp_measurePreserving (hp k)
  have hv : AEStronglyMeasurable (fun p => v (envAtSkeleton n p))
      (annealedSkeletonLaw 1 0) := (Lp.aestronglyMeasurable v).comp_measurePreserving (hp n)
  have hJ : Measurable (fun p : Environment 1 × (ℕ → Choice) => (spatialJump (p.2 n) j : ℝ)) :=
    (measurable_of_countable (fun c : Choice => (spatialJump c j : ℝ))).comp
      ((measurable_pi_apply n).comp measurable_snd)
  have he (p : Environment 1 × (ℕ → Choice)) :
      u (translate (spatialJump (p.2 n)) (envAtSkeleton n p)) = u (envAtSkeleton (n+1) p) := by
    simp only [envAtSkeleton, translate_translate, walkState_succ]
    rw [add_comm (spatialJump (p.2 n))]
  by_cases hj : j = 0
  · change AEStronglyMeasurable (fun p => correctedJump u (envAtSkeleton n p) (p.2 n) j -
      if j = 0 then v (envAtSkeleton n p) / 3 else 0) _
    simp only [correctedJump, hj, if_true, he]
    subst j
    exact (hJ.aestronglyMeasurable.add ((hm (n+1)).sub (hm n))).sub
      (by simpa only [div_eq_mul_inv] using hv.mul_const (3⁻¹ : ℝ))
  · have heq : correctedObservedIncrement R hR j n =
        fun p => (spatialJump (p.2 n) j : ℝ) := by
      funext p
      simp [correctedObservedIncrement, correctedJump, hj]
    rw [heq]
    exact hJ.aestronglyMeasurable

private theorem ae_correctedObservedIncrement_four_le {R : ℝ} (hR : 1 ≤ R) (j : Axis) (n : ℕ) :
    ∀ᵐ p ∂annealedSkeletonLaw 1 0,
      correctedObservedIncrement R hR j n p ^ 4 ≤
        16 * gradientFourthEnvelope (axialCorrectorAt R hR) (envAtSkeleton n p) := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : Free => by norm_num : ∀ _ : Free, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  let u := axialCorrectorAt R hR
  let v := axialLowFreqAt R hR
  have hpre : MeasurePreserving (envAtSkeleton n) (annealedSkeletonLaw 1 0)
      (environmentLaw 1) := ⟨measurable_envAtSkeleton n, map_envAtSkeleton n⟩
  filter_upwards [hpre.quasiMeasurePreserving.ae (ae_correctedJump_four_le_envelope K),
    hpre.quasiMeasurePreserving.ae (ae_correctedJump_mean i rfl K)] with p hp hm
  change (correctedJump u (envAtSkeleton n p) (p.2 n) j -
    if j = 0 then v (envAtSkeleton n p) / 3 else 0) ^ 4 ≤ _
  exact (hm j) ▸ centered_four_le (fun c => hp c j)

private theorem correctedObservedIncrement_four_integrable_and_bound
    {R : ℝ} (hR : 1 ≤ R) (j : Axis) (n : ℕ) :
    Integrable (fun p => correctedObservedIncrement R hR j n p ^ 4) (annealedSkeletonLaw 1 0) ∧
    (∫ p, correctedObservedIncrement R hR j n p ^ 4 ∂annealedSkeletonLaw 1 0) ≤
      16 * (1 + 192 * Real.exp (1 / 2) * (2 / Real.pi + Real.pi ^ 2) ^ 2 *
        (1 + Real.log R) ^ 2) := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : Free => by norm_num : ∀ _ : Free, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  let u := axialCorrectorAt R hR
  let H := gradientFourthEnvelope u
  have h₄ (j : Free) : MemLp (transLp (unitVec j.1) u - u) 4 (environmentLaw 1) :=
    gradient_memLp_four i K j.2
  have hH := integrable_gradientFourthEnvelope u h₄
  have hpre : MeasurePreserving (envAtSkeleton n) (annealedSkeletonLaw 1 0)
      (environmentLaw 1) := ⟨measurable_envAtSkeleton n, map_envAtSkeleton n⟩
  have hi : Integrable (fun p => 16 * H (envAtSkeleton n p)) (annealedSkeletonLaw 1 0) :=
    (hpre.integrable_comp_of_integrable hH).const_mul _
  have hm : AEStronglyMeasurable (fun p => correctedObservedIncrement R hR j n p ^ 4)
      (annealedSkeletonLaw 1 0) :=
    ((aestronglyMeasurable_correctedObservedIncrement hR j n).aemeasurable.pow_const 4).aestronglyMeasurable
  have hM := ae_correctedObservedIncrement_four_le hR j n
  have hJ := hi.mono' hm (hM.mono fun p hp => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact hp)
  refine ⟨hJ, (integral_mono_ae hJ hi hM).trans ?_⟩
  rw [integral_const_mul, ← integral_map hpre.measurable.aemeasurable
    (hpre.map_eq.symm ▸ hH.aestronglyMeasurable), hpre.map_eq, integral_gradientFourthEnvelope u h₄]
  have h := sum_grad_four_le hR
  have h' : (∑ j : Free, ∫ ω, (transLp (unitVec j.1) u - u) ω ^ 4 ∂environmentLaw 1) ≤
      96 * Real.exp (1 / 2) * (2 / Real.pi + Real.pi ^ 2) ^ 2 * (1 + Real.log R) ^ 2 := h
  nlinarith only [h']

/-- The measurable increment agrees with the increment of the true
quenched skeleton martingale outside a single null set of environments. -/
theorem ae_correctedObservedIncrement_eq {R : ℝ} (hR : 1 ≤ R) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ j : Axis, ∀ n : ℕ, ∀ C : ℕ → Choice,
      correctedObservedIncrement R hR j n (ω,C) =
        correctedSkeletonMartingale (axialCorrectorAt R hR) ω j (n+1) C -
          correctedSkeletonMartingale (axialCorrectorAt R hR) ω j n C := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : Free => by norm_num : ∀ _ : Free, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  have h : ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice, ∀ j : Axis,
      (∫ c, correctedJump (axialCorrectorAt R hR) (translate x ω) c j
        ∂(choicePMF (translate x ω) 0).toMeasure) =
      if j = 0 then axialLowFreqAt R hR (translate x ω) / 3 else 0 :=
    ae_all_iff.2 fun x => (measurePreserving_translate (dfix := 1) x).quasiMeasurePreserving.ae
      (ae_correctedJump_mean i rfl K)
  filter_upwards [h] with ω hω j n C
  simp only [correctedSkeletonMartingale, skeletonRewardMartingale_succ_sub, skeletonReward,
    skeletonRewardMean, correctedObservedIncrement, envAtSkeleton]
  rw [choicePMF_translate, hω]

private noncomputable def fourthMomentBoundConst : ℝ :=
  16 * (1 + 192 * Real.exp (1 / 2) * (2 / Real.pi + Real.pi ^ 2) ^ 2)

private theorem observedIncrement_four_bound {R : ℝ} (hR : 1 ≤ R) (j : Axis) (n : ℕ) :
    (∫ p, correctedObservedIncrement R hR j n p ^ 4 ∂annealedSkeletonLaw 1 0) ≤
      fourthMomentBoundConst * (1 + Real.log R) ^ 2 := by
  have h := (correctedObservedIncrement_four_integrable_and_bound hR j n).2
  apply h.trans
  have hh := Real.log_nonneg hR
  have h₁ : 1 ≤ (1 + Real.log R) ^ 2 := by nlinarith only [hh, sq_nonneg (Real.log R)]
  dsimp only [fourthMomentBoundConst]
  nlinarith only [h₁]

/-- Fourth-moment Lindeberg bound for the corrected walk on the actual quenched
skeleton. It uses only the free-coordinate diffusive normalization; the
axial normalization is larger. -/
theorem ae_quenched_correctedIncrement_fourth_dyadic
    (R : ℕ → ℝ) (hR : ∀ k, 1 ≤ R k) (j : Axis) (N : ℕ → ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hN : ∀ᶠ k : ℕ in atTop, (N k : ℝ) ≤ M * 2 ^ k)
    (hcut : ∀ᶠ k : ℕ in atTop, R k ≤ (2 : ℝ) ^ k) :
    ∀ᵐ ω ∂environmentLaw 1,
      Tendsto (fun k : ℕ =>
        ∫ C, (∑ n ∈ Finset.range (N k),
          (correctedSkeletonMartingale (axialCorrectorAt (R k) (hR k)) ω j (n+1) C -
            correctedSkeletonMartingale (axialCorrectorAt (R k) (hR k)) ω j n C) ^ 4)
              / (2 : ℝ) ^ (2*k) ∂skeletonLaw ω 0) atTop (𝓝 0) := by
  let F (k : ℕ) (p : Environment 1 × (ℕ → Choice)) :=
    (∑ n ∈ Finset.range (N k), correctedObservedIncrement (R k) (hR k) j n p ^ 4) /
      (2 : ℝ) ^ (2*k)
  let G (k : ℕ) (ω : Environment 1) := ∫ C, F k (ω,C) ∂skeletonLaw ω 0
  have hI (k : ℕ) : Integrable (F k) (annealedSkeletonLaw 1 0) :=
    (integrable_finsetSum _ fun n _ =>
      (correctedObservedIncrement_four_integrable_and_bound (hR k) j n).1).div_const _
  have hG (k : ℕ) : Integrable (G k) (environmentLaw 1) := by
    have h := hI k
    unfold annealedSkeletonLaw at h
    have h' := h.integral_compProd
    simpa only [G, Kernel.prodMkLeft_apply, Kernel.const_apply, skeletonKernel_apply] using h'
  have hG0 (k : ℕ) (ω : Environment 1) : 0 ≤ G k ω :=
    integral_nonneg fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  have hEq (k : ℕ) : (∫ ω, G k ω ∂environmentLaw 1) =
      ∫ p, F k p ∂annealedSkeletonLaw 1 0 := by
    have h := hI k
    unfold annealedSkeletonLaw at h ⊢
    rw [Measure.integral_compProd h]
    simp only [G, skeletonKernel_apply]
  let B : ℝ := M * fourthMomentBoundConst * (1 + Real.log 2) ^ 2
  have hS : Summable (fun k : ℕ => B * ((k : ℝ) + 1) ^ 2 * (1 / 2 : ℝ)^k) := by
    have h := Real.summable_pow_mul_exp_neg_nat_mul 2 (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    have h' := (summable_nat_add_iff 1).2 h
    have he (k : ℕ) :
        B * ((k : ℝ) + 1) ^ 2 * (1 / 2 : ℝ)^k =
          (2 * B) * (((k+1 : ℕ) : ℝ)^2 * Real.exp (-(Real.log 2) * (((k+1 : ℕ) : ℝ)))) := by
      rw [show -(Real.log 2) * (((k+1 : ℕ) : ℝ)) = -((k+1 : ℕ) : ℝ) * Real.log 2 by ring,
        show -((k+1 : ℕ) : ℝ) * Real.log 2 = ((k+1 : ℕ) : ℝ) * (-Real.log 2) by ring,
        Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), pow_succ,
        one_div, Nat.cast_succ]
      ring
    exact (h'.mul_left (2 * B)).congr fun k => (he k).symm
  have hSum : Summable (fun k => ∫ ω, G k ω ∂environmentLaw 1) := by
    apply hS.of_norm_bounded_eventually_nat
    filter_upwards [hN, hcut] with k hk hRk
    rw [Real.norm_of_nonneg (integral_nonneg (hG0 k)), hEq]
    dsimp only [F]
    rw [integral_div, integral_finsetSum _ fun n _ =>
      (correctedObservedIncrement_four_integrable_and_bound (hR k) j n).1]
    let A : ℝ := fourthMomentBoundConst
    have hA : 0 ≤ A := by dsimp [A, fourthMomentBoundConst]; positivity
    have hL : 1 + Real.log (R k) ≤ (1+Real.log 2) * ((k : ℝ)+1) := by
      have h := Real.log_le_log (zero_lt_one.trans_le (hR k)) hRk
      rw [Real.log_pow] at h
      nlinarith only [h, Nat.cast_nonneg (α := ℝ) k, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    have hL₀ : 0 ≤ 1 + Real.log (R k) := by linarith only [Real.log_nonneg (hR k)]
    calc
      _ ≤ (∑ _n ∈ Finset.range (N k), A * (1 + Real.log (R k)) ^ 2) / (2 : ℝ) ^ (2*k) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => observedIncrement_four_bound (hR k) j n)
          (by positivity)
      _ ≤ ((M*(2 : ℝ)^k) * A * ((1+Real.log 2) * ((k : ℝ)+1))^2) / (2 : ℝ) ^ (2*k) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hh := mul_le_mul (mul_le_mul_of_nonneg_right hk hA)
          (pow_le_pow_left₀ hL₀ hL 2) (sq_nonneg _) (mul_nonneg (by positivity) hA)
        simpa only [mul_assoc] using hh
      _ = _ := by
        dsimp only [B, A]
        rw [mul_comm (2 : ℕ), pow_mul, one_div, inv_pow]
        field_simp
  have h := ae_tendsto_zero_of_nonnegative_summable_mean G hG0 hG hSum
  have he := ae_all_iff.2 fun k => ae_correctedObservedIncrement_eq (hR k)
  filter_upwards [h,he] with ω hω hea
  refine hω.congr fun k => ?_
  dsimp [G, F]
  simp_rw [hea k j]

end OrientedLines
