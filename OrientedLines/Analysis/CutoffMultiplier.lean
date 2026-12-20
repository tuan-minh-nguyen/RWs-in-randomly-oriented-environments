module

public import OrientedLines.Analysis.TorusFourier
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# The cut-off multipliers of the line environments

Section 2.4 of the manuscript defines its multipliers on the part of the transverse torus
where the symbol

`D(θ) = ∑_{ℓ ≠ i} σ_ℓℓ |1 - e^{iθ_ℓ}|²`

of the homogenised Laplacian does not vanish, and sets them to zero elsewhere. This module
constructs those multipliers for an arbitrary cut-off set on which `D` is bounded below, and
proves the identity of `(rep)` that they satisfy:

`∑_j (e^{-iθ_j} - 1) U_j = -1_S`.

The cut-off of the manuscript is the complement of a ball `|θ| ≤ R⁻¹`; the lower bound on `D`
there is a separate, quantitative statement about the torus and is not proved here.

## Main results

* `OrientedLines.Analysis.sum_cutMul`: the identity between the multipliers.
* `OrientedLines.Analysis.sum_charMul_cutLp`: the same identity in `L²`, in the form the
  transfer to the random fields consumes.
* `OrientedLines.Analysis.Cutoff.ofIsCompact`: any compact set avoiding the origin is such a
  cut-off, since the symbol is continuous and vanishes only at the origin.
* `OrientedLines.Analysis.ballComplCutoff`: the cut-off of the manuscript, the complement of a
  Euclidean ball of radius `R⁻¹` around the origin.
-/

@[expose] public section

open MeasureTheory Finset AddCircle
open scoped ENNReal

namespace OrientedLines.Analysis

variable {ι : Type*} [Fintype ι] {T : ℝ} [hT : Fact (0 < T)]

/-- the symbol `∑_j σ_j |1 - e^{iθ_j}|²` of the homogenised Laplacian -/
noncomputable def denom (σ : ι → ℝ) (θ : ι → AddCircle T) : ℝ :=
  ∑ j, σ j * ‖1 - fourier (T := T) 1 (θ j)‖ ^ 2

/-- the multipliers of `(fourier)`, cut off to a set `S` -/
noncomputable def cutMul (σ : ι → ℝ) (S : Set (ι → AddCircle T)) (j : ι)
    (θ : ι → AddCircle T) : ℂ :=
  S.indicator (fun θ => (σ j : ℂ) * (1 - fourier 1 (θ j)) / (denom σ θ : ℂ)) θ

omit hT in
/-- the algebraic identity behind `(rep)`: `(z̄ - 1)(1 - z) = -|1 - z|²`. -/
theorem conj_sub_one_mul_one_sub (z : ℂ) :
    ((starRingEnd ℂ) z - 1) * (1 - z) = -(‖1 - z‖ ^ 2 : ℝ) := by
  have h : ((‖1 - z‖ ^ 2 : ℝ) : ℂ) = (1 - z) * (starRingEnd ℂ) (1 - z) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rw [h]
  simp only [map_sub, map_one]
  ring

omit hT in
theorem denom_eq_sum (σ : ι → ℝ) (θ : ι → AddCircle T) :
    (denom σ θ : ℂ) = ∑ j, (σ j : ℂ) * ((‖1 - fourier (T := T) 1 (θ j)‖ ^ 2 : ℝ) : ℂ) := by
  rw [denom]
  push_cast
  rfl

omit hT in
/-- **the identity `(rep)` between the multipliers.** -/
theorem sum_cutMul (σ : ι → ℝ) (S : Set (ι → AddCircle T))
    (hD : ∀ θ ∈ S, denom σ θ ≠ 0) (θ : ι → AddCircle T) :
    ∑ j, ((starRingEnd ℂ) (fourier (T := T) 1 (θ j)) - 1) * cutMul σ S j θ
      = -S.indicator (fun _ => (1 : ℂ)) θ := by
  by_cases hθ : θ ∈ S
  · have hD0 : (denom σ θ : ℂ) ≠ 0 := by
      simpa using hD θ hθ
    rw [Set.indicator_of_mem hθ]
    have hterm : ∀ j : ι,
        ((starRingEnd ℂ) (fourier (T := T) 1 (θ j)) - 1) * cutMul σ S j θ
          = -((σ j : ℂ) * ((‖1 - fourier (T := T) 1 (θ j)‖ ^ 2 : ℝ) : ℂ)) / (denom σ θ : ℂ) := by
      intro j
      rw [cutMul, Set.indicator_of_mem hθ, mul_div_assoc', ← mul_assoc,
        mul_comm ((starRingEnd ℂ) (fourier (T := T) 1 (θ j)) - 1) ((σ j : ℂ)), mul_assoc,
        conj_sub_one_mul_one_sub]
      ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_div,
      show (∑ j : ι, -((σ j : ℂ) * ((‖1 - fourier (T := T) 1 (θ j)‖ ^ 2 : ℝ) : ℂ)))
        = -∑ j : ι, ((σ j : ℂ) * ((‖1 - fourier (T := T) 1 (θ j)‖ ^ 2 : ℝ) : ℂ)) from by simp,
      ← denom_eq_sum, neg_div, div_self hD0]
  · rw [Set.indicator_of_notMem hθ]
    simp [cutMul, Set.indicator_of_notMem hθ]

/-! ### The multipliers in `L²` -/

omit hT in
theorem continuous_denom (σ : ι → ℝ) : Continuous (denom (T := T) σ) := by
  refine continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.mul
    (((continuous_const.sub ((map_continuous (fourier 1)).comp (continuous_apply j))).norm).pow 2)

omit hT in
theorem measurable_cutMul (σ : ι → ℝ) {S : Set (ι → AddCircle T)} (hS : MeasurableSet S)
    (j : ι) : Measurable (cutMul σ S j) := by
  refine Measurable.indicator (Measurable.div ?_ ?_) hS
  · exact measurable_const.mul ((continuous_const.sub
      ((map_continuous (fourier 1)).comp (continuous_apply j))).measurable)
  · exact Complex.measurable_ofReal.comp (continuous_denom σ).measurable

omit hT in
theorem norm_cutMul_le (σ : ι → ℝ) {S : Set (ι → AddCircle T)} {c : ℝ} (hc : 0 < c)
    (hD : ∀ θ ∈ S, c ≤ denom σ θ) (j : ι) (θ : ι → AddCircle T) :
    ‖cutMul σ S j θ‖ ≤ 2 * |σ j| / c := by
  by_cases hθ : θ ∈ S
  · have hD' : 0 < denom σ θ := lt_of_lt_of_le hc (hD θ hθ)
    have hone : ‖fourier (T := T) 1 (θ j)‖ = 1 := Circle.norm_coe _
    have hnum : ‖1 - fourier (T := T) 1 (θ j)‖ ≤ 2 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_one, hone]
      norm_num
    rw [cutMul, Set.indicator_of_mem hθ, norm_div, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hD']
    refine div_le_div₀ (by positivity) ?_ hc (hD θ hθ)
    rw [mul_comm (2 : ℝ) |σ j|]
    exact mul_le_mul_of_nonneg_left hnum (abs_nonneg _)
  · rw [cutMul, Set.indicator_of_notMem hθ, norm_zero]
    positivity

theorem memLp_cutMul (σ : ι → ℝ) {S : Set (ι → AddCircle T)} (hS : MeasurableSet S) {c : ℝ}
    (hc : 0 < c) (hD : ∀ θ ∈ S, c ≤ denom σ θ) (j : ι) (p : ℝ≥0∞) :
    MemLp (cutMul σ S j) p (torusMeasure ι T) :=
  (memLp_top_of_bound (measurable_cutMul σ hS j).aestronglyMeasurable (2 * |σ j| / c)
    (Filter.Eventually.of_forall fun θ => norm_cutMul_le σ hc hD j θ)).mono_exponent le_top

/-- a cut-off: a measurable set on which the symbol of the homogenised Laplacian is bounded
below. The manuscript takes the complement of a ball `|θ| ≤ R⁻¹`. -/
structure Cutoff (σ : ι → ℝ) (T : ℝ) [Fact (0 < T)] where
  /-- the set the multipliers are supported in -/
  set : Set (ι → AddCircle T)
  /-- it is measurable -/
  measurableSet' : MeasurableSet set
  /-- the lower bound on the symbol -/
  bound : ℝ
  /-- the bound is positive -/
  bound_pos : 0 < bound
  /-- the symbol is bounded below on the set -/
  le_denom : ∀ θ ∈ set, bound ≤ denom σ θ

variable {σ : ι → ℝ}

/-- the multipliers of `(fourier)` as elements of `L²` -/
noncomputable def cutLp (K : Cutoff σ T) (j : ι) : Lp ℂ 2 (torusMeasure ι T) :=
  (memLp_cutMul σ K.measurableSet' K.bound_pos K.le_denom j 2).toLp _

theorem memLp_indicator_cutoff (K : Cutoff σ T) :
    MemLp (K.set.indicator fun _ => (1 : ℂ)) 2 (torusMeasure ι T) :=
  (memLp_top_of_bound ((measurable_const.indicator K.measurableSet').aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun θ => by
      by_cases hθ : θ ∈ K.set
      · rw [Set.indicator_of_mem hθ, norm_one]
      · rw [Set.indicator_of_notMem hθ, norm_zero]
        norm_num)).mono_exponent le_top

/-- the cut-off itself as an element of `L²`: the multiplier of `φ_i - v_i` -/
noncomputable def indicatorLp (K : Cutoff σ T) : Lp ℂ 2 (torusMeasure ι T) :=
  (memLp_indicator_cutoff K).toLp _

theorem coeFn_finset_sum {κ : Type*} (s : Finset κ) (f : κ → Lp ℂ 2 (torusMeasure ι T)) :
    ↑(∑ k ∈ s, f k)
      =ᵐ[torusMeasure ι T] fun θ => ∑ k ∈ s, (f k : (ι → AddCircle T) → ℂ) θ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 (torusMeasure ι T)
  | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      filter_upwards [Lp.coeFn_add (f k) (∑ l ∈ s, f l), ih] with θ h1 h2
      rw [h1, Pi.add_apply, h2, Finset.sum_insert hk]

/-- **the identity `(rep)` in `L²`**, in the form the transfer to the random fields consumes. -/
theorem sum_charMul_cutLp [DecidableEq ι] (K : Cutoff σ T) :
    ∑ j : ι, (charMul (-(Pi.single j 1)) (cutLp K j) - cutLp K j) = -indicatorLp K := by
  refine Lp.ext ?_
  have hD : ∀ θ ∈ K.set, denom σ θ ≠ 0 := fun θ hθ =>
    ne_of_gt (lt_of_lt_of_le K.bound_pos (K.le_denom θ hθ))
  have hterm : ∀ j : ι,
      ↑(charMul (-(Pi.single j 1)) (cutLp K j) - cutLp K j)
        =ᵐ[torusMeasure ι T]
          fun θ => ((starRingEnd ℂ) (fourier (T := T) 1 (θ j)) - 1) * cutMul σ K.set j θ := by
    intro j
    filter_upwards [Lp.coeFn_sub (charMul (-(Pi.single j 1)) (cutLp K j)) (cutLp K j),
      coeFn_charMul (T := T) (-(Pi.single j 1)) (cutLp K j),
      (memLp_cutMul σ K.measurableSet' K.bound_pos K.le_denom j 2).coeFn_toLp] with θ h1 h2 h3
    rw [h1, Pi.sub_apply, h2, cutLp] at *
    rw [h3, torusChar_neg, torusChar_single]
    ring
  filter_upwards [coeFn_finset_sum Finset.univ
      (fun j : ι => charMul (-(Pi.single j 1)) (cutLp K j) - cutLp K j),
    (MeasureTheory.ae_all_iff.2 hterm), Lp.coeFn_neg (indicatorLp K),
    (memLp_indicator_cutoff K).coeFn_toLp] with θ hsum hall hneg hind
  rw [hsum, Finset.sum_congr rfl fun j _ => hall j, sum_cutMul σ K.set hD θ, hneg,
    Pi.neg_apply, indicatorLp, hind]

/-! ### Cut-offs from compact sets -/

theorem fourier_one_eq_one_iff (x : AddCircle T) :
    fourier (T := T) 1 x = 1 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : ((toCircle x : Circle) : ℂ) = ((toCircle (0 : AddCircle T) : Circle) : ℂ) := by
      rw [fourier_zero', ← h, fourier_apply, one_smul]
    exact injective_toCircle hT.elim.ne' (Circle.coe_injective h1)
  · rintro rfl
    rw [fourier_apply, one_smul, fourier_zero']

theorem denom_pos (hσ : ∀ j, 0 < σ j) {θ : ι → AddCircle T} (hθ : θ ≠ 0) : 0 < denom σ θ := by
  obtain ⟨j, hj⟩ : ∃ j, θ j ≠ 0 := by
    by_contra h
    exact hθ (funext fun j => not_not.1 (not_exists.1 h j))
  refine Finset.sum_pos' (fun k _ => mul_nonneg (hσ k).le (sq_nonneg _))
    ⟨j, Finset.mem_univ j, ?_⟩
  have hne : (1 : ℂ) - fourier (T := T) 1 (θ j) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun hc => hj ((fourier_one_eq_one_iff (θ j)).1 hc.symm)
  have hpos : 0 < ‖1 - fourier (T := T) 1 (θ j)‖ := norm_pos_iff.2 hne
  exact mul_pos (hσ j) (pow_pos hpos 2)

open Classical in
/-- **a compact set avoiding the origin is a cut-off**: the symbol is continuous and vanishes
only at the origin, so it has a positive minimum there. -/
noncomputable def Cutoff.ofIsCompact (hσ : ∀ j, 0 < σ j) {S : Set (ι → AddCircle T)}
    (hS : IsCompact S) (hmeas : MeasurableSet S) (h0 : (0 : ι → AddCircle T) ∉ S) :
    Cutoff σ T :=
  if hne : S.Nonempty then
    { set := S
      measurableSet' := hmeas
      bound := denom σ (hS.exists_isMinOn hne (continuous_denom σ).continuousOn).choose
      bound_pos := denom_pos hσ fun hc => h0
        (hc ▸ (hS.exists_isMinOn hne (continuous_denom σ).continuousOn).choose_spec.1)
      le_denom := fun _ hθ =>
        (hS.exists_isMinOn hne (continuous_denom σ).continuousOn).choose_spec.2 hθ }
  else
    { set := S
      measurableSet' := hmeas
      bound := 1
      bound_pos := one_pos
      le_denom := fun _θ hθ => absurd ⟨_θ, hθ⟩ hne }

@[simp] theorem Cutoff.ofIsCompact_set (hσ : ∀ j, 0 < σ j) {S : Set (ι → AddCircle T)}
    (hS : IsCompact S) (hmeas : MeasurableSet S) (h0 : (0 : ι → AddCircle T) ∉ S) :
    (Cutoff.ofIsCompact hσ hS hmeas h0).set = S := by
  rw [Cutoff.ofIsCompact]
  split <;> rfl

/-- The complement of the open Euclidean ball of radius `r` on the torus.
Each circle norm is the absolute value of the representative nearest to zero. -/
noncomputable def ballComplCutoff (hσ : ∀ j, 0 < σ j) {r : ℝ} (hr : 0 < r) : Cutoff σ T := by
  have hc : Continuous (fun θ : ι → AddCircle T => ∑ j, ‖θ j‖ ^ 2) :=
    continuous_finsetSum _ fun j _ => ((continuous_apply j).norm).pow 2
  have hclosed : IsClosed {θ : ι → AddCircle T | r ^ 2 ≤ ∑ j, ‖θ j‖ ^ 2} :=
    isClosed_le continuous_const hc
  exact Cutoff.ofIsCompact hσ hclosed.isCompact hclosed.measurableSet (by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, not_le]
    positivity)

@[simp] theorem ballComplCutoff_set (hσ : ∀ j, 0 < σ j) {r : ℝ} (hr : 0 < r) :
    (ballComplCutoff (T := T) hσ hr).set = {θ : ι → AddCircle T | r ^ 2 ≤ ∑ j, ‖θ j‖ ^ 2} := by
  rw [ballComplCutoff, Cutoff.ofIsCompact_set]

/-- On the symmetric fundamental domain, the cut-off is exactly the condition
that the squared Euclidean length of the representative is at least `r²`. -/
theorem ballComplCutoff_coe_mem (hσ : ∀ j, 0 < σ j) {r : ℝ} (hr : 0 < r)
    (x : ι → ℝ) (hx : ∀ j, |x j| ≤ T / 2) :
    (fun j => (x j : AddCircle T)) ∈ (ballComplCutoff (T := T) hσ hr).set ↔
      r ^ 2 ≤ ∑ j, x j ^ 2 := by
  rw [ballComplCutoff_set]
  change (r ^ 2 ≤ ∑ j, ‖(x j : AddCircle T)‖ ^ 2) ↔ _
  have hn : ∀ j, ‖(x j : AddCircle T)‖ = |x j| := fun j =>
    (AddCircle.norm_coe_eq_abs_iff T hT.out.ne').2 (by simpa [abs_of_pos hT.out] using hx j)
  simp [hn]

/-! ### The Fourier corrector of Section 6.3 -/

/-- The inverse of the Laplacian symbol on the cut-off set, extended by zero. -/
noncomputable def inverseCutMul (K : Cutoff σ T) (θ : ι → AddCircle T) : ℂ :=
  K.set.indicator (fun θ => (denom σ θ : ℂ)⁻¹) θ

theorem memLp_inverseCutMul (K : Cutoff σ T) : MemLp (inverseCutMul K) 2 (torusMeasure ι T) := by
  refine (memLp_top_of_bound ?_ K.bound⁻¹ (Filter.Eventually.of_forall fun θ => ?_))
    |>.mono_exponent le_top
  · exact ((Complex.measurable_ofReal.comp (continuous_denom σ).measurable).inv.indicator
      K.measurableSet').aestronglyMeasurable
  · by_cases hθ : θ ∈ K.set
    · have hpos := lt_of_lt_of_le K.bound_pos (K.le_denom θ hθ)
      rw [inverseCutMul, Set.indicator_of_mem hθ, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hpos]
      exact inv_anti₀ K.bound_pos (K.le_denom θ hθ)
    · rw [inverseCutMul, Set.indicator_of_notMem hθ, norm_zero]
      exact inv_nonneg.mpr K.bound_pos.le

/-- The inverse symbol as a square-integrable multiplier. -/
noncomputable def inverseCutLp (K : Cutoff σ T) : Lp ℂ 2 (torusMeasure ι T) :=
  (memLp_inverseCutMul K).toLp _

/-- At symmetric rate one, the gradient multiplier of the corrector is minus twice
the corresponding stream multiplier. -/
theorem charMul_sub_inverseCutLp [DecidableEq ι] (K : Cutoff (fun _ : ι => (1 / 2 : ℝ)) T)
    (j : ι) : charMul (Pi.single j 1) (inverseCutLp K) - inverseCutLp K =
      (-2 : ℂ) • cutLp K j := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (charMul (Pi.single j 1) (inverseCutLp K)) (inverseCutLp K),
    coeFn_charMul_single j (inverseCutLp K),
    (memLp_inverseCutMul K).coeFn_toLp, Lp.coeFn_smul (-2 : ℂ) (cutLp K j),
    (memLp_cutMul _ K.measurableSet' K.bound_pos K.le_denom j 2).coeFn_toLp]
    with θ h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.sub_apply, h₂, h₄, Pi.smul_apply, smul_eq_mul, inverseCutLp, h₃, cutLp, h₅]
  by_cases hθ : θ ∈ K.set
  · simp only [inverseCutMul, cutMul, Set.indicator_of_mem hθ]
    push_cast
    rw [div_eq_mul_inv]
    ring
  · simp [inverseCutMul, cutMul, Set.indicator_of_notMem hθ]

omit hT in
/-- The transverse Laplacian symbol is even. -/
theorem denom_neg (σ : ι → ℝ) (θ : ι → AddCircle T) :
    denom σ (-θ) = denom σ θ := by
  unfold denom
  apply Finset.sum_congr rfl
  intro j _
  have h : fourier (T := T) 1 ((-θ) j) =
      (starRingEnd ℂ) (fourier 1 (θ j)) := by
    rw [Pi.neg_apply, fourier_apply, smul_neg, fourier_neg']
  rw [h]
  have hn : ‖1 - (starRingEnd ℂ) (fourier (T := T) 1 (θ j))‖ =
      ‖1 - fourier (T := T) 1 (θ j)‖ := by
    simpa only [map_sub, map_one] using Complex.norm_conj (1 - fourier (T := T) 1 (θ j))
  rw [hn]

/-- Fourier coefficients of the inverse symbol on a symmetric cut-off are real. -/
theorem inverseCutLp_coeff_im_eq_zero (K : Cutoff σ T)
    (hK : ∀ θ, -θ ∈ K.set ↔ θ ∈ K.set) (k : ι → ℤ) :
    (torusCoeff (inverseCutLp K) k).im = 0 := by
  apply torusCoeff_im_eq_zero
  intro θ
  by_cases hθ : θ ∈ K.set
  · simp [inverseCutMul, Set.indicator_of_mem ((hK θ).2 hθ),
      Set.indicator_of_mem hθ, denom_neg]
  · simp [inverseCutMul, Set.indicator_of_notMem hθ,
      Set.indicator_of_notMem (mt (hK θ).1 hθ)]

/-- The high-frequency projection also has real Fourier coefficients. -/
theorem indicatorLp_coeff_im_eq_zero (K : Cutoff σ T)
    (hK : ∀ θ, -θ ∈ K.set ↔ θ ∈ K.set) (k : ι → ℤ) :
    (torusCoeff (indicatorLp K) k).im = 0 := by
  apply torusCoeff_im_eq_zero
  intro θ
  by_cases hθ : θ ∈ K.set
  · simp [Set.indicator_of_mem hθ, Set.indicator_of_mem ((hK θ).2 hθ)]
  · simp [Set.indicator_of_notMem hθ, Set.indicator_of_notMem (mt (hK θ).1 hθ)]

theorem ballComplCutoff_neg_mem (hσ : ∀ j, 0 < σ j) {r : ℝ} (hr : 0 < r)
    (θ : ι → AddCircle T) :
    -θ ∈ (ballComplCutoff (T := T) hσ hr).set ↔
      θ ∈ (ballComplCutoff (T := T) hσ hr).set := by
  simp [ballComplCutoff_set, norm_neg]

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open MeasureTheory Finset AddCircle
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {T : ℝ} [Fact (0 < T)]

omit [Fact (0 < T)] in
theorem torusChar_add (x y : ι → ℤ) (θ : ι → AddCircle T) :
    torusChar (x+y) θ = torusChar x θ * torusChar y θ := by
  simp only [torusChar,Pi.add_apply,fourier_add,← Finset.prod_mul_distrib]

/-- The anchored multiplier at x, using unit Fourier weights and no cutoff.
The difference of characters removes the singularity at the origin. -/
noncomputable def anchoredMul (j : ι) (x : ι → ℤ) (θ : ι → AddCircle T) : ℂ :=
  (torusChar x θ-1)*cutMul (fun _ => 1) Set.univ j θ

omit [Fact (0 < T)] in
theorem anchoredMul_sub (j : ι) (x y : ι → ℤ) (θ : ι → AddCircle T) :
    anchoredMul j y θ-anchoredMul j x θ =
      torusChar x θ*anchoredMul j (y-x) θ := by
  unfold anchoredMul
  have h := torusChar_add x (y-x) θ
  rw [show x+(y-x)=y by abel] at h
  rw [h]
  ring

omit [Fact (0 < T)] in
theorem anchoredMul_add (j : ι) (x y : ι → ℤ) (θ : ι → AddCircle T) :
    anchoredMul j (x+y) θ = anchoredMul j x θ+torusChar x θ*anchoredMul j y θ := by
  unfold anchoredMul
  rw [torusChar_add]
  ring

omit [Fact (0 < T)] in
theorem norm_anchoredMul_single_le [DecidableEq ι] (j k : ι) (θ : ι → AddCircle T) :
    ‖anchoredMul j (Pi.single k 1) θ‖ ≤ 1 := by
  classical
  have hD (l : ι) : ‖1-fourier (T := T) 1 (θ l)‖^2 ≤ denom (fun _ => 1) θ := by
    unfold denom
    simp only [one_mul]
    exact Finset.single_le_sum (f := fun k => ‖1-fourier (T := T) 1 (θ k)‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
  by_cases hd : denom (fun _ => 1) θ = 0
  · simp [anchoredMul,cutMul,hd]
  · have hp : 0 < denom (fun _ => 1) θ := lt_of_le_of_ne
      (le_trans (sq_nonneg _) (hD j)) (Ne.symm hd)
    rw [anchoredMul,torusChar_single,cutMul,Set.indicator_of_mem (Set.mem_univ _),
       norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    simp only [Complex.ofReal_one,one_mul]
    rw [norm_sub_rev (fourier 1 (θ k)) 1,← mul_div_assoc]
    apply (div_le_iff₀ hp).2
    rw [one_mul]
    nlinarith [hD j,hD k,sq_nonneg (‖1-fourier (T := T) 1 (θ k)‖-‖1-fourier (T := T) 1 (θ j)‖)]

omit [Fact (0 < T)] in
theorem exists_norm_anchoredMul_le (j : ι) (x : ι → ℤ) :
    ∃ C : ℝ, ∀ θ : ι → AddCircle T, ‖anchoredMul j x θ‖ ≤ C := by
  classical
  let G : AddSubgroup (ι → ℤ) :=
    { carrier := {x | ∃ C : ℝ, ∀ θ : ι → AddCircle T, ‖anchoredMul j x θ‖ ≤ C}
      zero_mem' := ⟨0,fun θ => by simp [anchoredMul]⟩
      add_mem' := by
        rintro x y ⟨C,hC⟩ ⟨D,hD⟩
        refine ⟨C+D,fun θ => ?_⟩
        rw [anchoredMul_add]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,norm_torusChar,one_mul]
        exact add_le_add (hC θ) (hD θ)
      neg_mem' := by
        rintro x ⟨C,hC⟩
        refine ⟨C,fun θ => ?_⟩
        have h := anchoredMul_add j x (-x) θ
        rw [add_neg_cancel] at h
        have hz : anchoredMul j 0 θ = 0 := by simp [anchoredMul]
        rw [hz] at h
        have hh : torusChar x θ*anchoredMul j (-x) θ = -anchoredMul j x θ := by
          rw [← add_eq_zero_iff_eq_neg]
          rw [add_comm]
          exact h.symm
        have hn := congrArg norm hh
        rw [norm_mul,norm_torusChar,one_mul,norm_neg] at hn
        exact hn.le.trans (hC θ) }
  have hsingle (k : ι) : Pi.single k 1 ∈ G := ⟨1,norm_anchoredMul_single_le j k⟩
  have hx : x = ∑ k : ι, (x k) • Pi.single k (1:ℤ) := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  have hxG : x ∈ G := by
    rw [hx]
    exact G.sum_mem fun k hk => G.zsmul_mem (hsingle k) _
  exact hxG

theorem memLp_anchoredMul (j : ι) (x : ι → ℤ) :
    MemLp (anchoredMul j x) 2 (torusMeasure ι T) := by
  obtain ⟨C,hC⟩ := exists_norm_anchoredMul_le (T := T) j x
  have hm : Measurable (anchoredMul (T := T) j x) :=
    ((continuous_torusChar x).measurable.sub measurable_const).mul
      (measurable_cutMul (fun _ => 1) MeasurableSet.univ j)
  exact (memLp_top_of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)).mono_exponent le_top

noncomputable def anchoredLp (j : ι) (x : ι → ℤ) : Lp ℂ 2 (torusMeasure ι T) :=
  (memLp_anchoredMul j x).toLp _

theorem anchoredLp_sub (j : ι) (x y : ι → ℤ) :
    anchoredLp (T := T) j y-anchoredLp j x = charMul x (anchoredLp j (y-x)) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (anchoredLp (T := T) j y) (anchoredLp j x),
    (memLp_anchoredMul (T := T) j y).coeFn_toLp,
    (memLp_anchoredMul (T := T) j x).coeFn_toLp,
    coeFn_charMul x (anchoredLp (T := T) j (y-x)),
    (memLp_anchoredMul (T := T) j (y-x)).coeFn_toLp] with θ h h₁ h₂ h₃ h₄
  change (anchoredLp (T := T) j y) θ = _ at h₁
  change (anchoredLp (T := T) j x) θ = _ at h₂
  change (anchoredLp (T := T) j (y-x)) θ = _ at h₄
  rw [h,Pi.sub_apply,h₁,h₂,h₃,h₄,anchoredMul_sub]


theorem sum_anchoredMul_diff [DecidableEq ι] (x : ι → ℤ) (θ : ι → AddCircle T)
    (hθ : θ ≠ 0) :
    (∑ j : ι, (anchoredMul j x θ-anchoredMul j (x-Pi.single j 1) θ)) =
      torusChar x θ := by
  have hD : ∀ θ ∈ ({θ : ι → AddCircle T | θ ≠ 0}), denom (fun _ => 1) θ ≠ 0 :=
    fun θ hθ => (denom_pos (fun _ => zero_lt_one) hθ).ne'
  have hs := sum_cutMul (fun _ : ι => 1) {θ : ι → AddCircle T | θ ≠ 0} hD θ
  have hm : θ ∈ {θ : ι → AddCircle T | θ ≠ 0} := hθ
  simp only [cutMul,Set.indicator_of_mem hm] at hs
  have ht (j : ι) :
      anchoredMul j x θ-anchoredMul j (x-Pi.single j 1) θ =
        -torusChar x θ * (((starRingEnd ℂ) (fourier (T := T) 1 (θ j))-1)*
          cutMul (fun _ => 1) Set.univ j θ) := by
    have hchar : torusChar (x-Pi.single j 1) θ =
        torusChar x θ * (starRingEnd ℂ) (fourier (T := T) 1 (θ j)) := by
      rw [sub_eq_add_neg,torusChar_add,torusChar_neg,torusChar_single]
    unfold anchoredMul
    rw [hchar]
    ring
  rw [Finset.sum_congr rfl (fun j _ => ht j),← Finset.mul_sum]
  simp only [cutMul,Set.indicator_of_mem (Set.mem_univ _)]
  rw [hs]
  ring

theorem ae_torus_ne_zero [Nonempty ι] : ∀ᵐ θ ∂torusMeasure ι T, θ ≠ 0 := by
  rw [ae_iff]
  have h : torusMeasure ι T {0} = 0 := by
    unfold torusMeasure
    rw [Measure.pi_singleton]
    obtain ⟨i⟩ := ‹Nonempty ι›
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hV : volume ({0} : Set (AddCircle T)) = 0 := by
      rw [← Metric.closedBall_zero,AddCircle.volume_closedBall]
      simp [min_eq_right (le_of_lt (Fact.out : 0 < T))]
    rw [AddCircle.volume_eq_smul_haarAddCircle,Measure.smul_apply] at hV
    exact (mul_eq_zero.mp hV).resolve_left (by simp [(Fact.out : 0 < T)])
  rw [show {a : ι → AddCircle T | ¬a ≠ 0} = {0} by ext a; simp]
  exact h

theorem sum_anchoredLp_diff [Nonempty ι] [DecidableEq ι] (x : ι → ℤ) :
    (∑ j : ι, (anchoredLp (T := T) j x-anchoredLp j (x-Pi.single j 1))) =
      torusCharLp x := by
  apply Lp.ext
  have h (j : ι) : ∀ᵐ θ ∂torusMeasure ι T,
      ((anchoredLp (T := T) j x-anchoredLp j (x-Pi.single j 1) : Lp ℂ 2 (torusMeasure ι T)) : (ι → AddCircle T) → ℂ) θ =
        anchoredMul j x θ-anchoredMul j (x-Pi.single j 1) θ := by
    filter_upwards [Lp.coeFn_sub (anchoredLp (T := T) j x) (anchoredLp j (x-Pi.single j 1)),
      (memLp_anchoredMul (T := T) j x).coeFn_toLp,
      (memLp_anchoredMul (T := T) j (x-Pi.single j 1)).coeFn_toLp] with θ h h₁ h₂
    change (anchoredLp (T := T) j x) θ = _ at h₁
    change (anchoredLp (T := T) j (x-Pi.single j 1)) θ = _ at h₂
    rw [h,Pi.sub_apply,h₁,h₂]
  filter_upwards [coeFn_finset_sum Finset.univ (fun j : ι =>
    anchoredLp (T := T) j x-anchoredLp j (x-Pi.single j 1)),ae_all_iff.2 h,
    (memLp_torusChar (T := T) x 2).coeFn_toLp,ae_torus_ne_zero (ι := ι) (T := T)]
    with θ hs hh hchar hθ
  change (torusCharLp (T := T) x) θ = _ at hchar
  rw [hs,hchar,Finset.sum_congr rfl (fun j _ => hh j),sum_anchoredMul_diff x θ hθ]

end OrientedLines.Analysis
