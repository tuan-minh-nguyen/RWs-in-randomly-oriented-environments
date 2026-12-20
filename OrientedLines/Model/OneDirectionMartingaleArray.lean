module

public import OrientedLines.Model.OneDirectionClockApproximation
public import OrientedLines.Model.OneDirectionLindeberg
public import OrientedLines.Whitt.Scalar.FourthMomentLindeberg
import OrientedLines.Whitt.PartialSums

/-!
# The normalised martingale arrays on every compact dyadic horizon

A factor of three converts the number of skeleton steps to elapsed time.
The axial scale includes the deterministic Brownian variance; free
directions use the ordinary diffusive scale.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset OrientedLines.Analysis
open scoped ENNReal Topology
namespace OrientedLines

local instance martArrayPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Number of deterministic skeleton steps at an integer rescaled horizon. -/
def axialArrayLength (H n : ℕ) : ℕ := 3 * H * 2^n

/-- Limiting variance factor at the end of the standardised time interval. -/
noncomputable def axialVarianceFactor (H : ℕ) : ℝ := (H : ℝ) * Real.log 2 / Real.pi

theorem axialVarianceFactor_pos {H : ℕ} (hH : 0 < H) : 0 < axialVarianceFactor H := by
  unfold axialVarianceFactor
  positivity [Real.log_pos (by norm_num : (1:ℝ) < 2)]

/-- Axial row divisor for the unit-variance polygon. -/
noncomputable def axialArrayScale (H n : ℕ) : ℝ :=
  Real.sqrt (axialVarianceFactor H) * axialDyadicScale n

theorem axialArrayScale_pos {H : ℕ} (hH : 0 < H) (n : ℕ) : 0 < axialArrayScale H n :=
  mul_pos (Real.sqrt_pos.2 (axialVarianceFactor_pos hH)) (axialDyadicScale_pos n)

@[simp]
theorem axialArrayScale_sq (H n : ℕ) :
    axialArrayScale H n ^ 2 = axialVarianceFactor H * ((2 : ℝ)^n * ((n : ℝ)+1)) := by
  have h : 0 ≤ axialVarianceFactor H := by
    unfold axialVarianceFactor
    positivity [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  unfold axialArrayScale axialDyadicScale
  rw [mul_pow, Real.sq_sqrt h, Real.sq_sqrt (by positivity)]

/-- Raw difference of the true dyadic skeleton martingale. -/
noncomputable def dyadicMartingaleIncrement (ω : Environment 1) (a : Axis) (n k : ℕ)
    (p : Skeleton) : ℝ :=
  axialDyadicMartingale n ω a (k+1) p - axialDyadicMartingale n ω a k p

theorem stronglyMeasurable_dyadicMartingaleIncrement
    (ω : Environment 1) (a : Axis) (n k : ℕ) :
    StronglyMeasurable[skeletonFiltration (k+1)] (dyadicMartingaleIncrement ω a n k) := by
  have h := correctedSkeletonMartingale_isMartingale
    (axialCorrectorAt (axialDyadicRadius n) (axialDyadicRadius_ge_one n)) ω a
  exact (h.stronglyAdapted (k+1)).sub ((h.stronglyAdapted k).mono (skeletonFiltration.mono (Nat.le_succ k)))

theorem memLp_dyadicMartingaleIncrement (ω : Environment 1) (a : Axis) (n k : ℕ) :
    MemLp (dyadicMartingaleIncrement ω a n k) 2 (skeletonLaw ω 0) := by
  have h := (stronglyMeasurable_dyadicMartingaleIncrement ω a n k).measurable
  apply (memLp_two_iff_integrable_sq
    ((h.mono (skeletonFiltration.le _) le_rfl).aestronglyMeasurable)).2
  exact integrable_of_measurable_prefix _ (h.pow_const _)

theorem condExp_dyadicMartingaleIncrement (ω : Environment 1) (a : Axis) (n k : ℕ) :
    (skeletonLaw ω 0)[dyadicMartingaleIncrement ω a n k | skeletonFiltration k] =ᵐ[skeletonLaw ω 0] 0 := by
  have h := correctedSkeletonMartingale_isMartingale
    (axialCorrectorAt (axialDyadicRadius n) (axialDyadicRadius_ge_one n)) ω a
  refine (condExp_sub (h.integrable (k+1)) (h.integrable k) _).trans ?_
  simpa only [sub_self] using (h.condExp_ae_eq (Nat.le_succ k)).sub (h.condExp_ae_eq (le_refl k))

/-- Array of true skeleton increments; deterministic divisions are
kept separate from the martingale and its filtration. -/
noncomputable def dyadicMartingaleArray (ω : Environment 1) (a : Axis) (H : ℕ) (s : ℕ → ℝ) :
    Whitt.Scalar.MartDiffArray (skeletonLaw ω 0) where
  𝓕 := fun _ => skeletonFiltration
  k := axialArrayLength H
  d n k := fun p => (s n)⁻¹ * dyadicMartingaleIncrement ω a n k p
  memLp n k := (memLp_dyadicMartingaleIncrement ω a n k).const_mul _
  adapted n k := (stronglyMeasurable_dyadicMartingaleIncrement ω a n k).const_mul _
  mgdiff n k := by
    refine (Whitt.Scalar.condExp_const_mul _ _).trans ?_
    filter_upwards [condExp_dyadicMartingaleIncrement ω a n k] with p hp
    rw [hp]
    simp

private theorem axialDyadicRadius_le_pow (n : ℕ) : axialDyadicRadius n ≤ (2:ℝ)^n := by
  apply le_of_sq_le_sq _ (by positivity)
  have h := axialDyadicRadius_sq_corrector_bound n
  have hd : (1:ℝ) ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h' : (2:ℝ)^n / ((n:ℝ)+1) ≤ (2:ℝ)^n :=
    div_le_self (by positivity) hd
  exact h.trans (h'.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)))

/-- The fourth-moment sum vanishes for every rescaling bounded below
by a positive multiple of the diffusive scale. -/
theorem ae_quenched_dyadicMartingaleArray_fourth
    (a : Axis) (H : ℕ) (s : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hs : ∀ n, c * Real.sqrt ((2:ℝ)^n) ≤ s n) :
    ∀ᵐ ω ∂environmentLaw 1,
      Tendsto (fun n => ∫ p, ∑ k ∈ Finset.range (axialArrayLength H n),
        (dyadicMartingaleArray ω a H s).d n k p ^ 4 ∂skeletonLaw ω 0) atTop (𝓝 0) := by
  have hN : ∀ᶠ n : ℕ in atTop, (axialArrayLength H n : ℝ) ≤ (3*(H:ℝ)) * 2^n :=
    Eventually.of_forall fun n => by simp [axialArrayLength]
  have h4 := ae_quenched_correctedIncrement_fourth_dyadic axialDyadicRadius axialDyadicRadius_ge_one
    a (axialArrayLength H) (by positivity : 0 ≤ 3*(H:ℝ)) hN (Eventually.of_forall axialDyadicRadius_le_pow)
  filter_upwards [h4] with ω hω
  let A := dyadicMartingaleArray ω a H s
  have hI (n k : ℕ) : Integrable (fun p => A.d n k p ^ 4) (skeletonLaw ω 0) :=
    integrable_of_measurable_prefix _ ((A.adapted n k).measurable.pow_const _)
  have hl := hω.div_const (c^4)
  simp only [zero_div] at hl
  refine squeeze_zero (fun n => integral_nonneg fun p => Finset.sum_nonneg fun _ _ => by positivity)
    (fun n => ?_) hl
  rw [← integral_div]
  refine integral_mono (integrable_finsetSum _ fun k _ => hI n k) ?_ ?_
  · have hi (k : ℕ) : Integrable (fun p => dyadicMartingaleIncrement ω a n k p ^ 4)
        (skeletonLaw ω 0) :=
      integrable_of_measurable_prefix _ ((stronglyMeasurable_dyadicMartingaleIncrement ω a n k).measurable.pow_const _)
    exact ((integrable_finsetSum _ fun k _ => hi k).div_const _).div_const _
  · intro p
    change (∑ k ∈ Finset.range (axialArrayLength H n),
      ((s n)⁻¹ * dyadicMartingaleIncrement ω a n k p)^4) ≤
      ((∑ k ∈ Finset.range (axialArrayLength H n), dyadicMartingaleIncrement ω a n k p ^ 4) /
        (2:ℝ)^(2*n)) / c^4
    simp_rw [mul_pow]
    rw [← Finset.mul_sum, inv_pow, div_div, ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => by positivity)
      (by positivity) ?_
    have hh := pow_le_pow_left₀ (show 0 ≤ c * Real.sqrt ((2:ℝ)^n) by positivity) (hs n) 4
    have hpow : (Real.sqrt ((2:ℝ)^n))^4 = (2:ℝ)^(2*n) := by
      rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (by positivity),
        ← pow_mul, mul_comm n 2]
    rw [mul_pow, hpow, mul_comm] at hh
    exact hh

/-- The conditional Lindeberg condition under the same lower bound
on the row divisor. -/
theorem ae_quenched_dyadicMartingaleArray_lindeberg
    (a : Axis) (H : ℕ) (s : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hs : ∀ n, c * Real.sqrt ((2:ℝ)^n) ≤ s n) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ ε, 0 < ε →
      TendstoInMeasure (skeletonLaw ω 0) (fun n => (dyadicMartingaleArray ω a H s).lindeberg n ε)
        atTop 0 := by
  filter_upwards [ae_quenched_dyadicMartingaleArray_fourth a H s hc hs] with ω hω
  let A := dyadicMartingaleArray ω a H s
  exact A.lindeberg_of_sum_fourth
    (fun n k => integrable_of_measurable_prefix _ ((A.adapted n k).measurable.pow_const _)) hω

end OrientedLines
