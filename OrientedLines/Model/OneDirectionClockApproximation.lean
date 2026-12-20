module

public import OrientedLines.Model.OneDirectionResidualMax
public import OrientedLines.Model.ClockScaling
import OrientedLines.Model.OneDirectionCorrectorMax

/-!
# Uniform approximation of the original walk by its corrected martingale

Both terms discarded in the cutoff decomposition are negligible under
the quenched law. The low-frequency estimate is made at the actual
jump count, using only a compact-horizon consequence of the clock law.
-/

@[expose] public section
open MeasureTheory Filter Finset Set OrientedLines.Analysis
open scoped Topology
namespace OrientedLines

local instance dyadicApproxPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The quenched skeleton martingale with the prescribed dyadic cutoff. -/
noncomputable def axialDyadicMartingale (n : ℕ) (ω : Environment 1) (j : Axis) (k : ℕ)
    (c : ℕ → Choice) : ℝ :=
  correctedSkeletonMartingale (axialCorrectorAt (axialDyadicRadius n) (axialDyadicRadius_ge_one n))
    ω j k c

/-- Normalizing factor used for the axial martingale in the dyadic estimates. -/
noncomputable def axialDyadicScale (n : ℕ) : ℝ :=
  Real.sqrt ((2 : ℝ)^n * ((n : ℝ)+1))

theorem axialDyadicScale_pos (n : ℕ) : 0 < axialDyadicScale n := by
  unfold axialDyadicScale
  positivity

/-- One cutoff and one exceptional set suffice for every compact horizon
of the walk in physical time. -/
theorem ae_quenched_axialResidual_at_clock :
    ∀ᵐ ω ∂environmentLaw 1, ∀ᵐ p ∂quenchedLaw ω 0,
      ∀ M ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 M,
        |axialResidualSum n ((realizedJumpClock p.1).count ((2 : ℝ)^n*t)) (ω,p.2)| <
          ε * axialDyadicScale n := by
  filter_upwards [ae_quenched_axialResidualSum_dyadic] with ω hω
  have hω' := (Measure.quasiMeasurePreserving_snd (μ := gapLaw) (ν := skeletonLaw ω 0)).ae hω
  filter_upwards [hω', ae_quenched_clock_count_uniform ω 0] with p hp hclock M hM ε hε
  have htend : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨b,hb⟩ := (htend.eventually_ge_atTop (3 * M+1)).exists
  filter_upwards [hp b ε hε, htend.eventually (hclock M hM 1 (by norm_num))] with n hh hc t ht
  apply hh
  have hT : 0 < (2 : ℝ)^n := by positivity
  have he := (abs_lt.1 (hc t ht)).2
  have hh' : ((realizedJumpClock p.1).count ((2 : ℝ)^n*t) : ℝ) / (2 : ℝ)^n ≤ (2 : ℝ)^b := by
    linarith only [he, hb, ht.2]
  have hh'' := (div_le_iff₀ hT).1 hh'
  rw [show (2 : ℝ)^b * 2^n = 2^(n+b) by rw [pow_add, mul_comm]] at hh''
  exact_mod_cast hh''

private theorem axialDyadic_log_scale_le (n : ℕ) :
    Real.sqrt ((2 : ℝ)^n * Real.log ((2 : ℝ)^n)) ≤ axialDyadicScale n := by
  unfold axialDyadicScale
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.log_pow]
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
  nlinarith only [h, Nat.cast_nonneg (α := ℝ) n]

private theorem ae_axialDyadic_decomposition :
    ∀ᵐ ω ∂environmentLaw 1, ∀ n k : ℕ, ∀ c : ℕ → Choice,
      axialDyadicMartingale n ω 0 k c =
        (walkState 0 c k 0 : ℝ) +
          (axialCorrectorAt (axialDyadicRadius n) (axialDyadicRadius_ge_one n)
            (translate (walkState 0 c k) ω) -
          axialCorrectorAt (axialDyadicRadius n) (axialDyadicRadius_ge_one n) ω) -
          axialResidualSum n k (ω,c) / 3 := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  have h := ae_all_iff.2 fun n : ℕ =>
    ae_correctedSkeleton_decomposition i rfl (ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ 0} => by norm_num : ∀ _ : {j : Axis // j ≠ 0}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le (axialDyadicRadius_ge_one n))))
  filter_upwards [h] with ω hω n k c
  have hh := hω n 0 k c
  simp only [if_true, ← Finset.sum_div] at hh
  simpa only [axialDyadicMartingale, axialResidualSum, axialCorrectorAt, axialLowFreqAt,
    envAtSkeleton, i, sub_eq_add_neg, add_assoc] using hh

/-- Under the original quenched path law, the rescaled walk is approximated
almost surely and uniformly on compact time intervals by its corrected
skeleton martingale evaluated at the original jump count. -/
theorem ae_quenched_axial_walk_martingale_approx :
    ∀ᵐ ω ∂environmentLaw 1, ∀ᵐ p ∂quenchedLaw ω 0,
      ∀ M ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 M,
        |(continuousPath 0 p ((2 : ℝ)^n*t) 0 : ℝ) -
          axialDyadicMartingale n ω 0 ((realizedJumpClock p.1).count ((2 : ℝ)^n*t)) p.2| <
            ε * axialDyadicScale n := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  have hc := ae_quenched_dyadic_corrector_increment_small i _ axialDyadicRadius_ge_one
    axialDyadicRadius_sq_corrector_bound
  filter_upwards [ae_axialDyadic_decomposition, ae_quenched_axialResidual_at_clock, hc]
    with ω hD hV hU
  filter_upwards [hV, hU] with p hVp hUp M hM ε hε
  filter_upwards [hVp M hM (ε/2) (by positivity), hUp M hM (ε/2) (by positivity)]
    with n hv hu t ht
  let s := (2 : ℝ)^n*t
  have hs : s ∈ Icc (0 : ℝ) (M*(2 : ℝ)^n) := by
    constructor
    · exact mul_nonneg (by positivity) ht.1
    · dsimp only [s]
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have hCorrector := (hu s hs).trans_le
    (mul_le_mul_of_nonneg_left (axialDyadic_log_scale_le n) (by positivity : 0 ≤ ε/2))
  have hResidual := hv t ht
  let k := (realizedJumpClock p.1).count s
  let u := axialCorrectorAt (axialDyadicRadius n) (axialDyadicRadius_ge_one n)
  let U := u (translate (continuousPath 0 p s) ω) - u ω
  let V := axialResidualSum n k (ω,p.2)
  have hU' : |U| < ε/2 * axialDyadicScale n := by
    simpa only [U, u, axialCorrectorAt, i, continuousPath_zero, translate_zero] using hCorrector
  have hV' : |V| < ε/2 * axialDyadicScale n := hResidual
  change |(walkState 0 p.2 k 0 : ℝ) - axialDyadicMartingale n ω 0 k p.2| < _
  rw [hD n k p.2]
  change |(walkState 0 p.2 k 0 : ℝ) - ((walkState 0 p.2 k 0 : ℝ) + U - V/3)| < _
  rw [show ∀ a : ℝ, a - (a+U-V/3) = -(U - V/3) by intro a; ring, abs_neg]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith only [hU', hV', abs_nonneg V]

end OrientedLines
