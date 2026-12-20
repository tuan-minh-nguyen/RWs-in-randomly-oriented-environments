module

public import OrientedLines.Model.ExponentialClock
import OrientedLines.Model.PathMoments
import OrientedLines.Analysis.PoissonPairPolynomial
import OrientedLines.Analysis.SummableSecondMoment
import Mathlib.Analysis.PSeries

/-!
# Uniform scaling of the actual rate-three clock

Exact fixed-time count variances and monotonicity suffice. Independent
increments of the counting process are not required.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set Filter OrientedLines.Analysis
open scoped ENNReal NNReal Topology
namespace OrientedLines

/-- The actual count at time (t) has variance (3t). -/
theorem integral_count_centered_sq {t : ℝ} (ht : 0 ≤ t) :
    (∫ g : ClockSpace, (((realizedJumpClock g).count t : ℝ) - 3 * t) ^ 2 ∂gapLaw) =
      3 * t := by
  let r : ℝ≥0 := ⟨3 * t, by positivity⟩
  let X : ℕ → ℝ := fun n => ((n : ℝ) - r) ^ 2
  let N : ClockSpace → ℕ := fun g => (realizedJumpClock g).count t
  have hX : Measurable X := measurable_of_countable _
  have hN : Measurable N := measurable_count t
  change (∫ g, X (N g) ∂gapLaw) = _
  rw [← integral_map hN.aemeasurable hX.aestronglyMeasurable]
  have hmap : gapLaw.map N = poissonMeasure r := map_count_eq_poisson ht
  rw [hmap]
  exact poisson_integral_centered_count_sq r

private theorem ae_gap_square_integer_scaling :
    ∀ᵐ g ∂gapLaw, Tendsto (fun n : ℕ => ((realizedJumpClock g).count ((n : ℝ) ^ 2) : ℝ) /
      (n : ℝ) ^ 2) atTop (𝓝 3) := by
  let X (n : ℕ) (g : ClockSpace) :=
    ((realizedJumpClock g).count ((n : ℝ) ^ 2) : ℝ) / (n : ℝ) ^ 2 - 3
  have hi (n : ℕ) : Integrable (fun g => X n g ^ 2) gapLaw := by
    let N : ClockSpace → ℕ := fun g => (realizedJumpClock g).count ((n : ℝ) ^ 2)
    have h : MemLp (fun g => (N g : ℝ)) 2 gapLaw :=
      memLp_two_of_lintegral_sq N (measurable_count _) (lintegral_count_sq_lt_top (sq_nonneg _))
    have hX : MemLp (X n) 2 gapLaw := by
      have he : X n = (fun g => ((n : ℝ) ^ 2)⁻¹ * (N g : ℝ)) - (fun _ => 3) := by
        funext g
        simp only [X, N, div_eq_mul_inv, Pi.sub_apply, mul_comm ((n : ℝ) ^ 2)⁻¹]
      rw [he]
      exact (h.const_mul ((n : ℝ) ^ 2)⁻¹).sub (memLp_const (3 : ℝ))
    exact hX.integrable_sq
  have hS : Summable (fun n : ℕ => ∫ g, X n g ^ 2 ∂gapLaw) := by
    have hB : Summable (fun n : ℕ => 3 * (1 / (n : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left _
    apply hB.of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hpos : 0 < (n : ℝ) ^ 2 := by exact pow_pos (by exact_mod_cast hn) _
    have he (g : ClockSpace) : X n g =
        (((realizedJumpClock g).count ((n : ℝ) ^ 2) : ℝ) - 3 * (n : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
      dsimp [X]
      field_simp [hpos.ne']
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    simp_rw [he, div_pow]
    rw [integral_div, integral_count_centered_sq (sq_nonneg _)]
    exact le_of_eq (by field_simp [hpos.ne'])
  filter_upwards [ae_tendsto_zero_of_summable_secondMoment X hi hS] with g hg
  have h := hg.add (tendsto_const_nhds (x := (3 : ℝ)))
  simpa only [X, sub_add_cancel, zero_add] using h

private theorem count_ratio_from_integer_squares (c : JumpClock)
    (h : Tendsto (fun n : ℕ => (c.count ((n : ℝ) ^ 2) : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 3)) :
    Tendsto (fun t : ℝ => (c.count t : ℝ) / t) atTop (𝓝 3) := by
  let n (t : ℝ) := ⌊Real.sqrt t⌋₊
  have hn : Tendsto n atTop atTop := tendsto_nat_floor_atTop.comp Real.tendsto_sqrt_atTop
  have hnR : Tendsto (fun t => (n t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hinv : Tendsto (fun t => (n t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnR
  have hsp : Tendsto (fun t => ((n t : ℝ) + 1) / n t) atTop (𝓝 1) := by
    have hu := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    rw [add_zero] at hu
    refine hu.congr' ?_
    filter_upwards [hn.eventually_ge_atTop 1] with t ht
    have ht' : (n t : ℝ) ≠ 0 := by exact_mod_cast (by omega : n t ≠ 0)
    field_simp
  have hsm : Tendsto (fun t => (n t : ℝ) / ((n t : ℝ) + 1)) atTop (𝓝 1) := by
    have h := hsp.inv₀ one_ne_zero
    simpa only [inv_one, inv_div] using h
  have hleft : Tendsto (fun t => ((c.count ((n t : ℝ) ^ 2) : ℝ) / (n t : ℝ) ^ 2) *
    ((n t : ℝ) / ((n t : ℝ) + 1)) ^ 2) atTop (𝓝 3) := by
    simpa using (h.comp hn).mul (hsm.pow 2)
  have hn1 : Tendsto (fun t => n t + 1) atTop atTop :=
    tendsto_add_atTop_nat 1 |>.comp hn
  have hright : Tendsto (fun t => ((c.count (((n t : ℝ) + 1) ^ 2) : ℝ) / ((n t : ℝ) + 1) ^ 2) *
    (((n t : ℝ) + 1) / (n t : ℝ)) ^ 2) atTop (𝓝 3) := by
    simpa only [Function.comp_apply, Nat.cast_succ, one_pow, mul_one] using (h.comp hn1).mul (hsp.pow 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft hright
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hn.eventually_ge_atTop 1] with t ht hnt
    have h₀ : (n t : ℝ) ≤ Real.sqrt t := Nat.floor_le (Real.sqrt_nonneg _)
    have h₁ : Real.sqrt t ≤ (n t : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hlow : (n t : ℝ) ^ 2 ≤ t := by
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h₀ 2).trans_eq
        (Real.sq_sqrt (zero_le_one.trans ht))
    have hupp : t ≤ ((n t : ℝ) + 1) ^ 2 := by
      exact (Real.sq_sqrt (zero_le_one.trans ht)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2)
    have hn₀ : (n t : ℝ) ≠ 0 := by exact_mod_cast (by omega : n t ≠ 0)
    have hn₁ : 0 < (n t : ℝ) + 1 := by positivity
    rw [show (c.count ((n t : ℝ) ^ 2) : ℝ) / (n t : ℝ) ^ 2 *
        ((n t : ℝ) / ((n t : ℝ) + 1)) ^ 2 =
          (c.count ((n t : ℝ) ^ 2) : ℝ) / ((n t : ℝ) + 1) ^ 2 by
        field_simp [hn₀, hn₁.ne']]
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (zero_lt_one.trans_le ht) hupp).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast c.monotone_count hlow) (zero_le_one.trans ht))
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hn.eventually_ge_atTop 1] with t ht hnt
    have h₀ : (n t : ℝ) ≤ Real.sqrt t := Nat.floor_le (Real.sqrt_nonneg _)
    have h₁ : Real.sqrt t ≤ (n t : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hlow : (n t : ℝ) ^ 2 ≤ t := by
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h₀ 2).trans_eq
        (Real.sq_sqrt (zero_le_one.trans ht))
    have hupp : t ≤ ((n t : ℝ) + 1) ^ 2 := by
      exact (Real.sq_sqrt (zero_le_one.trans ht)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2)
    have hn₀ : 0 < (n t : ℝ) := by exact_mod_cast (by omega : 0 < n t)
    have hn₁ : 0 < (n t : ℝ) + 1 := by positivity
    rw [show (c.count (((n t : ℝ) + 1) ^ 2) : ℝ) / ((n t : ℝ) + 1) ^ 2 *
        (((n t : ℝ) + 1) / (n t : ℝ)) ^ 2 =
          (c.count (((n t : ℝ) + 1) ^ 2) : ℝ) / (n t : ℝ) ^ 2 by
        field_simp [hn₀.ne', hn₁.ne']]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast c.monotone_count hupp)
      (zero_le_one.trans ht)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sq_pos_of_pos hn₀) hlow)

/-- The rate-three clock obeys a pathwise law of large numbers. -/
theorem ae_clock_count_scaling :
    ∀ᵐ g ∂gapLaw, Tendsto (fun t : ℝ => ((realizedJumpClock g).count t : ℝ) / t) atTop (𝓝 3) :=
  ae_gap_square_integer_scaling.mono fun g => count_ratio_from_integer_squares (realizedJumpClock g)

private theorem uniform_clock_count_scaling (c : JumpClock)
    (hc : Tendsto (fun t : ℝ => (c.count t : ℝ) / t) atTop (𝓝 3))
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ s ∈ Icc (0 : ℝ) M,
      |(c.count (T * s) : ℝ) / T - 3 * s| < ε := by
  let δ := ε / (M + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hc' := (Metric.tendsto_nhds.1 hc) δ hδ
  obtain ⟨A, hA⟩ := eventually_atTop.1 hc'
  let B := max A 1
  let D := (c.count B : ℝ) + 3 * B
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  filter_upwards [eventually_ge_atTop (max 1 (D / ε + 1))] with T hT s hs
  have hT₀ : 0 < T := zero_lt_one.trans_le ((le_max_left _ _).trans hT)
  by_cases hlarge : B ≤ T * s
  · have hTs : 0 < T * s := hB.trans_le hlarge
    have hs₀ : 0 < s := pos_of_mul_pos_right hTs hT₀.le
    have hNear := hA (T * s) ((le_max_left _ _).trans hlarge)
    rw [Real.dist_eq] at hNear
    have he : (c.count (T * s) : ℝ) / T - 3 * s =
        ((c.count (T * s) : ℝ) / (T*s) - 3) * s := by
      field_simp [hT₀.ne', hs₀.ne']
    rw [he, abs_mul, abs_of_nonneg hs.1]
    refine (mul_lt_mul_of_pos_right hNear hs₀).trans_le ?_
    have hh : δ * (M+1) = ε := by
      dsimp [δ]
      field_simp
    rw [← hh]
    exact mul_le_mul_of_nonneg_left (hs.2.trans (le_add_of_nonneg_right zero_le_one)) hδ.le
  · have hsmall : T * s ≤ B := le_of_not_ge hlarge
    have hMono : (c.count (T * s) : ℝ) ≤ c.count B := by exact_mod_cast c.monotone_count hsmall
    have hO : 3 * s ≤ 3 * B / T := by
      rw [le_div_iff₀ hT₀]
      nlinarith only [hsmall]
    have hDt : D / T < ε := by
      rw [div_lt_iff₀ hT₀]
      have hh : D / ε + 1 ≤ T := (le_max_right _ _).trans hT
      have ht' : D / ε < T := (lt_add_one _).trans_le hh
      rwa [div_lt_iff₀ hε, mul_comm] at ht'
    refine (abs_sub_le _ 0 _).trans_lt ?_
    rw [sub_zero, zero_sub, abs_neg]
    rw [abs_of_nonneg (by positivity : 0 ≤ (c.count (T * s) : ℝ) / T),
      abs_of_nonneg (mul_nonneg (by norm_num) hs.1)]
    apply lt_of_le_of_lt _ hDt
    dsimp only [D]
    rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_right hMono hT₀.le) hO

/-- The almost-sure count scaling is uniform over compact rescaled times,
under the original quenched law for every environment. -/
theorem ae_quenched_clock_count_uniform {dfix : ℕ} (ω : Environment dfix) (z : Lattice) :
    ∀ᵐ p ∂quenchedLaw ω z, ∀ M ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ∀ s ∈ Icc 0 M, |((realizedJumpClock p.1).count (T * s) : ℝ) / T - 3 * s| < ε := by
  have hmap : (quenchedLaw ω z).map Prod.fst = gapLaw := map_fst_quenchedLaw ω z
  have hPres : MeasurePreserving Prod.fst (quenchedLaw ω z) gapLaw := ⟨measurable_fst, hmap⟩
  filter_upwards [hPres.quasiMeasurePreserving.ae ae_clock_count_scaling] with p hp M hM ε hε
  exact uniform_clock_count_scaling (realizedJumpClock p.1) hp hM hε

end OrientedLines
