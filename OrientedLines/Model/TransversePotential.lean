module

public import OrientedLines.Model.MarkScenerySpectral
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A heat-smoothed potential for the original transverse mark chain

The same discrete transition law is used to smooth the sharp low-frequency
cutoff and to bound its occupation moments.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set Filter OrientedLines.Analysis
open scoped ENNReal NNReal Topology
namespace OrientedLines

local instance potentialPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private abbrev Free := {j : Axis // j ≠ 0}
private abbrev Torus := Free → AddCircle (2 * Real.pi)
private noncomputable abbrev μT := torusMeasure Free (2 * Real.pi)
private noncomputable abbrev stepSym (θ : Torus) : ℝ := 1 - denom (fun _ => (1 / 2 : ℝ)) θ / 3

theorem transverseMarkMass_nonneg (n : ℕ) (x : TorusIndex 0) : 0 ≤ transverseMarkMass n x :=
  ENNReal.toReal_nonneg

theorem transverseMarkMass_le_one (n : ℕ) (x : TorusIndex 0) : transverseMarkMass n x ≤ 1 := by
  rw [transverseMarkMass, measureReal_def, ← ENNReal.toReal_one]
  apply ENNReal.toReal_mono ENNReal.one_ne_top
  exact (measure_mono (Set.subset_univ _)).trans_eq (measure_univ (μ := markLaw))

private theorem abs_stepSym_le_one (θ : Torus) : |stepSym θ| ≤ 1 := by
  have h := transverse_denom_bounds θ
  exact abs_le.mpr ⟨by dsimp [stepSym]; linarith only [h.2],
    by dsimp [stepSym]; linarith only [h.1]⟩

private theorem norm_mul_char_stepSym (θ : Torus) (x : TorusIndex 0) (n : ℕ) :
    ‖torusChar x θ * ((stepSym θ : ℝ) : ℂ) ^ n‖ ≤ 1 := by
  rw [norm_mul, norm_torusChar, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_stepSym_le_one θ)

/-- Convolution with the first (n) transverse steps adds (n) to the
discrete heat parameter. -/
theorem integral_transverseMarkMass_shift (q n : ℕ) (x : TorusIndex 0) :
    (∫ m, transverseMarkMass q (x - markPlaneState m n) ∂markLaw) =
      transverseMarkMass (q+n) x := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  let F : (ℕ → TransverseMark) × Torus → ℂ :=
    fun p => torusChar (-(x - markPlaneState p.1 n)) p.2 * ((stepSym p.2 : ℝ) : ℂ)^q
  have hF : Measurable F := by
    let G : TorusIndex 0 × Torus → ℂ := fun p => torusChar (-p.1) p.2
    let U : (ℕ → TransverseMark) × Torus → TorusIndex 0 × Torus :=
      fun p => (x - markPlaneState p.1 n, p.2)
    have hm : Measurable G :=
      measurable_from_prod_countable_right fun y => (continuous_torusChar (-y)).measurable
    have hU : Measurable U :=
      (measurable_const.sub ((measurable_markPlaneState n).comp measurable_fst)).prodMk measurable_snd
    have hc : Measurable (fun θ : Torus => ((stepSym θ : ℝ) : ℂ) ^ q) :=
      (Complex.continuous_ofReal.measurable.comp
        (continuous_const.sub ((continuous_denom _).div_const 3)).measurable).pow_const q
    exact (hm.comp hU).mul (hc.comp measurable_snd)
  have hFi : Integrable F (markLaw.prod μT) :=
    Integrable.of_bound hF.aestronglyMeasurable 1
      (Eventually.of_forall fun p => norm_mul_char_stepSym p.2 _ q)
  have h (m : ℕ → TransverseMark) :
      (transverseMarkMass q (x - markPlaneState m n) : ℂ) = ∫ θ, F (m,θ) ∂μT := by
    rw [transverseMarkMass_fourier]
    congr 1
    funext θ
    simp only [F, stepSym, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
  simp_rw [h]
  rw [← integral_prod F hFi, integral_prod_symm F hFi, transverseMarkMass_fourier]
  apply integral_congr_ae
  exact Eventually.of_forall fun θ => by
    have ht (m : ℕ → TransverseMark) :
        F (m, θ) = torusChar (-x) θ *
          (torusChar (markPlaneState m n) θ * ((stepSym θ : ℝ) : ℂ) ^ q) := by
      dsimp only [F]
      rw [neg_sub, sub_eq_neg_add, torusChar_add', mul_assoc]
    simp_rw [ht]
    rw [integral_const_mul, integral_mul_const, integral_markPlane_char]
    simp only [stepSym, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, pow_add, mul_comm _ (((1 : ℂ) - _ / 3) ^ q)]

private theorem one_div_geometric_three (n : ℕ) (hn : 0 < n) :
    (1 / 3 : ℝ) ^ n ≤ 1 / (n : ℝ) := by
  have h : n ≤ 3 ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hh : (0 : ℕ) < 3 ^ k := by positivity
      omega
  rw [one_div, inv_pow, one_div]
  exact inv_anti₀ (by exact_mod_cast hn) (by exact_mod_cast h)

/-- A uniform (1/n) bound for the original transverse heat law. -/
theorem transverseMarkMass_le_inv (n : ℕ) (hn : 0 < n) (x : TorusIndex 0) :
    transverseMarkMass n x ≤ (3 * Real.pi / 8 + 1) / n := by
  refine (transverseMarkMass_le n hn x).trans ?_
  rw [add_div]
  exact add_le_add (le_of_eq (by ring)) (one_div_geometric_three n hn)

private theorem add_log_reciprocal {x : ℝ} (hx : 0 < x) :
    (x + 1)⁻¹ ≤ Real.log (x + 1) - Real.log x := by
  have h₁ : 0 < x + 1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx h₁)
  rw [Real.log_div hx.ne' h₁.ne'] at h
  have he : x / (x + 1) - 1 = -(x + 1)⁻¹ := by field_simp; ring
  rw [he] at h
  linarith only [h]

private theorem sum_inv_add_le {q : ℕ} (hq : 0 < q) (N : ℕ) :
    (∑ k ∈ Finset.range N, ((q : ℝ) + k)⁻¹) ≤ (q : ℝ)⁻¹ + Real.log (1 + (N : ℝ) / q) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  cases N with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    have hs : (∑ k ∈ Finset.range n, ((q : ℝ) + (k+1 : ℕ))⁻¹) ≤
          Real.log ((q : ℝ) + n) - Real.log q := by
      calc
        _ ≤ ∑ k ∈ Finset.range n, (Real.log ((q : ℝ) + (k+1 : ℕ)) - Real.log ((q : ℝ) + k)) :=
          Finset.sum_le_sum fun k _ => by
            simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
              (add_log_reciprocal (add_pos_of_pos_of_nonneg hq' (Nat.cast_nonneg k)))
        _ = _ := by
          rw [Finset.sum_range_sub (fun k : ℕ => Real.log ((q : ℝ) + k))]
          simp
    have hlog : Real.log ((q : ℝ) + n) - Real.log q ≤ Real.log (1 + (n + 1 : ℕ) / q) := by
      rw [← Real.log_div (by positivity) hq'.ne']
      apply Real.log_le_log (by positivity)
      rw [add_div, div_self hq'.ne']
      gcongr
      exact_mod_cast n.le_succ
    simp only [Nat.cast_zero, add_zero]
    linarith only [hs, hlog]

/-- Uniform first moment of a heat potential accumulated over (N) visits
from an arbitrary starting point. -/
theorem transverse_heat_potential_mean_le {q : ℕ} (hq : 0 < q) (N : ℕ) (x : TorusIndex 0) :
    (∫ m, ∑ k ∈ Finset.range N, transverseMarkMass q (x - markPlaneState m k) ∂markLaw) ≤
      (3 * Real.pi / 8 + 1) * ((q : ℝ)⁻¹ + Real.log (1 + (N : ℝ) / q)) := by
  have hI (k : ℕ) : Integrable (fun m => transverseMarkMass q (x - markPlaneState m k)) markLaw :=
    Integrable.of_bound ((measurable_of_countable (transverseMarkMass q)).comp
      (measurable_const.sub (measurable_markPlaneState k))).aestronglyMeasurable 1
      (Eventually.of_forall fun m => by
        rw [Real.norm_of_nonneg (transverseMarkMass_nonneg _ _)]
        exact transverseMarkMass_le_one _ _)
  rw [integral_finsetSum _ fun k _ => hI k]
  simp_rw [integral_transverseMarkMass_shift]
  calc
    _ ≤ ∑ k ∈ Finset.range N, (3 * Real.pi / 8 + 1) / ((q+k : ℕ) : ℝ) :=
      Finset.sum_le_sum fun k _ => transverseMarkMass_le_inv _ (by omega) _
    _ = (3 * Real.pi / 8 + 1) * ∑ k ∈ Finset.range N, ((q : ℝ) + k)⁻¹ := by
      simp [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_add_le hq N) (by positivity)

end OrientedLines
