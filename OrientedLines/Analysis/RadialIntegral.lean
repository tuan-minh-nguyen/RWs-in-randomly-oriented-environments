module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Radial integrals in two dimensions

The squared Euclidean radius sends planar Lebesgue measure to `π` times
Lebesgue measure on the positive half-line. This turns the annular integrals
in Section 6.3 into one-dimensional integrals.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace OrientedLines.Analysis

private theorem volume_sq_norm_sublevel (s : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ s} =
      ENNReal.ofReal s * ENNReal.ofReal Real.pi := by
  by_cases hs : 0 ≤ s
  · have hset : {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ s} =
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt s) := by
      ext x
      simp only [mem_ofPred_eq, mem_closedBall, dist_zero_right]
      exact (Real.le_sqrt (norm_nonneg _) hs).symm
    rw [hset, EuclideanSpace.volume_closedBall_fin_two,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg s), Real.sq_sqrt hs]
  · have hset : {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ s} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hx => hs ((sq_nonneg _).trans hx)
    rw [hset, measure_empty, ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hs), zero_mul]

/-- The pushforward of planar volume by the squared Euclidean radius. -/
theorem map_sq_norm_volume_fin_two :
    Measure.map (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) volume =
      ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Ioi 0) := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) :=
    continuous_norm.pow 2 |>.measurable
  symm
  apply Measure.ext_of_Ioc'
  · intro a b _
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono inter_subset_left))
  · intro a b hab
    rw [Measure.map_apply hm measurableSet_Ioc, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ioc]
    have hpre : (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) ⁻¹' Ioc a b =
        {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ b} \
          {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ a} := by
      ext x
      simp only [mem_preimage, mem_Ioc, mem_sdiff, mem_ofPred_eq, not_le]
      exact and_comm
    have hinter : Ioc a b ∩ Ioi (0 : ℝ) = Ioc (max a 0) b := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Ioi, max_lt_iff]
      tauto
    have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ a} :=
      hm measurableSet_Iic
    have hsubset : {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ a} ⊆
        {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ b} :=
      fun _ hx => hx.trans hab.le
    rw [hpre, measure_sdiff hsubset hmeas.nullMeasurableSet,
      volume_sq_norm_sublevel, volume_sq_norm_sublevel, hinter, Real.volume_Ioc]
    · rw [← ENNReal.sub_mul (fun _ _ => ENNReal.ofReal_ne_top)]
      by_cases hb : 0 ≤ b
      · have hmax : ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by simp
        rw [← hmax, ← ENNReal.ofReal_sub b (le_max_right a 0)]
        exact mul_comm _ _
      · have ha : a ≤ 0 := hab.le.trans (le_of_not_ge hb)
        simp only [max_eq_right ha, sub_zero, ENNReal.ofReal_eq_zero.mpr ha,
          ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hb), zero_mul, mul_zero, tsub_zero]
    · rw [volume_sq_norm_sublevel]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- The squared length for any two real indices has the same pushforward. -/
theorem map_sum_sq_volume_of_card_two {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = 2) :
    Measure.map (fun x : ι → ℝ => ∑ j, x j ^ 2) volume =
      ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Ioi 0) := by
  classical
  let e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFinOfCardEq hι)
  have he : MeasurePreserving (e : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin 2)) :=
    e.measurePreserving
  have hp := he.comp (PiLp.volume_preserving_toLp ι)
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) :=
    (continuous_norm.pow 2).measurable
  have hval : (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) ∘
      (e ∘ @WithLp.toLp 2 (ι → ℝ)) = fun x => ∑ j, x j ^ 2 := by
    funext x
    change ‖e (WithLp.toLp 2 x)‖ ^ 2 = _
    rw [e.norm_map, EuclideanSpace.real_norm_sq_eq]
  rw [← hval, ← Measure.map_map hm hp.measurable, hp.map_eq, map_sq_norm_volume_fin_two]

section TwoDimensions

variable {ι : Type*} [Fintype ι] (hι : Fintype.card ι = 2)

include hι

/-- Squared-length level sets have zero planar volume. -/
theorem volume_sum_sq_eq_zero (a : ℝ) :
    volume {x : ι → ℝ | (∑ j, x j ^ 2) = a} = 0 := by
  have hm : Measurable (fun x : ι → ℝ => ∑ j, x j ^ 2) :=
    (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).measurable
  change volume ((fun x : ι → ℝ => ∑ j, x j ^ 2) ⁻¹' {a}) = 0
  rw [← Measure.map_apply hm (measurableSet_singleton a),
    map_sum_sq_volume_of_card_two hι, Measure.smul_apply, smul_eq_mul,
    measure_singleton, mul_zero]

/-- Radial integration over an annulus, in squared-radius variables. -/
theorem integral_sum_sq_annulus {a b : ℝ} (ha : 0 ≤ a)
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x in {x : ι → ℝ | (∑ j, x j ^ 2) ∈ Ioc a b},
        f (∑ j, x j ^ 2)) = Real.pi * ∫ s in Ioc a b, f s := by
  have hm : Measurable (fun x : ι → ℝ => ∑ j, x j ^ 2) :=
    (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).measurable
  change (∫ x, f (∑ j, x j ^ 2) ∂volume.restrict
    ((fun x : ι → ℝ => ∑ j, x j ^ 2) ⁻¹' Ioc a b)) = _
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,
    ← Measure.restrict_map hm measurableSet_Ioc, map_sum_sq_volume_of_card_two hι,
    Measure.restrict_smul, Measure.restrict_restrict_of_subset,
    integral_smul_measure, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
  exact fun _ hs => ha.trans_lt hs.1

/-- The reciprocal squared radius has a logarithmic integral on an annulus. -/
theorem integral_inv_sum_sq_annulus {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in {x : ι → ℝ | (∑ j, x j ^ 2) ∈ Ioc a b},
      (∑ j, x j ^ 2)⁻¹) = Real.pi * Real.log (b / a) := by
  rw [integral_sum_sq_annulus hι ha.le (fun s => s⁻¹) measurable_inv,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

/-- The reciprocal fourth power of the radius has an explicit integral on an annulus. -/
theorem integral_inv_four_annulus {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in {x : ι → ℝ | (∑ j, x j ^ 2) ∈ Ioc a b},
      ((∑ j, x j ^ 2) ^ (-(2 : ℤ)))) = Real.pi * (a⁻¹ - b⁻¹) := by
  have hm : Measurable (fun s : ℝ => s ^ (-(2 : ℤ))) := measurable_id.pow_const _
  rw [integral_sum_sq_annulus hι ha.le _ hm,
    ← intervalIntegral.integral_of_le hab,
    integral_zpow (n := -(2 : ℤ)) (Or.inr ⟨by decide, notMem_uIcc_of_lt ha
      (ha.trans_le hab)⟩)]
  norm_num [zpow_neg_one]
  ring

end TwoDimensions

end OrientedLines.Analysis
