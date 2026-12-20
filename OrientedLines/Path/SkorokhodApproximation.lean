module

public import OrientedLines.Path.HalfLineLaws
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Transfer from continuous approximants into half-line Skorokhod space

For a compact family of continuous paths, every bounded continuous
Skorokhod test changes little under sufficiently small uniform
perturbations on a sufficiently long compact interval. This uses the
identity time change and does not assume a metric on the candidate space.
-/

@[expose] public section
open Filter Set MeasureTheory Topology
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace OrientedLines

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]

private def continuousToSkorokhod (x : C(ℝ≥0,E)) : SkorokhodSpace E :=
  SkorokhodSpace.ofContinuous x x.continuous

omit [SecondCountableTopology E] in
theorem compact_uniform_test_control (F : SkorokhodSpace E →ᵇ ℝ)
    {K : Set C(ℝ≥0,E)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∃ δ > (0:ℝ), ∀ y ∈ K, ∀ x : SkorokhodSpace E,
      (∀ t ≤ (H:ℝ≥0), dist (x t) (y t) ≤ δ) →
      |F x - F (SkorokhodSpace.ofContinuous y y.continuous)| < ε := by
  classical
  by_contra hf
  push Not at hf
  have h (n : ℕ) := hf n (1/((n:ℝ)+1)) (by positivity)
  choose y hy x hdist htest using h
  obtain ⟨z,hz,φ,hφ,hconv⟩ := hK.tendsto_subseq hy
  have hyJ : Tendsto (fun n => continuousToSkorokhod (y (φ n))) atTop (𝓝 (continuousToSkorokhod z)) :=
    (continuous_ofContinuous_halfLine.tendsto z).comp hconv
  have hxJ : Tendsto (fun n => x (φ n)) atTop (𝓝 (continuousToSkorokhod z)) := by
    apply SkorokhodSpace.IsJ1Limit.tendsto
    apply SkorokhodSpace.IsJ1Limit.of_locallyUniform
    intro H η hη
    obtain ⟨M,hM⟩ := exists_nat_gt (H:ℝ)
    have hMH : H ≤ (M:ℝ≥0) := by exact_mod_cast hM.le
    have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hconv _
      (isCompact_Icc (a := (0:ℝ≥0)) (b := H))
    have hd : ∃ d > (0:ℝ), ENNReal.ofReal (d+d) ≤ η := by
      by_cases htop : η = ∞
      · exact ⟨1,zero_lt_one,by rw [htop]; exact le_top⟩
      · refine ⟨η.toReal/2,half_pos (ENNReal.toReal_pos hη.ne' htop),?_⟩
        rw [add_halves, ENNReal.ofReal_toReal htop]
    obtain ⟨d,hd,hηd⟩ := hd
    have hr : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hsmall : Tendsto (fun n => 1 / ((φ n:ℝ)+1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using
        ((tendsto_inv_atTop_zero.comp hr).comp hφ.tendsto_atTop)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu d hd,
      hsmall.eventually_lt_const hd, hφ.tendsto_atTop.eventually_ge_atTop M] with n hn hdn hMn t ht
    have hcast : (M:ℝ≥0) ≤ (φ n:ℝ≥0) := by exact_mod_cast hMn
    have h₁ := (hdist (φ n) t (ht.trans (hMH.trans hcast))).trans_lt hdn
    have h₂ := hn t ⟨zero_le,ht⟩
    change edist (z t) (x (φ n) t) < η
    rw [edist_dist]
    refine ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < d+d)).2 ?_).trans_le hηd
    apply (dist_triangle (z t) (y (φ n) t) (x (φ n) t)).trans_lt
    rw [dist_comm (y (φ n) t) (x (φ n) t)]
    exact add_lt_add h₂ h₁
  have hFd := ((F.continuous.tendsto _).comp hxJ).sub ((F.continuous.tendsto _).comp hyJ)
  rw [sub_self] at hFd
  have habs := hFd.abs
  rw [abs_zero] at habs
  obtain ⟨n,hn⟩ := (habs.eventually_lt_const hε).exists
  exact (not_lt_of_ge (htest (φ n))) hn

omit [SecondCountableTopology E] in
/-- Joint locally uniform approximation in probability is enough to transfer
a continuous-path weak limit to the Skorokhod space. -/
theorem tendstoInDistribution_skorokhod_of_uniform_approx
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ℕ → Ω → SkorokhodSpace E} {Y : ℕ → Ω → C(ℝ≥0,E)} {Z : Ω' → C(ℝ≥0,E)}
    (hY : TendstoInDistribution Y atTop Z (fun _ => P) Q)
    (hYm : ∀ n, Measurable (Y n))
    (hh : IsTightMeasureSet (Set.range fun n => P.map (Y n)))
    (hX : ∀ n, AEMeasurable (X n) P)
    (hNear : ∀ H : ℕ, ∀ δ > (0:ℝ),
      let A n := {p | ∃ t ≤ (H:ℝ≥0), δ < dist (X n p t) (Y n p t)}
      (∀ n, MeasurableSet (A n)) ∧ Tendsto (fun n => P (A n)) atTop (𝓝 0)) :
    TendstoInDistribution X atTop (fun p => SkorokhodSpace.ofContinuous (Z p) (Z p).continuous)
      (fun _ => P) Q := by
  have hZD := hY.continuous_comp continuous_ofContinuous_halfLine
  refine ⟨hX,hZD.aemeasurable_limit,?_⟩
  let μs (n : ℕ) : ProbabilityMeasure (SkorokhodSpace E) :=
    ⟨P.map (X n), Measure.isProbabilityMeasure_map (hX n)⟩
  let μ : ProbabilityMeasure (SkorokhodSpace E) :=
    ⟨Q.map _, Measure.isProbabilityMeasure_map hZD.aemeasurable_limit⟩
  change Tendsto μs atTop (𝓝 μ)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro F
  let YD n p := continuousToSkorokhod (Y n p)
  let ZD p := continuousToSkorokhod (Z p)
  have hYD (n : ℕ) : AEMeasurable (YD n) P := hZD.forall_aemeasurable n
  have hZi : AEMeasurable ZD Q := hZD.aemeasurable_limit
  have hF := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hZD.tendsto) F
  change Tendsto (fun n => ∫ z, F z ∂P.map (YD n)) atTop (𝓝 (∫ z, F z ∂Q.map ZD)) at hF
  change Tendsto (fun n => ∫ z, F z ∂P.map (X n)) atTop (𝓝 (∫ z, F z ∂Q.map ZD))
  simp_rw [integral_map (hYD _) F.continuous.measurable.aestronglyMeasurable] at hF
  simp_rw [integral_map (hX _) F.continuous.measurable.aestronglyMeasurable]
  have hD (n : ℕ) : Integrable (fun p => F (X n p) - F (YD n p)) P :=
    Integrable.of_bound
      ((F.continuous.measurable.comp_aemeasurable (hX n)).sub
        (F.continuous.measurable.comp_aemeasurable (hYD n))).aestronglyMeasurable
      (2*‖F‖) (Eventually.of_forall fun p => by
        have h := (norm_sub_le (F (X n p)) (F (YD n p))).trans
          (add_le_add (F.norm_coe_le_norm _) (F.norm_coe_le_norm _))
        simpa only [two_mul] using h)
  have hclose : Tendsto (fun n => ∫ p, (F (X n p) - F (YD n p)) ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C := 2*‖F‖+1
    let η := ENNReal.ofReal (ε/(8*C))
    have hC : 0 < C := by unfold C; positivity
    have hη : 0 < η := ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨K,hK,hprob⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hh η hη
    obtain ⟨H,δ,hδ,hcontrol⟩ := compact_uniform_test_control F hK (show 0 < ε/2 by positivity)
    let A n := {p | ∃ t ≤ (H:ℝ≥0), δ < dist (X n p t) (Y n p t)}
    let B n := (Y n) ⁻¹' Kᶜ
    have hB (n : ℕ) : NullMeasurableSet (B n) P :=
      (hK.isClosed.measurableSet.compl.preimage (hYm n)).nullMeasurableSet
    have hPB (n : ℕ) : P (B n) ≤ η := by
      rw [← Measure.map_apply_of_aemeasurable (hY.forall_aemeasurable n) hK.isClosed.measurableSet.compl]
      exact hprob _ (Set.mem_range_self n)
    have hA := hNear H δ hδ
    filter_upwards [hA.2.eventually_lt_const hη] with n hn
    rw [Real.dist_eq,sub_zero]
    have hu : (∫ p, |F (X n p) - F (YD n p)| ∂P) ≤ ε/2 + C * (P (A n ∪ B n)).toReal := by
      have hm (n : ℕ) : NullMeasurableSet (A n ∪ B n) P := (hA.1 n).nullMeasurableSet.union (hB n)
      let G := (A n ∪ B n).indicator (fun _ : Ω => C)
      have hi : Integrable G P := (integrable_const _).indicator₀ (hm n)
      calc
        _ ≤ ∫ p, ε/2 + G p ∂P := by
          apply integral_mono (hD n).abs ((integrable_const _).add hi)
          intro p
          change |F (X n p) - F (YD n p)| ≤ ε/2 + G p
          dsimp only [G]
          by_cases hb : p ∈ A n ∪ B n
          · rw [Set.indicator_of_mem hb]
            have h := (norm_sub_le (F (X n p)) (F (YD n p))).trans
              (add_le_add (F.norm_coe_le_norm _) (F.norm_coe_le_norm _))
            rw [Real.norm_eq_abs] at h
            dsimp only [C]
            linarith only [h,hε]
          · rw [Set.indicator_of_notMem hb,add_zero]
            have hk : Y n p ∈ K := by
              by_contra hb'
              exact hb (Or.inr hb')
            exact (hcontrol (Y n p) hk (X n p) fun t ht => le_of_not_gt
              (fun he => hb (Or.inl ⟨t,ht,he⟩))).le
        _ = _ := by
          rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul]
          rw [integral_indicator₀ (hm n), setIntegral_const]
          simp only [measureReal_def, smul_eq_mul, mul_comm (C : ℝ)]
    have hU : (P (A n ∪ B n)).toReal ≤ ε/(8*C)+ε/(8*C) := by
      have he := (measure_union_le (μ := P) (A n) (B n)).trans (add_le_add hn.le (hPB n))
      have hη' : 0 ≤ ε/(8*C) := by positivity
      rw [show η+η = ENNReal.ofReal (ε/(8*C)+ε/(8*C)) from (ENNReal.ofReal_add hη' hη').symm] at he
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal (by positivity))
    have hc' := mul_le_mul_of_nonneg_left hU hC.le
    have hval : C * (ε/(8*C) + ε/(8*C)) = ε/4 := by field_simp [hC.ne']; ring
    rw [hval] at hc'
    exact ((abs_integral_le_integral_abs).trans hu).trans_lt (by linarith only [hc',hε])
  have he := hclose.add hF
  rw [zero_add] at he
  refine he.congr fun n => ?_
  have hI (A : Ω → SkorokhodSpace E) (hA : AEMeasurable A P) : Integrable (fun p => F (A p)) P :=
    Integrable.of_bound (F.continuous.measurable.comp_aemeasurable hA).aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun _ => F.norm_coe_le_norm _)
  rw [integral_sub (hI _ (hX n)) (hI _ (hYD n)), sub_add_cancel]

end OrientedLines
