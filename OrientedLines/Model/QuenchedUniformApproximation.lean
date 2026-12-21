module
public import OrientedLines.Model.MixedWalkApproximation
public import OrientedLines.Model.ClockUniformEvents

/-! # Compact-time approximation in quenched probability -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Finset WithLp
open scoped ENNReal NNReal Topology OrientedLines
namespace OrientedLines
open Discrete Analysis
variable {dfix : ℕ}

theorem measurableSet_dyadicMixedWalk_error (hd : dfix=2∨dfix=3) (A n : ℕ)
    (ω : Environment dfix) (θ : DyadicShiftFamily) (H : ℕ) (δ : ℝ) :
    MeasurableSet {z : WalkSpace | ∃ t≤(H:ℝ≥0),δ<dist (dyadicMixedWalk dfix n z t)
      (dyadicSmoothMartingale hd A n ω θ z t)} := by
  let a := spatialScale dfix (1/iterationPower dfix) ((2:ℝ)^n)
  let Y := dyadicSmoothMartingale hd A n ω θ
  have hYm := measurable_dyadicSmoothMartingale hd A n ω θ
  have hh := measurableSet_clock_uniform_test ((2:ℝ)^n) (by positivity) (H:ℝ) δ
    (fun p k t=>dist (rescale a (walkState 0 p.2 k)) (Y p t.toNNReal))
    (fun k t=>((measurable_of_countable (rescale a)).comp ((measurable_walkState 0 k).comp measurable_snd)).dist
      ((continuous_eval_const _).measurable.comp hYm))
    (fun p k=>continuous_const.dist ((Y p).continuous.comp continuous_real_toNNReal))
  convert hh using 1
  ext z
  change (∃ t≤(H:ℝ≥0),δ<dist (rescale a (continuousPath 0 z ((((2:ℝ)^n).toNNReal:ℝ)*(t:ℝ)))) (Y z t)) ↔ _
  have he : (((2:ℝ)^n).toNNReal:ℝ)=(2:ℝ)^n := Real.coe_toNNReal _ (by positivity)
  rw [he]
  constructor
  · rintro ⟨t,ht,hd⟩
    refine ⟨t,⟨NNReal.coe_nonneg _,by exact_mod_cast ht⟩,?_⟩
    rwa [Real.toNNReal_coe]
  · rintro ⟨t,ht,hd⟩
    refine ⟨⟨t,ht.1⟩,by exact_mod_cast ht.2,?_⟩
    rw [show t.toNNReal=(⟨t,ht.1⟩:ℝ≥0) from NNReal.eq (Real.coe_toNNReal _ ht.1)] at hd
    exact hd

theorem dyadicSmoothMartingale_coordinate_error (hd : dfix=2∨dfix=3) (A n : ℕ)
    (ω : Environment dfix) (θ : DyadicShiftFamily) (m : ℝ≥0)
    (z : WalkSpace) (hg : GoodGaps z.1) {ε : ℝ} (he : 0<ε)
    (hj : dyadicJumpFourth hd A n m ω θ z < ENNReal.ofReal (ε^4)) (t : ℝ≥0) (ht : t≤m) (i : Axis) :
    |dyadicMixedMartingale hd A n ω θ i (((2:ℝ)^n).toNNReal*t) z-
      dyadicSmoothMartingale hd A n ω θ z t i|≤ε := by
  let f := fun i=>dyadicMixedMartingale hd A n ω θ i (((2:ℝ)^n).toNNReal*t) z-
      dyadicSmoothMartingale hd A n ω θ z t i
  have h := (dyadicSmoothMartingale_error_four_le hd A n m ω θ z hg t ht).trans_lt hj
  have h' : (∑ i : Axis,(f i)^2)^2<ε^4 :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 h
  have hs : f i^2≤∑ j : Axis,f j^2 := Finset.single_le_sum (fun _ _=>sq_nonneg _) (mem_univ i)
  have hs' := pow_le_pow_left₀ (sq_nonneg (f i)) hs 2
  change |f i|≤ε
  by_contra! hbad
  have hh := pow_lt_pow_left₀ hbad he.le (by decide : (4:ℕ)≠0)
  rw [←sq_abs (f i)] at hs'
  have heq : (|f i|^2)^2=|f i|^4 := by ring
  rw [heq] at hs'
  exact (not_lt_of_ge (hs'.trans h'.le)) hh

theorem euclidean_dist_le_three {x y : EuclideanSpace ℝ Axis} {c : ℝ} (hc : 0≤c)
    (h : ∀ i : Axis,|x i-y i|≤c) : dist x y≤3*c := by
  rw [dist_eq_norm,EuclideanSpace.norm_eq]
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity,?_⟩
  have hs (i : Axis) : ‖(x-y) i‖^2≤c^2 := by
    change |x i-y i|^2≤c^2
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  calc
    _≤∑ _ : Axis,c^2 := Finset.sum_le_sum fun i _=>hs i
    _≤_ := by simp [Axis];nlinarith

theorem compact_halfLine_bound (K : Set C(ℝ≥0,EuclideanSpace ℝ Axis)) (hK : IsCompact K)
    (H : ℕ) : ∃ B : ℝ,∀ f∈K,∀ t≤(H:ℝ≥0),∀ i,|f t i|≤B := by
  have hC : IsCompact ((fun p : C(ℝ≥0,EuclideanSpace ℝ Axis)×ℝ≥0=>‖p.1 p.2‖) '' (K×ˢ Icc 0 (H:ℝ≥0))) :=
    (hK.prod isCompact_Icc).image (continuous_eval.norm)
  obtain ⟨B,hB⟩ := hC.bddAbove
  refine ⟨B,fun f hf t ht i=>?_⟩
  exact (PiLp.norm_apply_le (f t) i).trans (hB ⟨(f,t),⟨hf,zero_le,ht⟩,rfl⟩)

theorem eventually_dyadic_scale_bounds (hd : dfix=2∨dfix=3) :
    ∀ᶠ n : ℕ in atTop,
      0<Real.sqrt ((2:ℝ)^n*(Real.log ((2:ℝ)^n))^(1/iterationPower dfix)) ∧
      Real.sqrt ((2:ℝ)^n)≤Real.sqrt ((2:ℝ)^n*(Real.log ((2:ℝ)^n))^(1/iterationPower dfix)) := by
  have ht := (Real.tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))).eventually_ge_atTop 1
  filter_upwards [ht] with n hn
  have h : 1≤(Real.log ((2:ℝ)^n))^(1/iterationPower dfix) :=
    Real.one_le_rpow hn (by rcases hd with rfl|rfl <;> norm_num [iterationPower])
  exact ⟨Real.sqrt_pos.2 (mul_pos (by positivity) (zero_lt_one.trans_le h)),
    Real.sqrt_le_sqrt (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h (show 0≤(2:ℝ)^n by positivity))⟩

theorem tendsto_quenched_dyadic_approximation (hd : dfix=2∨dfix=3) (A : ℕ)
    (ω : Environment dfix) (θ : DyadicShiftFamily)
    (hDr : ∀ (H : ℕ) (ε : ℚ), 0<ε → ∀ i,
      Tendsto (fun n=>(quenchedLaw ω 0) (dyadicDriftEvent hd A n ω θ i (H+1:ℕ) ε)) atTop (𝓝 0))
    (hSp : ∀ (L : ℕ) (ε : ℚ), 0<ε → ∀ i,
      ∀ᶠ n in atTop,¬dyadicSpatialEvent hd A n ω θ i (L+1:ℕ) ε)
    (hJ : ∀ H : ℕ,Tendsto (fun n=>∫⁻ z,dyadicJumpFourth hd A n (H+1:ℕ) ω θ z ∂quenchedLaw ω 0) atTop (𝓝 0))
    (hT : IsTightMeasureSet (Set.range fun n=>(quenchedLaw ω 0).map (dyadicSmoothMartingale hd A n ω θ))) :
    ∀ H : ℕ,∀ δ>0,Tendsto (fun n=>(quenchedLaw ω 0)
      {z | ∃ t≤(H:ℝ≥0),δ<dist (dyadicMixedWalk dfix n z t) (dyadicSmoothMartingale hd A n ω θ z t)}) atTop (𝓝 0) := by
  intro H δ hδ
  obtain ⟨ε,he₀,he₁⟩ := exists_rat_btwn (show (0:ℝ)<δ/12 by positivity)
  have he : 0<ε := by exact_mod_cast he₀
  let P := quenchedLaw ω 0
  let Y := fun n=>dyadicSmoothMartingale hd A n ω θ
  let J := fun n=>dyadicJumpFourth hd A n (H+1:ℕ) ω θ
  let E n := ⋃ i : Axis,dyadicDriftEvent hd A n ω θ i (H+1:ℕ) ε
  let F n := {z | ENNReal.ofReal ((ε:ℝ)^4)≤J n z}
  have hE : Tendsto (fun n=>P (E n)) atTop (𝓝 0) := by
    have h := tendsto_finset_sum Finset.univ fun i _=>hDr H ε he i
    simp only [Finset.sum_const_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _=>zero_le) (fun n=>measure_iUnion_fintype_le P _)
  have hF : Tendsto (fun n=>P (F n)) atTop (𝓝 0) := by
    have hp : ENNReal.ofReal ((ε:ℝ)^4)≠0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have h := ENNReal.Tendsto.div_const (hJ H) (Or.inr hp)
    simp only [ENNReal.zero_div] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _=>zero_le) (fun n=>meas_ge_le_lintegral_div
      (measurable_dyadicJumpFourth hd A n (H+1:ℕ) ω θ).aemeasurable hp ENNReal.ofReal_ne_top)
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun n=>hb.trans_le zero_le
  · intro b hb
    by_cases htop : b=∞
    · subst b
      exact Eventually.of_forall fun n=>measure_lt_top _ _
    let η := ENNReal.ofReal (b.toReal/4)
    have hbR := ENNReal.toReal_pos hb.ne' htop
    have hη : 0<η := ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨K,hK,hKprob⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hT η hη
    obtain ⟨B,hB⟩ := compact_halfLine_bound K hK (H+1)
    obtain ⟨L,hL⟩ := exists_nat_gt (max 0 B + 4*(ε:ℝ))
    have hL' : 0≤(L+1:ℕ) - 3*(ε:ℝ) := by
      push_cast
      linarith [le_max_left (0:ℝ) B]
    have hSp' : ∀ᶠ n in atTop,∀ i,¬dyadicSpatialEvent hd A n ω θ i (L+1:ℕ) ε :=
      eventually_all.2 fun i=>hSp L ε he i
    filter_upwards [hE.eventually_lt_const hη,hF.eventually_lt_const hη,hSp',eventually_dyadic_scale_bounds hd] with n hnE hnF hnSp hnScale
    let G := (Y n) ⁻¹' Kᶜ
    have hG : P G≤η := by
      rw [←Measure.map_apply (measurable_dyadicSmoothMartingale hd A n ω θ) hK.isClosed.measurableSet.compl]
      exact hKprob _ ⟨n,rfl⟩
    have hsub : P {z | ∃ t≤(H:ℝ≥0),δ<dist (dyadicMixedWalk dfix n z t) (Y n z t)}≤P ((E n∪F n)∪G) := by
      apply measure_mono_ae
      filter_upwards [ae_goodGaps_quenchedLaw ω 0] with z hg
      intro hz
      by_contra! hbad
      have hnotE : z∉E n := fun h=>hbad (Or.inl (Or.inl h))
      have hnotF : z∉F n := fun h=>hbad (Or.inl (Or.inr h))
      have hnotG : z∉G := fun h=>hbad (Or.inr h)
      have hk : Y n z∈K := by simpa [G] using hnotG
      have hj : J n z<ENNReal.ofReal ((ε:ℝ)^4) := lt_of_not_ge hnotF
      have hnear (i : Axis) (t : ℝ≥0) (ht : t≤(H+1:ℕ)) :=
        dyadicSmoothMartingale_coordinate_error hd A n ω θ _ z hg he₀ hj t ht i
      have hm (i : Axis) (t : ℝ≥0) (ht : t≤(H+1:ℕ)) : |dyadicMixedMartingale hd A n ω θ i (((2:ℝ)^n).toNNReal*t) z|≤(L+1:ℕ)-3*(ε:ℝ) := by
        have hh := hnear i t ht
        have hy := hB (Y n z) hk t ht i
        have h := abs_add_le (dyadicMixedMartingale hd A n ω θ i (((2:ℝ)^n).toNNReal*t) z-Y n z t i) (Y n z t i)
        rw [sub_add_cancel] at h
        push_cast
        linarith only [h,hh,hy,hL,le_max_right (0:ℝ) B]
      obtain ⟨t,ht,hdist⟩ := hz
      have ht' : t≤(H+1:ℕ) := ht.trans (by exact_mod_cast Nat.le_succ H)
      have herr := dyadicMixedWalk_error_le hd A n ω θ z (H+1:ℕ) (L+1:ℕ) ε
        (by positivity) he₀.le hnScale.1 hnScale.2 hnSp
        (fun i hi=>hnotE (mem_iUnion.2 ⟨i,hi⟩)) hm hL' 
      have hc (i : Axis) : |dyadicMixedWalk dfix n z t i-Y n z t i|≤4*(ε:ℝ) := by
        have h := abs_add_le (dyadicMixedWalk dfix n z t i-dyadicMixedMartingale hd A n ω θ i (((2:ℝ)^n).toNNReal*t) z)
          (dyadicMixedMartingale hd A n ω θ i (((2:ℝ)^n).toNNReal*t) z-Y n z t i)
        rw [sub_add_sub_cancel] at h
        linarith only [h,herr i t ht',hnear i t ht']
      have h := euclidean_dist_le_three (by positivity : 0≤4*(ε:ℝ)) hc
      linarith
    refine (hsub.trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))).trans_lt ?_
    have hsum : η+η+η<b := by
      dsimp [η]
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
      calc
        _ < ENNReal.ofReal b.toReal := (ENNReal.ofReal_lt_ofReal_iff hbR).2 (by linarith)
        _ = b := ENNReal.ofReal_toReal htop
    exact (add_le_add (add_le_add hnE.le hnF.le) hG).trans_lt hsum

end OrientedLines
