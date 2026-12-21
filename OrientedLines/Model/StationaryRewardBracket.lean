module

public import OrientedLines.Model.RewardQuadraticVariation

/-! # Predictable quadratic variation for stationary jump rewards -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal Topology

namespace OrientedLines

variable {dfix : ℕ}

/-- Conditional isometry for the actual compensated martingale: the conditional
expectation of its squared increment agrees with that of the squared jump sum. -/
theorem setIntegral_compensatedReward_sq_difference (ω : Environment dfix)
    (r : Lattice → Choice → ℝ)
    (hM : Martingale (compensatedReward ω r) walkHistoryFiltration (quenchedLaw ω 0))
    (hI : ∀ t,MemLp (compensatedReward ω r t) 2 (quenchedLaw ω 0))
    (hV : ∀ t,MemLp (rewardVariationBound ω r t) 2 (quenchedLaw ω 0))
    {s t : ℝ≥0} (hst : s≤t) {A : Set WalkSpace} (hA : MeasurableSet[walkHistoryFiltration s] A) :
    (∫ z in A, (compensatedReward ω r t z)^2 ∂quenchedLaw ω 0) -
      (∫ z in A, (compensatedReward ω r s z)^2 ∂quenchedLaw ω 0) =
    ∫ z in A, walkRewardSum (fun x c => (r x c)^2) t z -
      walkRewardSum (fun x c => (r x c)^2) s z ∂quenchedLaw ω 0 := by
  let M := compensatedReward ω r
  let μ := quenchedLaw ω 0
  let F (n : ℕ) (z : WalkSpace) := rewardPartitionSquares (fun u => M u z) s t n
  let G (z : WalkSpace) := walkRewardSum (fun x c => (r x c)^2) t z -
    walkRewardSum (fun x c => (r x c)^2) s z
  have hMm (u : ℝ≥0) : Measurable (M u) :=
    ((hM.stronglyAdapted u).mono (walkHistoryFiltration.le u)).measurable
  have hFm (n : ℕ) : Measurable (F n) := by
    unfold F rewardPartitionSquares
    exact Finset.measurable_sum _ fun k _ =>
      ((hMm (rewardPartitionTime s t n (k+1))).sub (hMm (rewardPartitionTime s t n k))).pow_const 2
  have hbound (n : ℕ) (z : WalkSpace) : ‖F n z‖≤(rewardVariationBound ω r t z)^2 := by
    have hnon : 0≤F n z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg hnon]
    exact rewardPartitionSquares_compensated_le ω r s t hst n z
  have hD : Tendsto (fun n => ∫ z in A,F n z ∂μ) atTop (𝓝 (∫ z in A,G z ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun z => (rewardVariationBound ω r t z)^2)
      (fun n => (hFm n).aestronglyMeasurable) (hV t).integrable_sq.integrableOn
      (fun n => Eventually.of_forall (hbound n))
      (Eventually.of_forall fun z => tendsto_rewardPartitionSquares_compensated ω r s t hst z)
  have he (n : ℕ) : (∫ z in A,F n z ∂μ) =
      (∫ z in A,(M t z)^2 ∂μ)-(∫ z in A,(M s z)^2 ∂μ) :=
    setIntegral_martingale_partitionSquares hM hI hst hA n
  have hC : Tendsto (fun n => ∫ z in A,F n z ∂μ) atTop
      (𝓝 ((∫ z in A,(M t z)^2 ∂μ)-(∫ z in A,(M s z)^2 ∂μ))) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).symm)
  exact tendsto_nhds_unique hC hD

/-- Predictable quadratic variation of the compensated reward. The increasing
integrated rate of squared rewards, subtracted from the square of the
martingale, is itself a martingale. -/
theorem martingale_compensatedReward_sq_sub_rate (ω : Environment dfix)
    (r : Lattice → Choice → ℝ)
    (hM : Martingale (compensatedReward ω r) walkHistoryFiltration (quenchedLaw ω 0))
    (hI : ∀ t,MemLp (compensatedReward ω r t) 2 (quenchedLaw ω 0))
    (hV : ∀ t,MemLp (rewardVariationBound ω r t) 2 (quenchedLaw ω 0))
    (hH : ∀ t,Integrable (walkOccupation (rewardRate ω (fun x c => (r x c)^2)) t) (quenchedLaw ω 0)) :
    Martingale (fun (t : ℝ≥0) (z : WalkSpace) => (compensatedReward ω r t z)^2 -
      walkOccupation (rewardRate ω (fun x c => (r x c)^2)) t z)
      walkHistoryFiltration (quenchedLaw ω 0) := by
  let μ := quenchedLaw ω 0
  let M := compensatedReward ω r
  let H := walkOccupation (rewardRate ω (fun x c => (r x c)^2))
  let K (t : ℝ≥0) (z : WalkSpace) := (M t z)^2-H t z
  have hm : StronglyAdapted walkHistoryFiltration K := fun t =>
    (((hM.stronglyAdapted t).measurable.pow_const 2).sub
      (measurable_history_occupation _ t)).stronglyMeasurable
  have hi (t : ℝ≥0) : Integrable (K t) μ := (hI t).integrable_sq.sub (hH t)
  refine ⟨hm,fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq
    (walkHistoryFiltration.le s) (hi t) (fun _ _ _ => (hi s).integrableOn)
    (fun A hA _ => ?_) (hm s).aestronglyMeasurable).symm⟩
  have h := setIntegral_compensatedReward_sq_difference ω r hM hI hV hst hA
  have he := lintegral_reward_increment_eq ω (fun x c => (r x c)^2)
    (fun _ _ => sq_nonneg _) hst hA
  let J := walkRewardSum (fun x c => (r x c)^2)
  have hJ (u : ℝ≥0) : Integrable (J u) μ :=
    integrable_walkRewardSum_nonneg ω _ (fun _ _ => sq_nonneg _) u (hH u)
  have hnJ : 0≤ᵐ[μ.restrict A] J t-J s := Eventually.of_forall fun z =>
    sub_nonneg.mpr (walkRewardSum_mono _ (fun _ _ => sq_nonneg _) hst z)
  have hnH : 0≤ᵐ[μ.restrict A] H t-H s := Eventually.of_forall fun z =>
    sub_nonneg.mpr (walkOccupation_mono _ (rewardRate_nonneg ω _ (fun _ _ => sq_nonneg _)) hst z)
  have hcomp : (∫ z in A,J t z-J s z ∂μ) = ∫ z in A,H t z-H s z ∂μ := by
    change (∫ z in A,(J t-J s) z ∂μ) = ∫ z in A,(H t-H s) z ∂μ
    rw [integral_eq_lintegral_of_nonneg_ae hnJ ((hJ t).sub (hJ s)).integrableOn.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hnH ((hH t).sub (hH s)).integrableOn.aestronglyMeasurable]
    exact congrArg ENNReal.toReal he
  change (∫ z in A,(M t z)^2 ∂μ)-(∫ z in A,(M s z)^2 ∂μ) =
    ∫ z in A,J t z-J s z ∂μ at h
  rw [hcomp,integral_sub (hH t).integrableOn (hH s).integrableOn] at h
  change (∫ z in A,(M s z)^2-H s z ∂μ) = ∫ z in A,(M t z)^2-H t z ∂μ
  rw [integral_sub (hI s).integrable_sq.integrableOn (hH s).integrableOn,
    integral_sub (hI t).integrable_sq.integrableOn (hH t).integrableOn]
  linarith

/-- The integrated square rate is the bracket of every square-integrable
stationary reward, under the actual quenched law for almost every environment. -/
theorem ae_martingale_stationaryReward_sq_sub_rate (r : Environment dfix → Choice → ℝ)
    (hm : ∀ c,Measurable (fun ω => r ω c))
    (hI : ∀ c,MemLp (fun ω => r ω c) 2 (environmentLaw dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix,
      Martingale (fun (t : ℝ≥0) (z : WalkSpace) =>
        (compensatedReward ω (fun x c => r (translate x ω) c) t z)^2 -
          walkOccupation (rewardRate ω (fun x c => (r (translate x ω) c)^2)) t z)
        walkHistoryFiltration (quenchedLaw ω 0) := by
  have hM := ae_martingale_stationaryReward_square r hm hI
  have hV := ae_memLp_rewardSum_occupation (fun ω c => |r ω c|)
    (fun c => (hm c).abs) (fun c => (hI c).abs)
  have hH := ae_integrable_stationary_rate_of_integrable (fun ω c => (r ω c)^2)
    (fun _ _ => sq_nonneg _) (fun c => (hm c).pow_const 2) (fun c => (hI c).integrable_sq)
  filter_upwards [hM,hV,hH] with ω hM' hV' hH'
  apply martingale_compensatedReward_sq_sub_rate ω _ hM'.1 hM'.2.1 _ hH'
  intro t
  exact (hV' t).1.add (hV' t).2


theorem continuous_walkOccupation (f : Lattice → ℝ) (z : WalkSpace) :
    Continuous (fun t : ℝ≥0 => walkOccupation f t z) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨C,hC,hLip⟩ := exists_walkOccupation_lipschitz f (t+1) z
  apply Metric.continuousAt_iff.2
  intro ε hε
  let δ := min 1 (ε/(C+1))
  have hδ : 0<δ := lt_min (by norm_num) (div_pos hε (by linarith))
  refine ⟨δ,hδ,?_⟩
  intro u hu
  rw [NNReal.dist_eq] at hu
  have huT : u≤t+1 := by
    have h := hu.trans_le (min_le_left _ _)
    exact_mod_cast (show (u:ℝ)≤(t:ℝ)+1 by linarith [le_abs_self ((u:ℝ)-t)])
  have htT : t≤t+1 := by simp
  rw [Real.dist_eq]
  have hbound : |walkOccupation f u z-walkOccupation f t z| ≤ C*|(u:ℝ)-t| := by
    rcases le_total t u with htu|hut
    · rw [abs_of_nonneg (sub_nonneg.mpr (show (t:ℝ)≤u from htu))]
      exact hLip t u htu huT
    · rw [abs_sub_comm (walkOccupation f u z),abs_of_nonpos (sub_nonpos.mpr (show (u:ℝ)≤t from hut))]
      convert hLip u t hut htT using 1; ring
  refine hbound.trans_lt ?_
  have h' := hu.trans_le (min_le_right _ _)
  have h'' := (lt_div_iff₀ (show 0<C+1 by linarith)).1 h'
  nlinarith [abs_nonneg ((u:ℝ)-t)]

/-- Continuous, nonnegative and nondecreasing adapted processes starting
from zero are predictable. We use the supremum of their values at rational
times strictly before the observation time. -/
theorem stronglyPredictable_monotone_continuous {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (H : ℝ≥0 → Ω → ℝ)
    (hm : StronglyAdapted ℱ H)
    (h0 : ∀ z,H 0 z=0) (hmono : ∀ z,Monotone (fun t => H t z))
    (hc : ∀ z,Continuous (fun t => H t z)) :
    IsStronglyPredictable ℱ H := by
  let F (q : ℚ) (p : ℝ≥0 × Ω) : ℝ≥0∞ :=
    if (q:ℝ).toNNReal < p.1 then ENNReal.ofReal (H (q:ℝ).toNNReal p.2) else 0
  have hF (q : ℚ) : Measurable[ℱ.predictable] (F q) := by
    intro U hU
    let a := (q:ℝ).toNNReal
    let B := (fun z => ENNReal.ofReal (H a z)) ⁻¹' U
    have hB : MeasurableSet[ℱ a] B :=
      (ENNReal.measurable_ofReal.comp (hm a).measurable) hU
    have hP : MeasurableSet[ℱ.predictable] (Ioi a ×ˢ B) :=
      measurableSet_predictable_Ioi_prod hB
    have hA : MeasurableSet[ℱ.predictable] (Ioi a ×ˢ (univ:Set Ω)) :=
      measurableSet_predictable_Ioi_prod (𝓕:=ℱ) MeasurableSet.univ
    by_cases hz : (0:ℝ≥0∞)∈U
    · have he : (F q) ⁻¹' U = (Ioi a ×ˢ B) ∪ (Ioi a ×ˢ (univ:Set Ω))ᶜ := by
        ext p
        by_cases hp : a<p.1 <;> simp [F,a,B,hz,hp]
      rw [he]
      exact hP.union hA.compl
    · have he : (F q) ⁻¹' U = Ioi a ×ˢ B := by
        ext p
        by_cases hp : a<p.1 <;> simp [F,a,B,hz,hp]
      rw [he]
      exact hP
  have hnon (t : ℝ≥0) (z : Ω) : 0≤H t z := by
    rw [← h0 z]
    exact hmono z bot_le
  have he (p : ℝ≥0 × Ω) : (⨆ q : ℚ,F q p) = ENNReal.ofReal (H p.1 p.2) := by
    have hle : (⨆ q : ℚ,F q p) ≤ ENNReal.ofReal (H p.1 p.2) := by
      apply iSup_le
      intro q
      dsimp only [F]
      split
      · rename_i hq
        exact ENNReal.ofReal_le_ofReal (hmono p.2 hq.le)
      · exact bot_le
    refine le_antisymm hle ?_
    by_contra! hlt
    have hfin : (⨆ q : ℚ,F q p) ≠ ⊤ := (hle.trans_lt ENNReal.ofReal_lt_top).ne
    let L := (⨆ q : ℚ,F q p).toReal
    have hLt : L<H p.1 p.2 := by
      have hh := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 hlt
      simpa only [L,ENNReal.toReal_ofReal (hnon p.1 p.2)] using hh
    have ht : 0<p.1 := by
      by_contra! hn
      have heq : p.1=0 := le_antisymm hn bot_le
      rw [heq,h0] at hLt
      exact (not_lt_of_ge ENNReal.toReal_nonneg) hLt
    have hε : 0<H p.1 p.2-L := sub_pos.mpr hLt
    obtain ⟨δ,hδ,hδ'⟩ := (Metric.continuousAt_iff.1 (hc p.2).continuousAt) _ hε
    have hbt : max 0 ((p.1:ℝ)-δ) < (p.1:ℝ) :=
      max_lt (by exact_mod_cast ht) (sub_lt_self _ hδ)
    obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hbt
    have hq0 : 0≤(q:ℝ) := le_of_lt ((le_max_left _ _).trans_lt hq₁)
    let a := (q:ℝ).toNNReal
    have ha : (a:ℝ)=(q:ℝ) := Real.coe_toNNReal _ hq0
    have hat : a<p.1 := by exact_mod_cast ha ▸ hq₂
    have had : dist a p.1<δ := by
      rw [NNReal.dist_eq,ha,abs_of_nonpos (sub_nonpos.mpr hq₂.le)]
      have hh := (le_max_right _ _).trans_lt hq₁
      linarith
    have hd := hδ' had
    rw [Real.dist_eq] at hd
    have hqL : L < H a p.2 := by
      linarith [neg_abs_le (H a p.2-H p.1 p.2)]
    have hh := le_iSup (fun q : ℚ => F q p) q
    have hh' : ENNReal.ofReal (H a p.2)≤⨆ q : ℚ,F q p := by
      simpa only [F,if_pos hat,a] using hh
    exact (not_le_of_gt hqL) ((ENNReal.ofReal_le_iff_le_toReal hfin).1 hh')
  have hMeas : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω => H p.1 p.2) := by
    have hsup : Measurable[ℱ.predictable] (fun p => ⨆ q : ℚ,F q p) := Measurable.iSup hF
    have h := ENNReal.measurable_toReal.comp hsup
    convert h using 1
    funext p
    change H p.1 p.2 = (⨆ q : ℚ,F q p).toReal
    rw [he,ENNReal.toReal_ofReal (hnon p.1 p.2)]
  exact hMeas.stronglyMeasurable

theorem stronglyPredictable_walkOccupation (f : Lattice → ℝ) (hf : ∀ x,0≤f x) :
    IsStronglyPredictable walkHistoryFiltration (walkOccupation f) :=
  stronglyPredictable_monotone_continuous _ _
    (fun t => (measurable_history_occupation f t).stronglyMeasurable)
    (walkOccupation_zero f) (fun z _ _ hst => walkOccupation_mono f hf hst z)
    (continuous_walkOccupation f)


/-- Predictability of the integrated square rate, for every environment. -/
theorem stronglyPredictable_rewardBracket (ω : Environment dfix) (r : Lattice → Choice → ℝ) :
    IsStronglyPredictable walkHistoryFiltration
      (walkOccupation (rewardRate ω (fun x c => (r x c)^2))) :=
  stronglyPredictable_walkOccupation _ (rewardRate_nonneg ω _ (fun _ _ => sq_nonneg _))

theorem monotone_rewardBracket (ω : Environment dfix) (r : Lattice → Choice → ℝ) (z : WalkSpace) :
    Monotone (fun t => walkOccupation (rewardRate ω (fun x c => (r x c)^2)) t z) :=
  fun _ _ h => walkOccupation_mono _ (rewardRate_nonneg ω _ (fun _ _ => sq_nonneg _)) h z

/-- Predictable quadratic variation of the corrected walk in a scalar
projection, as in (martbr). The square minus the integrated quadratic rate
is a martingale under the original quenched law. -/
theorem ae_projectedCorrected_bracket (p : Axis → ℝ) (u : Environment dfix → ℝ)
    (hu : Measurable u) (hI : MemLp u 2 (environmentLaw dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix,
      let r := fun x c => projectedCorrectedReward p u (translate x ω) c
      let Q := walkOccupation (rewardRate ω (fun x c => (r x c)^2))
      Martingale (compensatedReward ω r) walkHistoryFiltration (quenchedLaw ω 0) ∧
      (∀ t,MemLp (compensatedReward ω r t) 2 (quenchedLaw ω 0)) ∧
      IsStronglyPredictable walkHistoryFiltration Q ∧
      (∀ z,Q 0 z=0 ∧ Monotone (fun t => Q t z) ∧ Continuous (fun t => Q t z)) ∧
      Martingale (fun t z => (compensatedReward ω r t z)^2-Q t z)
        walkHistoryFiltration (quenchedLaw ω 0) := by
  have h₁ := ae_martingale_projectedCorrected_square p u hu hI
  have h₂ := ae_martingale_stationaryReward_sq_sub_rate (projectedCorrectedReward p u)
    (measurable_projectedCorrectedReward p u hu) (memLp_projectedCorrectedReward p u hI)
  filter_upwards [h₁,h₂] with ω hM hQ
  dsimp only
  exact ⟨hM.1,hM.2.1,stronglyPredictable_rewardBracket ω _,
    fun z => ⟨walkOccupation_zero _ z,monotone_rewardBracket ω _ z,continuous_walkOccupation _ z⟩,hQ⟩

/-- The original current martingale has the predictable quadratic variation
given by the integral of the squared current rewards against the jump rates. -/
theorem ae_currentReward_bracket (V : Axis → Environment dfix → ℝ)
    (hV : ∀ i,Measurable (V i)) (hI : ∀ i,MemLp (V i) 2 (environmentLaw dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix,
      let r := currentReward (fun i x => V i (translate x ω))
      let Q := walkOccupation (rewardRate ω (fun x c => (r x c)^2))
      Martingale (compensatedReward ω r) walkHistoryFiltration (quenchedLaw ω 0) ∧
      (∀ t,MemLp (compensatedReward ω r t) 2 (quenchedLaw ω 0)) ∧
      IsStronglyPredictable walkHistoryFiltration Q ∧
      (∀ z,Q 0 z=0 ∧ Monotone (fun t => Q t z) ∧ Continuous (fun t => Q t z)) ∧
      Martingale (fun t z => (compensatedReward ω r t z)^2-Q t z)
        walkHistoryFiltration (quenchedLaw ω 0) := by
  have h₁ := ae_martingale_currentReward_square V hV hI
  have h₂ := ae_martingale_stationaryReward_sq_sub_rate (stationaryCurrentReward V)
    (measurable_stationaryCurrentReward V hV) (memLp_stationaryCurrentReward V hI)
  simp only [stationaryCurrentReward_translate] at h₂
  filter_upwards [h₁,h₂] with ω hM hQ
  dsimp only
  exact ⟨hM.1,hM.2.1,stronglyPredictable_rewardBracket ω _,
    fun z => ⟨walkOccupation_zero _ z,monotone_rewardBracket ω _ z,continuous_walkOccupation _ z⟩,hQ⟩

end OrientedLines
