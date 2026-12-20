module

public import OrientedLines.Model.ContinuousMartingale
public import OrientedLines.Model.ExponentialClock

/-! # Compensation of the exponential clock

We resample a single holding time while retaining the observed history,
integrate its exponential survival probability, and sum over all holding
intervals. This proves that the count minus three times the elapsed time
is a martingale under the original quenched walk law. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace OrientedLines

private local instance : IsProbabilityMeasure (expMeasure (3 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

theorem measurable_replaceGap (n : ℕ) :
    Measurable (fun p : ClockSpace × ℝ => Function.update p.1 n p.2) :=
  measurable_update'

theorem map_replaceGap (n : ℕ) :
    (gapLaw.prod (expMeasure 3)).map (fun p : ClockSpace × ℝ => Function.update p.1 n p.2) = gapLaw := by
  classical
  unfold gapLaw
  apply Measure.eq_infinitePi
  intro S A hA
  let B := if n∈S then A n else Set.univ
  have hB : MeasurableSet B := by
    dsimp [B]
    split
    · exact hA n
    · exact MeasurableSet.univ
  have he : (fun p : ClockSpace × ℝ => Function.update p.1 n p.2) ⁻¹' Set.pi S A =
      Set.pi (S.erase n) A ×ˢ B := by
    ext p
    simp only [Set.mem_preimage,Set.mem_pi,Finset.mem_coe,Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun k hk => ?_,?_⟩
      · simpa [Function.update_of_ne (Finset.mem_erase.mp hk).1] using h k (Finset.mem_of_mem_erase hk)
      · by_cases hn : n∈S
        · simpa [B,hn] using h n hn
        · simp [B,hn]
    · rintro ⟨h,hb⟩ k hk
      by_cases hkn : k=n
      · subst k
        simpa [B,hk,Function.update_self] using hb
      · simpa [Function.update_of_ne hkn] using h k (Finset.mem_erase.mpr ⟨hkn,hk⟩)
  rw [Measure.map_apply (measurable_replaceGap n)
    (MeasurableSet.pi S.countable_toSet fun k _ => hA k),he,Measure.prod_prod,
    Measure.infinitePi_pi _ (fun k _ => hA k)]
  by_cases hn : n∈S
  · rw [show B=A n from if_pos hn, mul_comm]
    exact Finset.mul_prod_erase S (fun i => expMeasure 3 (A i)) hn
  · simp [B,hn]

/-- The beginning of the nth holding interval. -/
def gapStart (g : ClockSpace) (n : ℕ) : ℝ := ∑ k∈Finset.range n, g k

@[simp] theorem gapStart_zero (g : ClockSpace) : gapStart g 0=0 := by simp [gapStart]
theorem gapStart_succ (g : ClockSpace) (n : ℕ) : gapStart g (n+1)=gapStart g n+g n := by
  simp [gapStart,Finset.sum_range_succ]
theorem gapStart_succ_eq_arrivalTime (g : ClockSpace) (n : ℕ) : gapStart g (n+1)=arrivalTime g n := rfl

theorem measurable_gapStart (n : ℕ) : Measurable (fun g : ClockSpace => gapStart g n) :=
  Finset.measurable_sum _ fun k _ => measurable_pi_apply k

theorem gapStart_replaceGap_le (g : ClockSpace) (n k : ℕ) (h : k≤n) (x : ℝ) :
    gapStart (Function.update g n x) k=gapStart g k := by
  unfold gapStart
  refine Finset.sum_congr rfl fun j hj => Function.update_of_ne (by
    have hj' := Finset.mem_range.mp hj
    omega) _ _

theorem gapStart_replaceGap_gt (g : ClockSpace) (n k : ℕ) (h : n<k) (x : ℝ) :
    gapStart (Function.update g n x) k=gapStart g k + x-g n := by
  unfold gapStart
  have hn : n∈Finset.range k := Finset.mem_range.mpr h
  rw [← Finset.sum_erase_add _ _ hn,← Finset.sum_erase_add (Finset.range k) g hn]
  simp only [Function.update_self]
  have he : ∑ j ∈ (Finset.range k).erase n, Function.update g n x j =
      ∑ j ∈ (Finset.range k).erase n,g j := by
    refine Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  rw [he]
  ring

theorem goodGaps_replaceGap (g : ClockSpace) (hg : GoodGaps g) (n : ℕ) {x : ℝ} (hx : 0<x) :
    GoodGaps (Function.update g n x) := by
  constructor
  · intro k
    by_cases hkn : k=n
    · simp [hkn,hx]
    · rw [Function.update_of_ne hkn]
      exact hg.positive k
  · intro t
    obtain ⟨k,hk⟩ := hg.unbounded (t+g n-x)
    let l := max k n
    have hkl : k≤l := le_max_left _ _
    have hn : n<l+1 := Nat.lt_succ_of_le (le_max_right _ _)
    refine ⟨l,?_⟩
    rw [← gapStart_succ_eq_arrivalTime,gapStart_replaceGap_gt g n (l+1) hn,
      gapStart_succ_eq_arrivalTime]
    have hl := (goodJumpClock g hg).strictMono.monotone hkl
    change arrivalTime g k≤arrivalTime g l at hl
    linarith

theorem count_replaceGap_eq_before (g : ClockSpace) (hg : GoodGaps g) (n : ℕ)
    {x y s : ℝ} (hx : 0<x) (hy : 0<y)
    (hxs : s<gapStart g n+x) (hys : s<gapStart g n+y) :
    (realizedJumpClock (Function.update g n x)).count s =
      (realizedJumpClock (Function.update g n y)).count s := by
  let gx := Function.update g n x
  let gy := Function.update g n y
  have hgx := goodGaps_replaceGap g hg n hx
  have hgy := goodGaps_replaceGap g hg n hy
  rw [realizedJumpClock_of_good _ hgx,realizedJumpClock_of_good _ hgy]
  let cx := goodJumpClock gx hgx
  let cy := goodJumpClock gy hgy
  have hxn : s<cx.jumpTime n := by
    change s<arrivalTime gx n
    rw [← gapStart_succ_eq_arrivalTime,gapStart_succ,gapStart_replaceGap_le g n n le_rfl]
    simpa [gx] using hxs
  have hyn : s<cy.jumpTime n := by
    change s<arrivalTime gy n
    rw [← gapStart_succ_eq_arrivalTime,gapStart_succ,gapStart_replaceGap_le g n n le_rfl]
    simpa [gy] using hys
  have hle1 := cx.count_le_of_lt hxn
  have hle2 := cy.count_le_of_lt hyn
  change cx.count s=cy.count s
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt|hlt
  · have hj : cx.count s<n := hlt.trans_le hle2
    have he : cx.jumpTime (cx.count s)=cy.jumpTime (cx.count s) := by
      change arrivalTime gx (cx.count s)=arrivalTime gy (cx.count s)
      rw [← gapStart_succ_eq_arrivalTime,gapStart_replaceGap_le g n _ (by omega),
        ← gapStart_succ_eq_arrivalTime,gapStart_replaceGap_le g n _ (by omega)]
    exact (not_le_of_gt (cx.lt_jumpTime_count s)) (he ▸ cy.jumpTime_le_of_lt_count hlt)
  · have hj : cy.count s<n := hlt.trans_le hle1
    have he : cy.jumpTime (cy.count s)=cx.jumpTime (cy.count s) := by
      change arrivalTime gy (cy.count s)=arrivalTime gx (cy.count s)
      rw [← gapStart_succ_eq_arrivalTime,gapStart_replaceGap_le g n _ (by omega),
        ← gapStart_succ_eq_arrivalTime,gapStart_replaceGap_le g n _ (by omega)]
    exact (not_le_of_gt (cy.lt_jumpTime_count s)) (he ▸ cx.jumpTime_le_of_lt_count hlt)

theorem walkHistory_membership_replaceGap (g : ClockSpace) (hg : GoodGaps g)
    (C : Skeleton) (n : ℕ) (s : ℝ≥0) {A : Set WalkSpace}
    (hA : MeasurableSet[walkHistoryFiltration s] A) {x y : ℝ}
    (hx : 0<x) (hy : 0<y) (hxs : (s:ℝ)<gapStart g n+x) (hys : (s:ℝ)<gapStart g n+y) :
    (Function.update g n x,C)∈A ↔ (Function.update g n y,C)∈A := by
  change MeasurableSet[Filtration.natural walkObservation _ s] A at hA
  rw [Filtration.natural_eq_comap] at hA
  obtain ⟨B,hB,rfl⟩ := hA
  have he (r : Set.Iic s) : walkObservation r.1 (Function.update g n x,C)=
      walkObservation r.1 (Function.update g n y,C) := by
    have hr : (r.1:ℝ)≤(s:ℝ) := by exact_mod_cast r.2
    have he := count_replaceGap_eq_before g hg n hx hy (hr.trans_lt hxs) (hr.trans_lt hys)
    simp only [walkObservation,continuousPath,Prod.mk.injEq]
    exact ⟨he,congrArg (walkState 0 C) he⟩
  change (fun r : Set.Iic s => walkObservation r.1 (Function.update g n x,C))∈B ↔ _
  rw [funext he]
  rfl

theorem expMeasure_three_Ioi {a : ℝ} (ha : 0≤a) :
    expMeasure 3 (Ioi a) = ENNReal.ofReal (Real.exp (-(3*a))) := by
  rw [← compl_Iic,measure_compl measurableSet_Iic (measure_ne_top _ _),measure_univ,
    ← ofReal_cdf,cdf_expMeasure_eq (by norm_num : 0<(3:ℝ))]
  simp only [ha,if_pos]
  have hx := Real.exp_pos (-(3*a))
  have hle : Real.exp (-(3*a))≤1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (by linarith)]
  ring_nf

/-- Integrated survival probability for one exponential holding time. -/
theorem expMeasure_three_hazard {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    (3:ℝ≥0∞)*(∫⁻ x, ENNReal.ofReal (min x b-min x a) ∂expMeasure 3) =
      expMeasure 3 (Ioc a b) := by
  let f : ℝ × ℝ → ℝ≥0∞ := fun p => Set.indicator (Ioc a b ∩ Iio p.1) (fun _ => 1) p.2
  have hF : Measurable f := by
    have hS : MeasurableSet {p : ℝ×ℝ | p.2 ∈ Ioc a b ∧ p.2<p.1} :=
      (measurableSet_Ioc.preimage measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
    have he : f = {p : ℝ×ℝ | p.2 ∈ Ioc a b ∧ p.2<p.1}.indicator (fun _ => 1) := rfl
    rw [he]
    exact measurable_const.indicator hS
  have h1 (x : ℝ) : (∫⁻ u, f (x,u)) = ENNReal.ofReal (min x b-min x a) := by
    rw [show (fun u => f (x,u)) = (Ioc a b ∩ Iio x).indicator (fun _ => 1) from rfl,
      lintegral_indicator (measurableSet_Ioc.inter measurableSet_Iio)]
    simp only [lintegral_const,one_mul,Measure.restrict_apply_univ]
    by_cases hx : x≤a
    · have he : Ioc a b ∩ Iio x = ∅ := by
        ext u
        simp only [mem_inter_iff,mem_Ioc,mem_Iio,mem_empty_iff_false,iff_false]
        rintro ⟨⟨hu,_⟩,hu'⟩
        linarith
      rw [he,measure_empty,min_eq_left (hx.trans hab),min_eq_left hx,sub_self,ENNReal.ofReal_zero]
    · have hxa : a<x := lt_of_not_ge hx
      rw [min_eq_right hxa.le]
      by_cases hxb : b<x
      · rw [min_eq_right hxb.le]
        have he : Ioc a b ∩ Iio x = Ioc a b := by
          ext u
          constructor
          · exact fun h => h.1
          · exact fun h => ⟨h,h.2.trans_lt hxb⟩
        rw [he,Real.volume_Ioc]
      · have hxb' : x≤b := le_of_not_gt hxb
        rw [min_eq_left hxb']
        have he : Ioc a b ∩ Iio x = Ioo a x := by
          ext u
          simp only [mem_inter_iff,mem_Ioc,mem_Iio,mem_Ioo]
          constructor
          · exact fun h => ⟨h.1.1,h.2⟩
          · exact fun h => ⟨⟨h.1,h.2.le.trans hxb'⟩,h.2⟩
        rw [he,Real.volume_Ioo]
  have h2 (u : ℝ) : (∫⁻ x, f (x,u) ∂expMeasure 3) =
      (Ioc a b).indicator (fun v => ENNReal.ofReal (Real.exp (-(3*v)))) u := by
    by_cases hu : u∈Ioc a b
    · have he : (fun x => f (x,u))=(Ioi u).indicator (fun _ => 1) := by
        funext x
        simp [f,hu.1,hu.2,Set.indicator_apply,Set.mem_Ioi]
      rw [he,lintegral_indicator measurableSet_Ioi,lintegral_const,one_mul,Measure.restrict_apply_univ,
        Set.indicator_of_mem hu,expMeasure_three_Ioi (ha.trans hu.1.le)]
    · have hu' : ¬(a<u ∧ u≤b) := hu
      simp [f,Set.indicator_apply,hu']
  simp_rw [← h1]
  rw [← lintegral_prod _ hF.aemeasurable,lintegral_prod_symm _ hF.aemeasurable]
  simp_rw [h2]
  rw [lintegral_indicator measurableSet_Ioc,← lintegral_const_mul' 3 _ (by simp : (3:ℝ≥0∞)≠⊤)]
  have hr : expMeasure (3:ℝ) = volume.withDensity (exponentialPDF 3) := rfl
  rw [hr,withDensity_apply _ measurableSet_Ioc]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro u hu
  rw [exponentialPDF_of_nonneg (ha.trans hu.1.le),ENNReal.ofReal_mul (by norm_num : 0≤(3:ℝ))]
  norm_num



noncomputable def jumpDuring (s t : ℝ) (n : ℕ) (g : ClockSpace) : ℝ≥0∞ :=
  (Ioc s t).indicator (fun _ => 1) (arrivalTime g n)

noncomputable def holdDuring (s t : ℝ) (n : ℕ) (g : ClockSpace) : ℝ≥0∞ :=
  ENNReal.ofReal (min (g n) (max 0 (t-gapStart g n)) -
    min (g n) (max 0 (s-gapStart g n)))

theorem measurable_jumpDuring (s t : ℝ) (n : ℕ) : Measurable (jumpDuring s t n) :=
  (measurable_const.indicator measurableSet_Ioc).comp (measurable_arrivalTime n)

theorem measurable_holdDuring (s t : ℝ) (n : ℕ) : Measurable (holdDuring s t n) := by
  unfold holdDuring
  exact ENNReal.measurable_ofReal.comp (((measurable_pi_apply n).min
    (measurable_const.max (measurable_const.sub (measurable_gapStart n)))).sub
    ((measurable_pi_apply n).min (measurable_const.max (measurable_const.sub (measurable_gapStart n)))))

theorem ae_expMeasure_three_pos : ∀ᵐ x ∂expMeasure 3, 0<x := by
  rw [ae_iff]
  simp only [not_lt]
  exact expMeasure_three_Iic_zero

theorem lintegral_jump_eq_hold_history_section (C : Skeleton) (n : ℕ) {s t : ℝ≥0} (hst : s≤t)
    {A : Set WalkSpace} (hA : MeasurableSet[walkHistoryFiltration s] A) :
    (3:ℝ≥0∞)*(∫⁻ g, ((fun g => (g,C)) ⁻¹' A).indicator (holdDuring s t n) g ∂gapLaw) =
      ∫⁻ g, ((fun g => (g,C)) ⁻¹' A).indicator (jumpDuring s t n) g ∂gapLaw := by
  classical
  let B : Set ClockSpace := (fun g => (g,C)) ⁻¹' A
  let H := B.indicator (holdDuring s t n)
  let J := B.indicator (jumpDuring s t n)
  have hB : MeasurableSet B := measurable_prodMk_right (walkHistoryFiltration.le s _ hA)
  have hH := (measurable_holdDuring s t n).indicator hB
  have hJ := (measurable_jumpDuring s t n).indicator hB
  have he (f : ClockSpace → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ g, f g ∂gapLaw) = ∫⁻ g, ∫⁻ x, f (Function.update g n x) ∂expMeasure 3 ∂gapLaw := by
    calc
      _ = ∫⁻ g, f g ∂(gapLaw.prod (expMeasure 3)).map (fun p : ClockSpace × ℝ => Function.update p.1 n p.2) := by rw [map_replaceGap n]
      _ = ∫⁻ p : ClockSpace × ℝ, f (Function.update p.1 n p.2) ∂gapLaw.prod (expMeasure 3) := lintegral_map hf (measurable_replaceGap n)
      _ = _ := lintegral_prod _ (hf.comp (measurable_replaceGap n)).aemeasurable
  change (3:ℝ≥0∞)*(∫⁻ g, H g ∂gapLaw)=∫⁻ g,J g ∂gapLaw
  rw [he H hH,he J hJ,← lintegral_const_mul' 3 _ (by simp)]
  apply lintegral_congr_ae
  filter_upwards [ae_goodGaps] with g hg
  let a := max 0 ((s:ℝ)-gapStart g n)
  let b := max 0 ((t:ℝ)-gapStart g n)
  have ha : 0≤a := le_max_left _ _
  have hab : a≤b := max_le_max le_rfl (sub_le_sub_right (by exact_mod_cast hst) _)
  let y := a+1
  let d : ℝ≥0∞ := if Function.update g n y ∈ B then 1 else 0
  have hy : 0<y := by dsimp [y]; linarith
  have hys : (s:ℝ)<gapStart g n+y := by dsimp [y]; have := le_max_right 0 ((s:ℝ)-gapStart g n); dsimp [a]; linarith
  have hxeq (x : ℝ) (hx : a<x) : Function.update g n x∈B ↔ Function.update g n y∈B := by
    apply walkHistory_membership_replaceGap g hg C n s hA (ha.trans_lt hx) hy _ hys
    have hh := le_max_right 0 ((s:ℝ)-gapStart g n)
    dsimp [a] at hx
    linarith
  have hHeq : (fun x => H (Function.update g n x)) =ᵐ[expMeasure 3]
      fun x => d*ENNReal.ofReal (min x b-min x a) := by
    filter_upwards [ae_expMeasure_three_pos] with x hx
    have he : holdDuring s t n (Function.update g n x) =
        ENNReal.ofReal (min x b-min x a) := by
      simp [holdDuring,gapStart_replaceGap_le g n n le_rfl,a,b]
    by_cases hxa : x≤a
    · have hz : ENNReal.ofReal (min x b-min x a)=0 := by
        rw [min_eq_left (hxa.trans hab),min_eq_left hxa,sub_self,ENNReal.ofReal_zero]
      dsimp only [H]
      rw [Set.indicator_apply,he,hz]
      split <;> simp
    · have heq := hxeq x (lt_of_not_ge hxa)
      dsimp only [H]
      rw [Set.indicator_apply,he,heq]
      by_cases hyb : Function.update g n y∈B <;> simp [d,hyb]
  have hJeq : (fun x => J (Function.update g n x)) =ᵐ[expMeasure 3]
      fun x => d*(Ioc a b).indicator (fun _ => 1) x := by
    filter_upwards [ae_expMeasure_three_pos] with x hx
    have he : jumpDuring s t n (Function.update g n x) =
        (Ioc a b).indicator (fun _ => 1) x := by
      unfold jumpDuring
      rw [← gapStart_succ_eq_arrivalTime,gapStart_succ,gapStart_replaceGap_le g n n le_rfl,Function.update_self]
      have haeq : (s:ℝ)<gapStart g n+x ↔ a<x := by
        dsimp [a]
        rw [max_lt_iff]
        constructor <;> intro hh
        · exact ⟨hx,by linarith⟩
        · linarith [hh.2]
      have hbeq : gapStart g n+x≤(t:ℝ) ↔ x≤b := by
        dsimp [b]
        rw [le_max_iff]
        constructor
        · intro hh
          exact Or.inr (by linarith)
        · intro hh
          rcases hh with hh|hh
          · linarith
          · linarith
      simp [Set.indicator_apply,haeq,hbeq]
    by_cases hxa : x≤a
    · have hz : (Ioc a b).indicator (fun _ => (1:ℝ≥0∞)) x=0 :=
        Set.indicator_of_notMem (fun h => (not_lt_of_ge hxa) h.1) _
      dsimp only [J]
      rw [Set.indicator_apply,he,hz]
      split <;> simp
    · have heq := hxeq x (lt_of_not_ge hxa)
      dsimp only [J]
      rw [Set.indicator_apply,he,heq]
      by_cases hyb : Function.update g n y∈B <;> simp [d,hyb]
  rw [lintegral_congr_ae hHeq,lintegral_congr_ae hJeq]
  have hd : d≠⊤ := by dsimp [d]; split <;> simp
  rw [lintegral_const_mul' _ _ hd,lintegral_const_mul' _ _ hd,
    lintegral_indicator measurableSet_Ioc,lintegral_const,one_mul,Measure.restrict_apply_univ,
    ← mul_assoc,mul_comm (3:ℝ≥0∞) d,mul_assoc,expMeasure_three_hazard ha hab]


theorem tsum_jumpDuring (g : ClockSpace) (hg : GoodGaps g) {s t : ℝ} (_hst : s≤t) :
    (∑' n, jumpDuring s t n g)=((realizedJumpClock g).count t-(realizedJumpClock g).count s : ℕ) := by
  let c := goodJumpClock g hg
  rw [realizedJumpClock_of_good _ hg]
  let S := Finset.Ico (c.count s) (c.count t)
  have he (n : ℕ) : jumpDuring s t n g = if n∈S then 1 else 0 := by
    unfold jumpDuring
    simp only [Set.indicator_apply,S,Finset.mem_Ico]
    have h₁ : s<arrivalTime g n ↔ c.count s≤n := (count_le_iff c s n).symm
    have h₂ : arrivalTime g n≤t ↔ n<c.count t :=
      ⟨fun h => c.lt_count_of_jumpTime_le h,fun h => c.jumpTime_le_of_lt_count h⟩
    simp [h₁,h₂]
  have hsum : HasSum (fun n => jumpDuring s t n g) (∑ n∈S,jumpDuring s t n g) := hasSum_sum_of_ne_finset_zero (s:=S)
    (fun n hn => by rw [he,if_neg hn])
  rw [hsum.tsum_eq]
  have hS : ∑ n∈S,jumpDuring s t n g = S.card := by
    rw [Finset.sum_congr rfl (fun n hn => show jumpDuring s t n g=(1:ℝ≥0∞) by rw [he,if_pos hn])]
    simp
  rw [hS]
  simp [S,Nat.card_Ico,c]

theorem min_gap_eq_min_sub (a x t : ℝ) (hx : 0≤x) :
    min x (max 0 (t-a))=min t (a+x)-min t a := by
  by_cases hta : t≤a
  · rw [max_eq_left (by linarith),min_eq_right hx,min_eq_left hta,min_eq_left (by linarith)]
    ring
  · have hat : a<t := lt_of_not_ge hta
    rw [max_eq_right (by linarith),min_eq_right hat.le]
    by_cases htx : t≤a+x
    · rw [min_eq_right (by linarith),min_eq_left htx]
    · rw [min_eq_left (by linarith),min_eq_right (by linarith)]
      ring

theorem tsum_holdDuring (g : ClockSpace) (hg : GoodGaps g) {s t : ℝ} (hs : 0≤s) (hst : s≤t) :
    (∑' n,holdDuring s t n g)=ENNReal.ofReal (t-s) := by
  let c := goodJumpClock g hg
  let N := c.count t+1
  let F (r : ℝ) (n : ℕ) := min (g n) (max 0 (r-gapStart g n))
  let f n := F t n-F s n
  have hf n : 0≤f n := sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right hst _)))
  have hzero (n : ℕ) (hn : n∉Finset.range N) : holdDuring s t n g=0 := by
    have hN : c.count t+1≤n := by simpa [N,Finset.mem_range,not_lt] using hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have hgt : t<gapStart g (k+1) := by
      rw [gapStart_succ_eq_arrivalTime]
      exact (c.lt_jumpTime_count t).trans_le (c.strictMono.monotone (by omega))
    unfold holdDuring
    rw [max_eq_left (by linarith),max_eq_left (by linarith),sub_self,ENNReal.ofReal_zero]
  rw [(hasSum_sum_of_ne_finset_zero hzero).tsum_eq]
  change ∑ n∈Finset.range N,ENNReal.ofReal (f n)=_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hf n)]
  congr 1
  have he (r : ℝ) : ∑ n∈Finset.range N,F r n= min r (gapStart g N)-min r (gapStart g 0) := by
    simp only [F,min_gap_eq_min_sub _ _ _ (hg.positive _).le,← gapStart_succ]
    exact Finset.sum_range_sub (fun n => min r (gapStart g n)) N
  have htN : t<gapStart g N := by
    change t<gapStart g (c.count t+1)
    rw [gapStart_succ_eq_arrivalTime]
    exact c.lt_jumpTime_count t
  unfold f
  rw [Finset.sum_sub_distrib,he t,he s,gapStart_zero,min_eq_left htN.le,min_eq_left (hst.trans htN.le),
    min_eq_right (hs.trans hst),min_eq_right hs]
  ring


noncomputable def countIncrement (s t : ℝ≥0) (g : ClockSpace) : ℝ≥0∞ :=
  ((realizedJumpClock g).count t-(realizedJumpClock g).count s : ℕ)

theorem measurable_countIncrement (s t : ℝ≥0) : Measurable (countIncrement s t) :=
  (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp
    ((measurable_count t).sub (measurable_count s))

theorem lintegral_countIncrement_history_section (C : Skeleton) {s t : ℝ≥0} (hst : s≤t)
    {A : Set WalkSpace} (hA : MeasurableSet[walkHistoryFiltration s] A) :
    (∫⁻ g, ((fun g => (g,C)) ⁻¹' A).indicator (countIncrement s t) g ∂gapLaw) =
      3*(∫⁻ g, ((fun g => (g,C)) ⁻¹' A).indicator (fun _ => ENNReal.ofReal ((t:ℝ)-s)) g ∂gapLaw) := by
  classical
  let B : Set ClockSpace := (fun g => (g,C)) ⁻¹' A
  have hB : MeasurableSet B := measurable_prodMk_right (walkHistoryFiltration.le s _ hA)
  let J n := B.indicator (jumpDuring s t n)
  let H n := B.indicator (holdDuring s t n)
  have hmJ n : Measurable (J n) := (measurable_jumpDuring s t n).indicator hB
  have hmH n : Measurable (H n) := (measurable_holdDuring s t n).indicator hB
  have heJ : B.indicator (countIncrement s t) =ᵐ[gapLaw] fun g => ∑' n, J n g := by
    filter_upwards [ae_goodGaps] with g hg
    by_cases h : g∈B
    · simp only [J,Set.indicator_of_mem h,countIncrement]
      exact (tsum_jumpDuring g hg (by exact_mod_cast hst)).symm
    · simp [J,Set.indicator_of_notMem h]
  have heH : B.indicator (fun _ => ENNReal.ofReal ((t:ℝ)-s)) =ᵐ[gapLaw] fun g => ∑' n,H n g := by
    filter_upwards [ae_goodGaps] with g hg
    by_cases h : g∈B
    · simp only [H,Set.indicator_of_mem h]
      exact (tsum_holdDuring g hg s.coe_nonneg (by exact_mod_cast hst)).symm
    · simp [H,Set.indicator_of_notMem h]
  change (∫⁻ g, B.indicator (countIncrement s t) g ∂gapLaw)=_
  rw [lintegral_congr_ae heJ,lintegral_tsum (fun n => (hmJ n).aemeasurable)]
  change _=3*(∫⁻ g, B.indicator (fun _ => ENNReal.ofReal ((t:ℝ)-s)) g ∂gapLaw)
  rw [lintegral_congr_ae heH,lintegral_tsum (fun n => (hmH n).aemeasurable),
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => (lintegral_jump_eq_hold_history_section C n hst hA).symm

variable {dfix : ℕ}
theorem lintegral_countIncrement_history (ω : Environment dfix) {s t : ℝ≥0} (hst : s≤t)
    {A : Set WalkSpace} (hA : MeasurableSet[walkHistoryFiltration s] A) :
    (∫⁻ z in A, countIncrement s t z.1 ∂quenchedLaw ω 0) =
      3*(∫⁻ _z in A, ENNReal.ofReal ((t:ℝ)-s) ∂quenchedLaw ω 0) := by
  have hA' : MeasurableSet A := walkHistoryFiltration.le s _ hA
  rw [← lintegral_indicator hA',← lintegral_indicator hA']
  let f : WalkSpace → ℝ≥0∞ := A.indicator (fun z => countIncrement s t z.1)
  let h : WalkSpace → ℝ≥0∞ := A.indicator (fun _ => ENNReal.ofReal ((t:ℝ)-s))
  have hf : Measurable f := ((measurable_countIncrement s t).comp measurable_fst).indicator hA'
  have hh : Measurable h := measurable_const.indicator hA'
  change (∫⁻ z, f z ∂gapLaw.prod (skeletonLaw ω 0))=3*(∫⁻ z,h z ∂gapLaw.prod (skeletonLaw ω 0))
  rw [lintegral_prod_symm _ hf.aemeasurable,lintegral_prod_symm _ hh.aemeasurable,
    ← lintegral_const_mul' 3 _ (by simp)]
  apply lintegral_congr
  intro C
  change (∫⁻ g, f (g,C) ∂gapLaw)=3*(∫⁻ g,h (g,C) ∂gapLaw)
  exact lintegral_countIncrement_history_section C hst hA

theorem setIntegral_countIncrement_history (ω : Environment dfix) {s t : ℝ≥0} (hst : s≤t)
    {A : Set WalkSpace} (hA : MeasurableSet[walkHistoryFiltration s] A) :
    (∫ z in A, (((realizedJumpClock z.1).count t:ℝ)-((realizedJumpClock z.1).count s:ℝ)) ∂quenchedLaw ω 0) =
      ∫ _z in A, 3*((t:ℝ)-s) ∂quenchedLaw ω 0 := by
  let f : WalkSpace → ℝ := fun z => ((realizedJumpClock z.1).count t:ℝ)-((realizedJumpClock z.1).count s:ℝ)
  let μ := (quenchedLaw ω 0).restrict A
  have hnon z : 0≤f z := sub_nonneg.mpr (by exact_mod_cast (realizedJumpClock z.1).monotone_count (show (s:ℝ)≤t by exact_mod_cast hst))
  have hf : Measurable f :=
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp ((measurable_count t).comp measurable_fst)).sub
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp ((measurable_count s).comp measurable_fst))
  have ht : 0≤(t:ℝ)-s := sub_nonneg.mpr (by exact_mod_cast hst)
  have he (z : WalkSpace) : ENNReal.ofReal (f z)=countIncrement s t z.1 := by
    have hle := (realizedJumpClock z.1).monotone_count (show (s:ℝ)≤t by exact_mod_cast hst)
    dsimp [f,countIncrement]
    rw [← Nat.cast_sub hle,ENNReal.ofReal_natCast]
  change (∫ z,f z ∂μ)=∫ z,3*((t:ℝ)-s) ∂μ
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnon) hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ => mul_nonneg (by norm_num) ht)) stronglyMeasurable_const.aestronglyMeasurable]
  simp_rw [he,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
  rw [lintegral_const_mul' _ _ (by simp : ENNReal.ofReal 3≠⊤)]
  norm_num
  simpa [μ,lintegral_const,ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (lintegral_countIncrement_history ω hst hA)

theorem martingale_count_compensated (ω : Environment dfix) :
    Martingale (fun (t : ℝ≥0) z => ((realizedJumpClock z.1).count t:ℝ)-3*(t:ℝ))
      walkHistoryFiltration (quenchedLaw ω 0) := by
  let μ := quenchedLaw ω 0
  let F : ℝ≥0 → WalkSpace → ℝ := fun t z => ((realizedJumpClock z.1).count t:ℝ)-3*(t:ℝ)
  have hi t : Integrable (F t) μ := by
    dsimp [F]
    exact (integrable_count_quenched ω t.coe_nonneg).sub (integrable_const _)
  have hadp : StronglyAdapted walkHistoryFiltration F := by
    intro t
    exact ((Measurable.of_discrete (f:=fun p : ℕ × Lattice => (p.1:ℝ)-3*(t:ℝ))).comp
      (measurable_walkObservation_history t)).stronglyMeasurable
  refine ⟨hadp,fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (walkHistoryFiltration.le s) (hi t)
    (fun A _ _ => (hi s).integrableOn) (fun A hA _ => ?_) (hadp s).aestronglyMeasurable).symm
  have h := setIntegral_countIncrement_history ω hst hA
  have he : (fun z => (((realizedJumpClock z.1).count t:ℝ)-((realizedJumpClock z.1).count s:ℝ))) -
      (fun _ => 3*((t:ℝ)-s)) = F t-F s := by
    funext z
    simp only [F,Pi.sub_apply]
    ring
  have hI : Integrable (fun z => (((realizedJumpClock z.1).count t:ℝ)-((realizedJumpClock z.1).count s:ℝ))) μ :=
    (integrable_count_quenched ω t.coe_nonneg).sub (integrable_count_quenched ω s.coe_nonneg)
  have hzero : (∫ z in A,(F t-F s) z ∂μ)=0 := by
    rw [← he]
    change (∫ z in A, (((realizedJumpClock z.1).count t:ℝ)-((realizedJumpClock z.1).count s:ℝ))-3*((t:ℝ)-s) ∂μ)=0
    rw [integral_sub hI.integrableOn (integrable_const _).integrableOn]
    exact sub_eq_zero.mpr h
  change (∫ z in A,F t z-F s z ∂μ)=0 at hzero
  rw [integral_sub (hi t).integrableOn (hi s).integrableOn] at hzero
  exact (sub_eq_zero.mp hzero).symm

end OrientedLines
