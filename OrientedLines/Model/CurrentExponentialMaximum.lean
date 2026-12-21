module
public import OrientedLines.Model.CappedRewardMaximum
public import OrientedLines.Model.CurrentForwardBackward

/-! # Exponential maximum estimate for stationary currents -/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal
namespace OrientedLines
variable {dfix : ℕ}

theorem rewardRunningSquare_gt_iff (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (S : ℝ≥0) (z : WalkSpace) {y : ℝ} (hy : 0≤y) :
    ENNReal.ofReal (y^2)<rewardRunningSquare ω r S z ↔
      ∃ t : ℝ≥0,t≤S ∧ y < |compensatedReward ω r t z| := by
  rw [rewardRunningSquare,lt_iSup_iff]
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t.1,t.2,?_⟩
    have hh := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg y)).mp ht
    by_contra! h
    have := mul_self_le_mul_self (abs_nonneg (compensatedReward ω r t.1 z)) h
    rw [← sq,← sq,sq_abs] at this
    linarith
  · rintro ⟨t,ht,h⟩
    refine ⟨⟨t,ht⟩,?_⟩
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg y)).2
    have := mul_self_lt_mul_self hy h
    rw [← sq,← sq,sq_abs] at this
    exact this

/-- A jointly measurable maximal event for a stationary reward and an
upper bound on its integrated squared-jump rate. -/
def stationaryRewardTailEvent (r : Environment dfix → Choice → ℝ)
    (d : Environment dfix → ℝ) (S : ℝ≥0) (y v : ℝ) :
    Set (Environment dfix × WalkSpace) :=
  {q | ENNReal.ofReal (y^2)<rewardRunningSquare q.1
      (fun x c => r (translate x q.1) c) S q.2 ∧
    walkOccupation (fun x => d (translate x q.1)) S q.2≤v}

theorem measurableSet_stationaryRewardTailEvent (r : Environment dfix → Choice → ℝ)
    (d : Environment dfix → ℝ) (hr : ∀ c,Measurable (fun ω => r ω c))
    (hd : Measurable d) (S : ℝ≥0) (y v : ℝ) :
    MeasurableSet (stationaryRewardTailEvent r d S y v) :=
  (measurableSet_lt measurable_const (measurable_annealed_rewardRunningSquare r hr S)).inter
    (measurableSet_le (measurable_annealed_stationaryOccupation d hd S) measurable_const)

theorem measure_stationaryRewardTailEvent_le (r : Environment dfix → Choice → ℝ)
    (d : Environment dfix → ℝ) (hr : ∀ c,Measurable (fun ω => r ω c))
    (hd : Measurable d) (b y v : ℝ) (hy : 0<y) (hv : 0<v) (hb : 0≤b)
    (hbound : ∀ ω c,|r ω c|≤b)
    (hD : ∀ ω,stationaryRewardRate (fun η c => (r η c)^2) ω≤d ω) (S : ℝ≥0) :
    annealedLaw dfix 0 (stationaryRewardTailEvent r d S y v)≤
      2*ENNReal.ofReal (Real.exp (-(y^2/(2*(v+b*y/3))))) := by
  rw [annealedLaw,Measure.compProd_apply (measurableSet_stationaryRewardTailEvent r d hr hd S y v)]
  simp_rw [quenchedKernel_apply]
  calc
    _ ≤ ∫⁻ ω : Environment dfix, 2*ENNReal.ofReal (Real.exp (-(y^2/(2*(v+b*y/3)))))
        ∂environmentLaw dfix := by
      apply lintegral_mono
      intro ω
      refine (measure_mono ?_).trans (measure_compensatedReward_abs_max_le ω
        (fun x c => r (translate x ω) c) b y v hy hv hb (fun x c => hbound _ _) S)
      intro z hz
      change ENNReal.ofReal (y^2)<rewardRunningSquare ω
        (fun x c => r (translate x ω) c) S z ∧ walkOccupation _ S z≤v at hz
      refine ⟨(rewardRunningSquare_gt_iff _ _ _ _ hy.le).mp hz.1,?_⟩
      refine le_trans ?_ hz.2
      unfold walkOccupation
      apply intervalIntegral.integral_mono_on S.coe_nonneg
      · exact (realizedJumpClock z.1).intervalIntegrable_subordinate
          (fun k => rewardRate ω (fun x c => (r (translate x ω) c)^2) (walkState 0 z.2 k)) 0 S
      · exact (realizedJumpClock z.1).intervalIntegrable_subordinate
          (fun k => d (translate (walkState 0 z.2 k) ω)) 0 S
      · intro t ht
        change rewardRate ω (fun x c => (r (translate x ω) c)^2) (continuousPath 0 z t)≤
          d (translate (continuousPath 0 z t) ω)
        rw [show rewardRate ω (fun x c => (r (translate x ω) c)^2) (continuousPath 0 z t) =
          stationaryRewardRate (fun η c => (r η c)^2) (translate (continuousPath 0 z t) ω) from
            rewardRate_translate (fun η c => (r η c)^2) ω (continuousPath 0 z t)]
        exact hD _
    _ = _ := by simp

theorem completeWalk_occupation (S : ℝ≥0) (z : WalkSpace) (hg : GoodGaps z.1)
    (N : ℕ) (hN : (realizedJumpClock z.1).count S=N) (f : Lattice → ℝ) :
    walkOccupation f S (completeWalk S (gapPrefix N z.1) (pathPrefix z.2 N)) =
      walkOccupation f S z := by
  unfold walkOccupation
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le S.coe_nonneg] at hs
  have hst : s.toNNReal≤S := by
    exact_mod_cast (show (s.toNNReal:ℝ)≤(S:ℝ) by
      rw [Real.coe_toNNReal _ hs.1]
      exact hs.2)
  have h := congrArg Prod.snd (completeWalk_observation S z hg N hN s.toNNReal hst)
  change continuousPath 0 _ (s.toNNReal:ℝ)=continuousPath 0 z (s.toNNReal:ℝ) at h
  rw [Real.coe_toNNReal _ hs.1] at h
  exact congrArg f h

theorem measurable_reversedWalk (S : ℝ≥0) : Measurable (reversedWalk S) := by
  let G : WalkSpace × ℕ → WalkSpace := fun p =>
    match p.2 with
    | 0 => completeWalk S (fun i : Fin 0 => i.elim0) []
    | n+1 => completeWalk S (reverseCompletedGaps n S (gapPrefix (n+1) p.1.1))
      ((pathPrefix p.1.2 (n+1)).reverse.map flipChoice)
  have hG : Measurable G := by
    apply measurable_from_prod_countable_left
    intro n
    cases n with
    | zero => exact measurable_const
    | succ n =>
      let H : (Fin (n+1) → ℝ) × (Fin (n+1) → Choice) → WalkSpace := fun p =>
        completeWalk S (reverseCompletedGaps n S p.1) ((List.ofFn p.2).reverse.map flipChoice)
      have hH : Measurable H :=
        measurable_from_prod_countable_left fun c =>
          (measurable_completeWalk S (n+1) ((List.ofFn c).reverse.map flipChoice)).comp (measurable_reverseCompletedGaps n S)
      exact hH.comp (((measurable_gapPrefix (n+1)).comp measurable_fst).prodMk
        (measurable_pi_lambda _ fun k => (measurable_pi_apply k.val).comp measurable_snd))
  exact hG.comp (measurable_id.prodMk ((measurable_count S).comp measurable_fst))

/-- The exponential maximal event has the same measure under the exact
finite-horizon reversed law. -/
theorem measure_reversed_stationaryRewardTailEvent (r : Environment dfix → Choice → ℝ)
    (d : Environment dfix → ℝ) (hr : ∀ c,Measurable (fun ω => r ω c))
    (hd : Measurable d) (S : ℝ≥0) (y v : ℝ) :
    annealedLaw dfix 0 ((fun q : Environment dfix × WalkSpace =>
      (reverse (translate (continuousPath 0 q.2 S) q.1),reversedWalk S q.2)) ⁻¹'
        stationaryRewardTailEvent r d S y v)=annealedLaw dfix 0 (stationaryRewardTailEvent r d S y v) := by
  let E := stationaryRewardTailEvent r d S y v
  let F : Environment dfix × WalkSpace → ℝ≥0∞ := E.indicator fun _ => 1
  have hE : MeasurableSet E := measurableSet_stationaryRewardTailEvent r d hr hd S y v
  have hF : Measurable F := measurable_const.indicator hE
  have hfinite (ω : Environment dfix) (z : WalkSpace) (hg : GoodGaps z.1) (N : ℕ)
      (hN : (realizedJumpClock z.1).count S=N) :
      F (ω,completeWalk S (gapPrefix N z.1) (pathPrefix z.2 N))=F (ω,z) := by
    have he : (ω,completeWalk S (gapPrefix N z.1) (pathPrefix z.2 N))∈E ↔ (ω,z)∈E := by
      simp only [E,stationaryRewardTailEvent,Set.mem_ofPred_eq,
        completeWalk_rewardRunningSquare S z hg N hN,
        completeWalk_occupation S z hg N hN]
    by_cases hz : (ω,z)∈E
    · simp [F,he.mpr hz,hz]
    · simp [F,he.not.mpr hz,hz]
  have h := lintegral_reversedWalk S F hF hfinite
  have hM : Measurable (fun q : Environment dfix × WalkSpace =>
      (reverse (translate (continuousPath 0 q.2 S) q.1),reversedWalk S q.2)) := by
    have hm : Measurable (fun p : Lattice × Environment dfix => translate p.1 p.2) :=
      measurable_from_prod_countable_right measurable_translate
    exact (measurable_reverse.comp (hm.comp
      (((measurable_continuousPath 0 S).comp measurable_snd).prodMk measurable_fst))).prodMk
        ((measurable_reversedWalk S).comp measurable_snd)
  have he : (fun q : Environment dfix × WalkSpace =>
      F (reverse (translate (continuousPath 0 q.2 S) q.1),reversedWalk S q.2)) =
      (((fun q : Environment dfix × WalkSpace =>
      (reverse (translate (continuousPath 0 q.2 S) q.1),reversedWalk S q.2)) ⁻¹' E).indicator
        fun _ => (1:ℝ≥0∞)) := by
    funext q
    rfl
  rw [he,show F=E.indicator (fun _ => 1) from rfl,lintegral_indicator (hM hE),
    lintegral_indicator hE,lintegral_const,lintegral_const,Measure.restrict_apply_univ,
    Measure.restrict_apply_univ,one_mul,one_mul] at h
  exact h

/-- The stationary observable a(V) in the manuscript. -/
def stationaryCurrentDensity (V : Axis → Environment dfix → ℝ) (ω : Environment dfix) : ℝ :=
  ∑ i : Axis, ((V i ω)^2+(V i (translate (-unitVec i) ω))^2)

theorem measurable_stationaryCurrentDensity (V : Axis → Environment dfix → ℝ)
    (hV : ∀ i,Measurable (V i)) : Measurable (stationaryCurrentDensity V) :=
  Finset.measurable_sum _ fun i _ => ((hV i).pow_const 2).add
    (((hV i).comp (measurable_translate _)).pow_const 2)

theorem stationaryCurrentDensity_translate (V : Axis → Environment dfix → ℝ)
    (ω : Environment dfix) (x : Lattice) :
    stationaryCurrentDensity V (translate x ω)=currentDensity (fun i y => V i (translate y ω)) x := by
  unfold stationaryCurrentDensity currentDensity
  apply Finset.sum_congr rfl
  intro i hi
  rw [translate_translate,show -unitVec i+x=x-unitVec i by abel]

theorem stationaryCurrentReward_abs_le (V : Axis → Environment dfix → ℝ) (b : ℝ)
    (hV : ∀ i ω,|V i ω|≤b) (ω : Environment dfix) (c : Choice) :
    |stationaryCurrentReward V ω c|≤b := by
  unfold stationaryCurrentReward currentReward
  split <;> simpa using hV c.1 _

theorem stationaryCurrentReward_rate_le (V : Axis → Environment dfix → ℝ)
    (ω : Environment dfix) :
    stationaryRewardRate (fun η c => (stationaryCurrentReward V η c)^2) ω≤
      stationaryCurrentDensity V ω := by
  have h := currentQuadraticRate_le ω (fun i x => V i (translate x ω)) 0
  rw [← stationaryCurrentDensity_translate,translate_zero] at h
  exact h

theorem stationaryCurrentDensity_reverse (V : Axis → Environment dfix → ℝ)
    (ω : Environment dfix) :
    stationaryCurrentDensity (fun i η => V i (reverse η)) (reverse ω)=
      stationaryCurrentDensity V ω := by
  unfold stationaryCurrentDensity
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [reverse_reverse,show reverse (translate (-unitVec i) (reverse ω))=
    translate (-unitVec i) (reverse (reverse ω)) from rfl,reverse_reverse]

/-- The current exponential estimate (curtail) for the unshifted environment.
The constant is universal, and the event uses the same integrated density
for both time directions. -/
theorem measure_currentDivergenceRunningTail_le (V : Axis → Environment dfix → ℝ)
    (hV : ∀ i,Measurable (V i)) (b x v : ℝ) (hb : 0≤b) (hx : 0<x) (hv : 0<v)
    (hbound : ∀ i ω,|V i ω|≤b) (S : ℝ≥0) :
    annealedLaw dfix 0 {q : Environment dfix × WalkSpace |
      ENNReal.ofReal (x^2)<occupationRunningSquare
        (fun z => ∑ i : Axis,adjGradient i (V i) (translate z q.1)) S q.2 ∧
      walkOccupation (fun z => stationaryCurrentDensity V (translate z q.1)) S q.2≤v}≤
        4*ENNReal.ofReal (Real.exp (-(x^2/(32*(v+b*x))))) := by
  let W : Axis → Environment dfix → ℝ := fun i ω => V i (reverse ω)
  let y := x/4
  have hy : 0<y := by positivity
  let E := stationaryRewardTailEvent (stationaryCurrentReward V) (stationaryCurrentDensity V) S y v
  let E' := stationaryRewardTailEvent (stationaryCurrentReward W) (stationaryCurrentDensity W) S y v
  let R : Environment dfix × WalkSpace → Environment dfix × WalkSpace := fun q =>
    (reverse (translate (continuousPath 0 q.2 S) q.1),reversedWalk S q.2)
  have hW i : Measurable (W i) := (hV i).comp measurable_reverse
  have hboundW i ω : |W i ω|≤b := hbound i (reverse ω)
  have hE := measure_stationaryRewardTailEvent_le (stationaryCurrentReward V)
    (stationaryCurrentDensity V) (measurable_stationaryCurrentReward V hV)
    (measurable_stationaryCurrentDensity V hV) b y v hy hv hb
    (stationaryCurrentReward_abs_le V b hbound) (stationaryCurrentReward_rate_le V) S
  have hE' := measure_stationaryRewardTailEvent_le (stationaryCurrentReward W)
    (stationaryCurrentDensity W) (measurable_stationaryCurrentReward W hW)
    (measurable_stationaryCurrentDensity W hW) b y v hy hv hb
    (stationaryCurrentReward_abs_le W b hboundW) (stationaryCurrentReward_rate_le W) S
  have hR : annealedLaw dfix 0 (R ⁻¹' E')=annealedLaw dfix 0 E' :=
    measure_reversed_stationaryRewardTailEvent _ _ (measurable_stationaryCurrentReward W hW)
      (measurable_stationaryCurrentDensity W hW) S y v
  have hq : ∀ᵐ q : Environment dfix × WalkSpace ∂annealedLaw dfix 0,
      ∀ a : ℚ,∀ k,(realizedJumpClock q.2.1).jumpTime k≠(min S (a:ℝ).toNNReal:ℝ) :=
    ae_all_iff.2 fun a => ae_no_fixed_jump_annealed (min S (a:ℝ).toNNReal:ℝ)
  have hsub : ∀ᵐ q : Environment dfix × WalkSpace ∂annealedLaw dfix 0,
      q∈{q : Environment dfix × WalkSpace |
        ENNReal.ofReal (x^2)<occupationRunningSquare
          (fun z => ∑ i : Axis,adjGradient i (V i) (translate z q.1)) S q.2 ∧
        walkOccupation (fun z => stationaryCurrentDensity V (translate z q.1)) S q.2≤v} →
      q∈E∪R ⁻¹' E' := by
    filter_upwards [ae_good_annealed dfix 0,ae_no_fixed_jump_annealed (dfix:=dfix) S,hq]
      with q hg hno hqt h
    by_contra! hnot
    have hn₁ : q∉E := fun hE => hnot (Or.inl hE)
    have hn₂ : R q∉E' := fun hE => hnot (Or.inr hE)
    obtain ⟨hmax,hdens⟩ := h
    let U : Axis → Lattice → ℝ := fun i z => V i (translate z q.1)
    let P := compensatedReward q.1 (currentReward U)
    let U' : Axis → Lattice → ℝ := fun i z => U i (z+continuousPath 0 q.2 S)
    let Q := compensatedReward (translate (continuousPath 0 q.2 S) (reverse q.1)) (currentReward U')
    have hrV (z : Lattice) : stationaryCurrentDensity W (translate z (R q).1)=
        stationaryCurrentDensity V (translate (z+continuousPath 0 q.2 S) q.1) := by
      change stationaryCurrentDensity W (translate z (reverse (translate (continuousPath 0 q.2 S) q.1)))=_
      rw [show translate z (reverse (translate (continuousPath 0 q.2 S) q.1))=
        reverse (translate z (translate (continuousPath 0 q.2 S) q.1)) from rfl,
        stationaryCurrentDensity_reverse,translate_translate]
    have hdens' : walkOccupation (fun z => stationaryCurrentDensity W (translate z (R q).1))
        S (R q).2≤v := by
      simp only [walkOccupation,hrV,R]
      have hh := integral_reversedWalk S q.2 hg hno
        (fun z => stationaryCurrentDensity V (translate z q.1)) S le_rfl
      simp only [sub_self] at hh
      exact hh.trans_le hdens
    have hP (t : ℝ≥0) (ht : t≤S) : |P t q.2|≤y := by
      by_contra! he
      apply hn₁
      refine ⟨(rewardRunningSquare_gt_iff _ _ _ _ hy.le).mpr ⟨t,ht,?_⟩,hdens⟩
      simpa only [stationaryCurrentReward_translate] using he
    have hQ (t : ℝ≥0) (ht : t≤S) : |Q t (R q).2|≤y := by
      by_contra! he
      apply hn₂
      refine ⟨(rewardRunningSquare_gt_iff _ _ _ _ hy.le).mpr ⟨t,ht,?_⟩,hdens'⟩
      have heq (i : Axis) (z : Lattice) : W i (translate z (R q).1)=U' i z := by
        change V i (reverse (translate z (reverse (translate (continuousPath 0 q.2 S) q.1))))=_
        rw [show reverse (translate z (reverse (translate (continuousPath 0 q.2 S) q.1)))=
          translate z (reverse (reverse (translate (continuousPath 0 q.2 S) q.1))) from rfl,
          reverse_reverse,translate_translate]
      simp only [stationaryCurrentReward_translate,heq]
      exact he
    have he (z : Lattice) : (∑ i : Axis,adjGradient i (V i) (translate z q.1)) =
        -(∑ i : Axis,(U i z-U i (z-unitVec i))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp [adjGradient,U,translate_translate,show -unitVec i+z=z-unitVec i by abel]
    rw [occupationRunningSquare_eq_rat,lt_iSup_iff] at hmax
    obtain ⟨a,ha⟩ := hmax
    let t := min S (a:ℝ).toNNReal
    have ht : t≤S := min_le_left _ _
    have heq := current_forward_backward S q.1 q.2 hg hno U t ht (hqt a)
    change -walkOccupation _ t q.2=P t q.2+Q S (R q).2-Q (S-t) (R q).2 at heq
    have habs : |walkOccupation (fun z => ∑ i : Axis,adjGradient i (V i) (translate z q.1)) t q.2|≤x := by
      have he' : walkOccupation (fun z => ∑ i : Axis,adjGradient i (V i) (translate z q.1)) t q.2 =
          -walkOccupation (fun z => ∑ i : Axis,(U i z-U i (z-unitVec i))) t q.2 := by
        simp only [he,walkOccupation,intervalIntegral.integral_neg]
      rw [he',heq]
      have h₁ := abs_le.mp (hP t ht)
      have h₂ := abs_le.mp (hQ S le_rfl)
      have h₃ := abs_le.mp (hQ (S-t) tsub_le_self)
      apply abs_le.mpr
      dsimp [y] at h₁ h₂ h₃
      constructor <;> linarith
    have hsq := mul_self_le_mul_self (abs_nonneg _) habs
    rw [← sq,← sq,sq_abs] at hsq
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hsq)) ha
  calc
    _ ≤ annealedLaw dfix 0 (E∪R ⁻¹' E') := measure_mono_ae hsub
    _ ≤ annealedLaw dfix 0 E+annealedLaw dfix 0 (R ⁻¹' E') := measure_union_le _ _
    _ ≤ 2*ENNReal.ofReal (Real.exp (-(y^2/(2*(v+b*y/3)))))+
        2*ENNReal.ofReal (Real.exp (-(y^2/(2*(v+b*y/3))))) := by
      rw [hR]
      exact add_le_add hE hE'
    _ ≤ _ := by
      rw [← add_mul,show (2:ℝ≥0∞)+2=4 by norm_num]
      apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have h₁ : 0<2*(v+b*y/3) := by positivity
      have h₂ : 0<32*(v+b*x) := by positivity
      have he : y^2/(2*(v+b*y/3))=x^2/(32*(v+b*x/12)) := by
        have h₃ : 0<32*(v+b*x/12) := by positivity
        apply (div_eq_div_iff h₁.ne' h₃.ne').2
        dsimp [y]
        ring
      rw [he]
      have h₃ : 0<32*(v+b*x/12) := by positivity
      apply neg_le_neg
      apply div_le_div_of_nonneg_left (sq_nonneg x) h₃
      nlinarith

end OrientedLines
