module

public import OrientedLines.Model.PathReversal
public import OrientedLines.Model.ClockRewardCompensator
public import OrientedLines.Model.SymmetricPart
public import OrientedLines.Model.OneDirectionCorrectorMax

/-! # Jump rewards and quadratic rates of a current -/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace OrientedLines

variable {dfix : ℕ}

/-- The signed reward of a current on the edge traversed by a jump. -/
def currentReward (V : Axis → Lattice → ℝ) (x : Lattice) (c : Choice) : ℝ :=
  if c.2 then V c.1 x else -V c.1 (x-unitVec c.1)

theorem currentReward_flip (V : Axis → Lattice → ℝ) (x : Lattice) (c : Choice) :
    currentReward V (x+spatialJump c) (flipChoice c) = -currentReward V x c := by
  rcases c with ⟨i,b⟩
  cases b <;> simp [currentReward,spatialJump,flipChoice,sgn,sub_eq_add_neg]

/-- Sum of the signed current rewards along a finite path. -/
def currentPathSum (V : Axis → Lattice → ℝ) (x : Lattice) : List Choice → ℝ
  | [] => 0
  | c::cs => currentReward V x c + currentPathSum V (x+spatialJump c) cs

theorem currentPathSum_append (V : Axis → Lattice → ℝ) (x : Lattice) (cs ds : List Choice) :
    currentPathSum V x (cs++ds) =
      currentPathSum V x cs + currentPathSum V (pathEnd x cs) ds := by
  induction cs generalizing x with
  | nil => simp [currentPathSum,pathEnd]
  | cons c cs ih => simp [currentPathSum,pathEnd,ih,add_assoc]

/-- Reading the path in reverse negates the current rewards, including the last jump. -/
theorem currentPathSum_reversed (V : Axis → Lattice → ℝ) (x : Lattice) (cs : List Choice) :
    currentPathSum V (pathEnd x cs) (cs.reverse.map flipChoice) = -currentPathSum V x cs := by
  induction cs generalizing x with
  | nil => simp [currentPathSum,pathEnd]
  | cons c cs ih =>
    rw [List.reverse_cons,List.map_append,currentPathSum_append]
    simp only [pathEnd,ih,pathEnd_reversed,List.map_cons,List.map_nil,currentPathSum,
      currentReward_flip,add_zero]
    ring

/-- The squared jump reward summed over all possible moves. -/
def currentDensity (V : Axis → Lattice → ℝ) (x : Lattice) : ℝ :=
  ∑ i : Axis, ((V i x)^2+(V i (x-unitVec i))^2)

theorem currentDensity_eq (V : Axis → Lattice → ℝ) (x : Lattice) :
    currentDensity V x = ∑ c : Choice,(currentReward V x c)^2 := by
  rw [Fintype.sum_prod_type]
  simp [currentDensity,currentReward]

/-- The forward and reversed drift rates add to the signed current divergence. -/
theorem currentDrift_add_reverse (ω : Environment dfix) (V : Axis → Lattice → ℝ) (x : Lattice) :
    (∑ c : Choice,jumpRate ω x c * currentReward V x c) +
      (∑ c : Choice,jumpRate (reverse ω) x c * currentReward V x c) =
      ∑ i : Axis,(V i x - V i (x-unitVec i)) := by
  rw [← Finset.sum_add_distrib]
  have h (c : Choice) : jumpRate (reverse ω) x c = jumpRate ω x (flipChoice c) := by
    rcases c with ⟨i,b⟩
    cases b <;> simp [jumpRate,flipChoice,sgn,drift_reverse]
  simp_rw [h,← add_mul,jumpRate_add_flipChoice,one_mul]
  rw [Fintype.sum_prod_type]
  simp [currentReward,sub_eq_add_neg]

/-- The quadratic rate of the marked current is bounded by the density a(V). -/
theorem currentQuadraticRate_le (ω : Environment dfix) (V : Axis → Lattice → ℝ) (x : Lattice) :
    ∑ c : Choice,jumpRate ω x c * (currentReward V x c)^2 ≤ currentDensity V x := by
  rw [currentDensity_eq]
  exact Finset.sum_le_sum fun c _ => mul_le_of_le_one_left (sq_nonneg _) (jumpRate_le_one _ _ _)

/-- Compensation of squared current jumps by the exact quadratic rate, under
the original quenched walk law, on each past-measurable event. -/
theorem lintegral_currentSquares_eq_rateHolds_history (ω : Environment dfix)
    (V : Axis → Lattice → ℝ) {s t : ℝ≥0} (hst : s≤t)
    {A : Set WalkSpace} (hA : MeasurableSet[walkHistoryFiltration s] A) :
    (∫⁻ z in A, ∑' n, ENNReal.ofReal
      ((currentReward V (walkState 0 z.2 n) (z.2 n))^2) *
      jumpDuring s t n z.1 ∂quenchedLaw ω 0) =
    ∫⁻ z in A, ∑' n, ENNReal.ofReal
      (∑ c : Choice,jumpRate ω (walkState 0 z.2 n) c *
        (currentReward V (walkState 0 z.2 n) c)^2) *
      holdDuring s t n z.1 ∂quenchedLaw ω 0 := by
  have h := lintegral_jumpReward_eq_rateHolds_history ω
    (fun x c => (currentReward V x c)^2) (fun x c => sq_nonneg _) hst hA
  simpa only [skeletonReward] using h


/-- Independence of the clock from the environment seen at a fixed jump number,
under the annealed law. -/
theorem lintegral_clock_mul_envAtJump (n : ℕ)
    (a : ClockSpace → ℝ≥0∞) (ha : Measurable a)
    (f : Environment dfix → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q : Environment dfix × WalkSpace, a q.2.1 * f (annealedEnvAtJump n q)
      ∂annealedLaw dfix 0) =
      (∫⁻ g,a g ∂gapLaw) * (∫⁻ ω,f ω ∂environmentLaw dfix) := by
  let F : Environment dfix × WalkSpace → ℝ≥0∞ := fun q => f (annealedEnvAtJump n q)
  have hF : Measurable F := hf.comp (measurable_annealedEnvAtJump n)
  have hmap : (∫⁻ q,F q ∂annealedLaw dfix 0) = ∫⁻ ω,f ω ∂environmentLaw dfix := by
    change (∫⁻ q, f (annealedEnvAtJump n q) ∂annealedLaw dfix 0) = _
    rw [← lintegral_map hf (measurable_annealedEnvAtJump n),map_annealedEnvAtJump]
  rw [← hmap, lintegral_annealedLaw 0 F hF]
  change (∫⁻ q,a q.2.1 * F q ∂annealedLaw dfix 0)=_
  rw [lintegral_annealedLaw 0 (fun q => a q.2.1 * F q) (((ha.comp measurable_fst).comp measurable_snd).mul hF)]
  have hmeas : Measurable (fun ω => ∫⁻ z,F (ω,z) ∂quenchedLaw ω 0) := by
    simp_rw [← quenchedKernel_apply]
    exact hF.lintegral_kernel_prod_right
  rw [← lintegral_const_mul _ hmeas]
  apply lintegral_congr
  intro ω
  let b : Skeleton → ℝ≥0∞ := fun C => f (translate (walkState 0 C n) ω)
  have hb : Measurable b := (measurable_of_countable (fun x : Lattice => f (translate x ω))).comp
    (measurable_walkState 0 n)
  change (∫⁻ z : WalkSpace,a z.1 * b z.2 ∂gapLaw.prod (skeletonLaw ω 0)) =
    (∫⁻ g,a g ∂gapLaw) * (∫⁻ z : WalkSpace,b z.2 ∂gapLaw.prod (skeletonLaw ω 0))
  rw [lintegral_prod_symm (fun z : WalkSpace => a z.1 * b z.2) ((ha.comp measurable_fst).mul (hb.comp measurable_snd)).aemeasurable,
    lintegral_prod_symm (fun z : WalkSpace => b z.2) (hb.comp measurable_snd).aemeasurable]
  simp_rw [lintegral_mul_const _ ha,lintegral_const,measure_univ,mul_one]
  exact lintegral_const_mul _ hb


/-- Stationary annealed expectation of a nonnegative observable integrated over the
holding intervals, without a boundedness assumption. -/
theorem lintegral_stationary_holds (f : Environment dfix → ℝ≥0∞) (hf : Measurable f)
    {s t : ℝ} (hs : 0≤s) (hst : s≤t) :
    (∫⁻ q : Environment dfix × WalkSpace, ∑' n,
      holdDuring s t n q.2.1 * f (annealedEnvAtJump n q) ∂annealedLaw dfix 0) =
    ENNReal.ofReal (t-s) * ∫⁻ ω,f ω ∂environmentLaw dfix := by
  have hm n : Measurable (fun q : Environment dfix × WalkSpace =>
      holdDuring s t n q.2.1 * f (annealedEnvAtJump n q)) :=
    (((measurable_holdDuring s t n).comp measurable_fst).comp measurable_snd).mul
      (hf.comp (measurable_annealedEnvAtJump n))
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  simp_rw [lintegral_clock_mul_envAtJump _ _ (measurable_holdDuring s t _) f hf]
  rw [ENNReal.tsum_mul_right, ← lintegral_tsum (fun n => (measurable_holdDuring s t n).aemeasurable)]
  have he : (∫⁻ g, ∑' n,holdDuring s t n g ∂gapLaw) = ENNReal.ofReal (t-s) := by
    rw [lintegral_congr_ae (f := fun g => ∑' n, holdDuring s t n g)
      (g := fun _ => ENNReal.ofReal (t-s))
      (ae_goodGaps.mono fun g hg => tsum_holdDuring g hg hs hst),lintegral_const,measure_univ,mul_one]
  rw [he]

/-- The expected occupation integral of the manuscript's density a(V). -/
theorem lintegral_currentDensity_holds (V : Axis → Environment dfix → ℝ)
    (hV : ∀ i,Measurable (V i)) {s t : ℝ} (hs : 0≤s) (hst : s≤t) :
    (∫⁻ q : Environment dfix × WalkSpace, ∑' n,
      holdDuring s t n q.2.1 * ENNReal.ofReal (currentDensity
        (fun i x => V i (translate x q.1)) (walkState 0 q.2.2 n)) ∂annealedLaw dfix 0) =
      ENNReal.ofReal (t-s) * (2 * ∑ i : Axis,
        ∫⁻ ω, ENNReal.ofReal ((V i ω)^2) ∂environmentLaw dfix) := by
  let f : Environment dfix → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (∑ i : Axis, ((V i ω)^2 + (V i (translate (-unitVec i) ω))^2))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (Finset.measurable_sum _
    fun i _ => ((hV i).pow_const 2).add (((hV i).comp (measurable_translate _)).pow_const 2))
  have he (q : Environment dfix × WalkSpace) n :
      ENNReal.ofReal (currentDensity (fun i x => V i (translate x q.1)) (walkState 0 q.2.2 n)) =
      f (annealedEnvAtJump n q) := by
    unfold currentDensity f annealedEnvAtJump
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [translate_translate,show -unitVec i + walkState 0 q.2.2 n =
      walkState 0 q.2.2 n - unitVec i by abel]
  simp_rw [he]
  rw [lintegral_stationary_holds f hf hs hst]
  congr 1
  dsimp only [f]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have hm i : Measurable (fun ω : Environment dfix => ENNReal.ofReal ((V i ω)^2) +
      ENNReal.ofReal ((V i (translate (-unitVec i) ω))^2)) :=
    (ENNReal.measurable_ofReal.comp ((hV i).pow_const 2)).add
      (ENNReal.measurable_ofReal.comp (((hV i).comp (measurable_translate _)).pow_const 2))
  rw [lintegral_finsetSum _ (fun i _ => hm i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf' : Measurable (fun ω : Environment dfix => ENNReal.ofReal ((V i ω)^2)) :=
    ENNReal.measurable_ofReal.comp ((hV i).pow_const 2)
  rw [lintegral_add_left hf',
    (measurePreserving_translate (dfix:=dfix) (-unitVec i)).lintegral_comp hf', two_mul]


/-- Annealed first-moment bound for the integrated quadratic rate of a stationary
current; for L² currents the right-hand side is finite. -/
theorem lintegral_currentQuadraticRate_le (V : Axis → Environment dfix → ℝ)
    (hV : ∀ i,Measurable (V i)) {s t : ℝ} (hs : 0≤s) (hst : s≤t) :
    (∫⁻ q : Environment dfix × WalkSpace, ∑' n,
      holdDuring s t n q.2.1 * ENNReal.ofReal
        (∑ c : Choice,jumpRate q.1 (walkState 0 q.2.2 n) c *
          (currentReward (fun i x => V i (translate x q.1)) (walkState 0 q.2.2 n) c)^2)
      ∂annealedLaw dfix 0) ≤
      ENNReal.ofReal (t-s) * (2 * ∑ i : Axis,
        ∫⁻ ω, ENNReal.ofReal ((V i ω)^2) ∂environmentLaw dfix) := by
  rw [← lintegral_currentDensity_holds V hV hs hst]
  apply lintegral_mono
  intro q
  refine ENNReal.tsum_le_tsum fun n => ?_
  gcongr
  exact currentQuadraticRate_le q.1 _ _

end OrientedLines
