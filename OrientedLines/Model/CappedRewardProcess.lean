module
public import OrientedLines.Model.ExponentialRewardStep
public import OrientedLines.Model.CompletedPathProcess

/-! # Conditional estimates at successive holding intervals -/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Finset Preorder
open scoped ENNReal NNReal
namespace OrientedLines
variable {dfix : ℕ}
private local instance : IsProbabilityMeasure (expMeasure (3:ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

/-- Integration of a nonnegative function of the past choices and the next
choice, under the original quenched law. -/
theorem lintegral_nextChoice (ω : Environment dfix) (n : ℕ)
    (F : Skeleton × Choice → ℝ≥0∞)
    (hF : ∀ C D : Skeleton, (∀ k<n,C k=D k) → ∀ c,F (C,c)=F (D,c)) :
    (∫⁻ C,F (C,C n) ∂skeletonLaw ω 0) =
      ∫⁻ C,∫⁻ c,F (C,c) ∂(choicePMF ω (walkState 0 C n)).toMeasure ∂skeletonLaw ω 0 := by
  classical
  cases n with
  | zero =>
    let C₀ : Skeleton := fun _ => (0,true)
    have he (C : Skeleton) (c : Choice) : F (C,c)=F (C₀,c) :=
      hF C C₀ (by omega) c
    simp_rw [he,walkState_zero,lintegral_const,measure_univ,mul_one]
    rw [← skeletonLaw_map_zero ω 0,lintegral_map (measurable_of_countable _)
      (measurable_pi_apply 0)]
  | succ n =>
    let e : ((i : Finset.Iic n) → Choice) → Skeleton :=
      fun v k => if hk : k≤n then v ⟨k,Finset.mem_Iic.mpr hk⟩ else (0,true)
    have he (C : Skeleton) (c : Choice) : F (C,c)=F (e (frestrictLe n C),c) := by
      apply hF C (e (frestrictLe n C)) _ c
      intro k hk
      simp [e,show k≤n by omega,frestrictLe]
    have h₁ : (∫⁻ C,F (C,C (n+1)) ∂skeletonLaw ω 0) =
        ∫⁻ C,F (e (frestrictLe n C),C (n+1)) ∂skeletonLaw ω 0 :=
      lintegral_congr fun C => he C _
    have h₂ : (∫⁻ C,∫⁻ c,F (C,c) ∂(choicePMF ω (walkState 0 C (n+1))).toMeasure ∂skeletonLaw ω 0) =
        ∫⁻ C,∫⁻ c,F (e (frestrictLe n C),c) ∂(choicePMF ω (walkState 0 C (n+1))).toMeasure ∂skeletonLaw ω 0 :=
      lintegral_congr fun C => lintegral_congr fun c => he C c
    rw [h₁,h₂]
    let G : (((i : Finset.Iic n) → Choice) × Choice) → ℝ≥0∞ := fun p => F (e p.1,p.2)
    have hG : Measurable G := measurable_of_countable _
    have hm : Measurable (fun C : Skeleton => (frestrictLe n C,C (n+1))) :=
      (measurable_frestrictLe n).prodMk (measurable_pi_apply (n+1))
    change (∫⁻ C,G (frestrictLe n C,C (n+1)) ∂skeletonLaw ω 0)=_
    rw [← lintegral_map hG hm,skeleton_step,Measure.lintegral_compProd hG]
    rw [lintegral_map (measurable_of_countable _) (measurable_frestrictLe n)]
    apply lintegral_congr
    intro C
    rw [nextChoiceKernel_eq,prefixState_frestrictLe]

/-- Replacing the next gap by an independent exponential variable leaves the
law unchanged. -/
theorem lintegral_replaceGap (n : ℕ) (f : ClockSpace → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ g,f g ∂gapLaw)=∫⁻ g,∫⁻ u,f (Function.update g n u) ∂expMeasure 3 ∂gapLaw := by
  calc
    _ = ∫⁻ g, f g ∂(gapLaw.prod (expMeasure 3)).map
        (fun p : ClockSpace × ℝ => Function.update p.1 n p.2) := by rw [map_replaceGap]
    _ = ∫⁻ p : ClockSpace × ℝ, f (Function.update p.1 n p.2)
        ∂gapLaw.prod (expMeasure 3) := lintegral_map hf (measurable_replaceGap n)
    _ = _ := lintegral_prod _ (hf.comp (measurable_replaceGap n)).aemeasurable

/-- Joint integration of the next gap and next choice with an arbitrary
nonnegative function depending on the observed prefix. -/
theorem lintegral_walk_next (ω : Environment dfix) (n : ℕ)
    (F : WalkSpace × (ℝ × Choice) → ℝ≥0∞) (hF : Measurable F)
    (hp : ∀ z w : WalkSpace, (∀ k<n,z.1 k=w.1 k) →
      (∀ k<n,z.2 k=w.2 k) → ∀ p,F (z,p)=F (w,p)) :
    (∫⁻ z,F (z,(z.1 n,z.2 n)) ∂quenchedLaw ω 0) =
      ∫⁻ z,∫⁻ p,F (z,p) ∂(expMeasure 3).prod
        (choicePMF ω (walkState 0 z.2 n)).toMeasure ∂quenchedLaw ω 0 := by
  classical
  let μ := skeletonLaw ω 0
  let G : WalkSpace → ℝ≥0∞ := fun z => ∫⁻ u,F (z,(u,z.2 n)) ∂expMeasure 3
  have hG : Measurable G := by
    apply Measurable.lintegral_prod_right
    exact hF.comp (measurable_fst.prodMk (measurable_snd.prodMk
      ((measurable_pi_apply n).comp (measurable_snd.comp measurable_fst))))
  have hL : Measurable (fun z : WalkSpace => F (z,(z.1 n,z.2 n))) :=
    hF.comp (measurable_id.prodMk (((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp measurable_snd)))
  change (∫⁻ z,F (z,(z.1 n,z.2 n)) ∂gapLaw.prod μ)=_
  have h₁ : (∫⁻ z,F (z,(z.1 n,z.2 n)) ∂gapLaw.prod μ)=∫⁻ z,G z ∂gapLaw.prod μ := by
    rw [lintegral_prod_symm _ hL.aemeasurable,lintegral_prod_symm _ hG.aemeasurable]
    apply lintegral_congr
    intro C
    have hM : Measurable (fun g : ClockSpace => F ((g,C),(g n,C n))) :=
      hL.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_replaceGap n _ hM]
    apply lintegral_congr
    intro g
    apply lintegral_congr
    intro u
    rw [Function.update_self]
    exact hp (Function.update g n u,C) (g,C)
      (fun k hk => Function.update_of_ne (by omega) _ _) (by simp) _
  rw [h₁,lintegral_prod _ hG.aemeasurable]
  let H : WalkSpace → ℝ≥0∞ := fun z => ∫⁻ p,F (z,p) ∂(expMeasure 3).prod
    (choicePMF ω (walkState 0 z.2 n)).toMeasure
  have hH : Measurable H := by
    have hM (c : Choice) : Measurable (fun z : WalkSpace => ∫⁻ u,F (z,(u,c)) ∂expMeasure 3) :=
      Measurable.lintegral_prod_right (hF.comp (measurable_fst.prodMk
        (measurable_snd.prodMk measurable_const)))
    have hE (z : WalkSpace) : H z=∑ c : Choice, (∫⁻ u,F (z,(u,c)) ∂expMeasure 3) *
        (choicePMF ω (walkState 0 z.2 n)) c := by
      dsimp [H]
      have hMz : Measurable (fun p : ℝ × Choice => F (z,p)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod_symm _ hMz.aemeasurable, lintegral_fintype]
      simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),choicePMF_apply]
    rw [show H = _ from funext hE]
    exact Finset.measurable_sum _ fun c _ => (hM c).mul
      ((measurable_of_countable (fun x => (choicePMF ω x) c)).comp
        ((measurable_walkState 0 n).comp measurable_snd))
  change _ = ∫⁻ z,H z ∂gapLaw.prod μ
  rw [lintegral_prod _ hH.aemeasurable]
  apply lintegral_congr
  intro g
  let K : Skeleton × Choice → ℝ≥0∞ :=
    fun p => ∫⁻ u,F ((g,p.1),(u,p.2)) ∂expMeasure 3
  have hK (C D : Skeleton) (he : ∀ k<n,C k=D k) (c : Choice) :
      K (C,c)=K (D,c) := lintegral_congr fun u => hp (g,C) (g,D) (by simp) he (u,c)
  change (∫⁻ C,K (C,C n) ∂μ)=_
  rw [lintegral_nextChoice ω n K hK]
  apply lintegral_congr
  intro C
  have hMz : Measurable (fun p : ℝ × Choice => F ((g,C),p)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_prod_symm _ hMz.aemeasurable).symm

/-- The exponential compensating rate at a vertex. -/
noncomputable def rewardExpRate (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b lam : ℝ) (x : Lattice) : ℝ :=
  lam*rewardRate ω r x+(lam^2/(2*(1-lam*b/3)))*rewardRate ω (fun y c => (r y c)^2) x

/-- Multiplicative increment of the exponential process on a holding interval,
capped at a prescribed nonnegative elapsed time. -/
noncomputable def cappedRewardFactor (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b lam : ℝ) (x : Lattice) (h u : ℝ) (c : Choice) : ℝ≥0∞ :=
  ENNReal.ofReal (if u≤h then Real.exp (lam*r x c-rewardExpRate ω r b lam x*u)
    else Real.exp (-rewardExpRate ω r b lam x*h))

/-- The capped estimate remains valid when the weight and cap depend
measurably on all the previous holding times and choices. -/
theorem lintegral_adaptiveCappedReward_le (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (b lam : ℝ) (hlam : 0<lam) (hlb : lam*b<3) (hr : ∀ x c,|r x c|≤b)
    (n : ℕ) (W : WalkSpace → ℝ≥0∞) (h : WalkSpace → ℝ)
    (hW : Measurable W) (hh : Measurable h) (hn : ∀ z,0≤h z)
    (hp : ∀ z w : WalkSpace, (∀ k<n,z.1 k=w.1 k) → (∀ k<n,z.2 k=w.2 k) →
      W z=W w ∧ h z=h w) :
    (∫⁻ z,W z*cappedRewardFactor ω r b lam (walkState 0 z.2 n) (h z) (z.1 n) (z.2 n)
      ∂quenchedLaw ω 0) ≤ ∫⁻ z,W z ∂quenchedLaw ω 0 := by
  let F : WalkSpace × (ℝ × Choice) → ℝ≥0∞ := fun p =>
    W p.1*cappedRewardFactor ω r b lam (walkState 0 p.1.2 n) (h p.1) p.2.1 p.2.2
  have hx : Measurable (fun p : WalkSpace × (ℝ × Choice) => walkState 0 p.1.2 n) :=
    (measurable_walkState 0 n).comp (measurable_snd.comp measurable_fst)
  have hb : Measurable (fun p : WalkSpace × (ℝ × Choice) =>
      rewardExpRate ω r b lam (walkState 0 p.1.2 n)) :=
    (measurable_of_countable (rewardExpRate ω r b lam)).comp hx
  have hc : Measurable (fun p : WalkSpace × (ℝ × Choice) => r (walkState 0 p.1.2 n) p.2.2) :=
    (measurable_of_countable (fun q : Lattice × Choice => r q.1 q.2)).comp
      (hx.prodMk (measurable_snd.comp measurable_snd))
  have hu : Measurable (fun p : WalkSpace × (ℝ × Choice) => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hh' : Measurable (fun p : WalkSpace × (ℝ × Choice) => h p.1) :=
    hh.comp measurable_fst
  have hF : Measurable F := (hW.comp measurable_fst).mul
    (ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_le hu hh')
      (Real.measurable_exp.comp ((measurable_const.mul hc).sub (hb.mul hu)))
      (Real.measurable_exp.comp (hb.neg.mul hh'))))
  have hF' (z w : WalkSpace) (hg : ∀ k<n,z.1 k=w.1 k) (hC : ∀ k<n,z.2 k=w.2 k)
      (p : ℝ × Choice) : F (z,p)=F (w,p) := by
    obtain ⟨he₁,he₂⟩ := hp z w hg hC
    dsimp [F]
    rw [he₁,he₂,walkState_congr_prefix _ _ n hC n le_rfl]
  change (∫⁻ z,F (z,(z.1 n,z.2 n)) ∂quenchedLaw ω 0)≤_
  rw [lintegral_walk_next ω n F hF hF']
  apply lintegral_mono
  intro z
  have hMe : Measurable (fun p : ℝ × Choice =>
      cappedRewardFactor ω r b lam (walkState 0 z.2 n) (h z) p.1 p.2) := by
    unfold cappedRewardFactor
    exact ENNReal.measurable_ofReal.comp (Measurable.ite
      (measurableSet_le measurable_fst measurable_const)
      (Real.measurable_exp.comp ((measurable_const.mul ((measurable_of_countable (r
        (walkState 0 z.2 n))).comp measurable_snd)).sub (measurable_const.mul measurable_fst)))
      measurable_const)
  dsimp [F]
  rw [lintegral_const_mul _ hMe]
  calc
    _ ≤ W z*1 := by
      gcongr
      exact lintegral_capped_reward_step ω r b lam (h z) hlam hlb hr (hn z) (walkState 0 z.2 n)
    _ = _ := mul_one _

end OrientedLines
