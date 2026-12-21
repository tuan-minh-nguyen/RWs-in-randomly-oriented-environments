module
public import OrientedLines.Model.FiniteLineResolvent
public import OrientedLines.Model.ShiftOnlyResolvent

/-! # The finite-line maximal inequality (finav) -/
@[expose] public section
open MeasureTheory Finset
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Discrete
variable {dfix R : ℕ} [NeZero R]

theorem memLp_shiftOnly (a : CellShift R→ℝ) :
    MemLp (fun w : ShiftedEnvironment dfix R=>a w.2) 2 (shiftedEnvironmentLaw R dfix) := by
  refine MemLp.of_bound ((measurable_of_countable a).comp measurable_snd).aestronglyMeasurable
    (∑ θ,‖a θ‖) (Filter.Eventually.of_forall fun w=>?_ )
  exact Finset.single_le_sum (f:=fun θ=>‖a θ‖) (fun _ _=>norm_nonneg _) (Finset.mem_univ w.2)

theorem inner_shifted_toLp_eq_integral {f g : ShiftedEnvironment dfix R→ℝ}
    (hf : MemLp f 2 (shiftedEnvironmentLaw R dfix)) (hg : MemLp g 2 (shiftedEnvironmentLaw R dfix)) :
    ⟪hf.toLp f,hg.toLp g⟫=∫ w,f w*g w ∂shiftedEnvironmentLaw R dfix := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with w h1 h2
  change (hg.toLp g) w*(hf.toLp f) w=_
  rw [h1,h2,mul_comm]

theorem inner_centered_shiftOnly_eq_zero (f : ShiftedEnvironment dfix R→ℝ)
    (hf : MemLp f 2 (shiftedEnvironmentLaw R dfix))
    (hc : ∀ θ,∫ ω,f (ω,θ) ∂environmentLaw dfix=0) (a : CellShift R→ℝ) :
    ⟪hf.toLp f,(memLp_shiftOnly (dfix:=dfix) a).toLp (fun w : ShiftedEnvironment dfix R=>a w.2)⟫=0 := by
  rw [inner_shifted_toLp_eq_integral]
  have hI := hf.integrable_mul (memLp_shiftOnly (dfix:=dfix) a)
  change Integrable (fun w=>f w*a w.2) (shiftedEnvironmentLaw R dfix) at hI
  rw [shiftedEnvironmentLaw,integral_prod_symm _ hI]
  simp [integral_mul_const,hc]

theorem norm_sq_centered_split (f g : ShiftedEnvironment dfix R→ℝ)
    (hf : MemLp f 2 (shiftedEnvironmentLaw R dfix)) (hg : MemLp g 2 (shiftedEnvironmentLaw R dfix))
    (hfg : ⟪hf.toLp f,hg.toLp g⟫=0) :
    ‖(hf.add hg).toLp (f+g)‖^2=‖hf.toLp f‖^2+‖hg.toLp g‖^2 := by
  rw [MemLp.toLp_add,norm_add_sq_real,hfg,mul_zero,add_zero]

/-- Finite-line maximal estimate with the actual annealed continuous-time
walk and the independent uniform shift. -/
theorem lintegral_shifted_finiteLine_max_le (D : ℝ) (hD : (R:ℝ)≤D)
    (f : ShiftedEnvironment dfix R→ℝ)
    (hf : Measurable[finiteLineSigma dfix R D] f)
    (h₂ : MemLp f 2 (shiftedEnvironmentLaw R dfix))
    (S : ℝ≥0) (hS : 0<S) :
    (∫⁻ q : ShiftedWalkSpace dfix R,
      occupationRunningSquare
        (fun x => f (shiftedTranslate x (q.1.1,q.2))-(∫ w,f w ∂shiftedEnvironmentLaw R dfix))
        S q.1.2 ∂shiftedAnnealedLaw dfix R) ≤
      ENNReal.ofReal (107136*(S:ℝ)*D^2*(1+Real.log (1+(S:ℝ)/D^2))*‖h₂.toLp f‖^2) := by
  classical
  have hR : 1≤(R:ℝ) := by exact_mod_cast NeZero.pos R
  have hD1 := hR.trans hD
  have hm : Measurable f := hf.mono (finiteLineSigma_le R D) le_rfl
  let a : CellShift R→ℝ := fun θ=>∫ ω,f (ω,θ) ∂environmentLaw dfix
  let m : ℝ := ∫ w,f w ∂shiftedEnvironmentLaw R dfix
  let A : ShiftedEnvironment dfix R→ℝ := fun w=>a w.2
  let f₀ : ShiftedEnvironment dfix R→ℝ := fun w=>f w-A w
  let f₁ : ShiftedEnvironment dfix R→ℝ := fun w=>a w.2-m
  have hA : MemLp A 2 (shiftedEnvironmentLaw R dfix) := memLp_shiftOnly a
  have h₀ : MemLp f₀ 2 (shiftedEnvironmentLaw R dfix) := h₂.sub hA
  have h₁ : MemLp f₁ 2 (shiftedEnvironmentLaw R dfix) := memLp_shiftOnly (fun θ=>a θ-m)
  have hm₀ : Measurable[finiteLineSigma dfix R D] f₀ :=
    hf.sub ((measurable_of_countable a).comp (measurable_finiteLine_phase R D))
  have hc₀ (θ : CellShift R) : ∫ ω,f₀ (ω,θ) ∂environmentLaw dfix=0 := by
    have hi : Integrable (fun ω=>f (ω,θ)) (environmentLaw dfix) :=
      (memLp_shifted_section f hm h₂ θ).integrable (by norm_num)
    change (∫ ω,f (ω,θ)-a θ ∂environmentLaw dfix)=0
    rw [integral_sub hi (integrable_const _),integral_const]
    simp [a]
  have he : (∫ w,A w ∂shiftedEnvironmentLaw R dfix)=m := by
    have hI := hA.integrable (by norm_num)
    rw [shiftedEnvironmentLaw,integral_prod_symm _ hI]
    simp [A,integral_const]
    exact (integral_prod_symm _ (h₂.integrable (by norm_num))).symm
  have hs : ∑ θ : CellShift R,(a θ-m)=0 := by
    have ht : m=(R:ℝ)⁻¹^3*∑ θ,a θ := by
      dsimp only [m]
      rw [shiftedEnvironmentLaw,integral_prod_symm _ (h₂.integrable (by norm_num)),integral_cellShift]
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card_cellShift,ht]
    push_cast
    have hR0 : (R:ℝ)≠0 := by positivity
    field_simp
    ring
  have horth := inner_centered_shiftOnly_eq_zero f₀ h₀ hc₀ a
  have hn₀ : ‖h₀.toLp f₀‖^2+‖hA.toLp A‖^2=‖h₂.toLp f‖^2 := by
    have heq : f₀+A=f := by funext w; simp [f₀]
    have h := norm_sq_centered_split f₀ A h₀ hA horth
    have heqLp := (h₀.add hA).toLp_congr h₂ (Filter.EventuallyEq.of_eq heq)
    rw [heqLp] at h
    exact h.symm
  let const : ShiftedEnvironment dfix R→ℝ := fun _=>m
  have hconst : MemLp const 2 (shiftedEnvironmentLaw R dfix) := memLp_const m
  have horth₁ : ⟪h₁.toLp f₁,hconst.toLp const⟫=0 := by
    rw [inner_shifted_toLp_eq_integral]
    change (∫ w,(A w-m)*m ∂shiftedEnvironmentLaw R dfix)=0
    rw [integral_mul_const,integral_sub (hA.integrable (by norm_num)) (integrable_const _),
      he,integral_const]
    simp
  have hn₁ : ‖h₁.toLp f₁‖^2+‖hconst.toLp const‖^2=‖hA.toLp A‖^2 := by
    have heq : f₁+const=A := by funext w; simp [f₁,const,A]
    have h := norm_sq_centered_split f₁ const h₁ hconst horth₁
    have heqLp := (h₁.add hconst).toLp_congr hA (Filter.EventuallyEq.of_eq heq)
    rw [heqLp] at h
    exact h.symm
  have hb₀ := lintegral_shifted_finiteLine_centered_max_le D hD1 f₀ hm₀ h₀ hc₀ S hS
  have hb₁ :
      (∫⁻ q : ShiftedWalkSpace dfix R,occupationRunningSquare
        (fun x=>f₁ (shiftedTranslate x (q.1.1,q.2))) S q.1.2 ∂shiftedAnnealedLaw dfix R)≤
        ENNReal.ofReal (1296*(S:ℝ)*(R:ℝ)^2*‖h₁.toLp f₁‖^2) := by
    rw [← lintegral_congr_ae (ae_shifted_occupationRunningSquare_congr h₁.coeFn_toLp S)]
    refine (lintegral_shifted_occupationRunningSquare_resolvent_le (h₁.toLp f₁) S hS).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have h := inner_shiftedEnvResolvent_shiftOnly_le (fun θ=>a θ-m) hs h₁ (inv_pos.2 (show (0:ℝ)<S from hS))
    calc
      _ ≤ 72*(S:ℝ)*(18*(R:ℝ)^2*‖h₁.toLp f₁‖^2) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  let B₀ := fun q : ShiftedWalkSpace dfix R=>occupationRunningSquare
    (fun x=>f₀ (shiftedTranslate x (q.1.1,q.2))) S q.1.2
  let B₁ := fun q : ShiftedWalkSpace dfix R=>occupationRunningSquare
    (fun x=>f₁ (shiftedTranslate x (q.1.1,q.2))) S q.1.2
  have hB₀ : Measurable B₀ := measurable_shifted_occupationRunningSquare f₀
    (hm₀.mono (finiteLineSigma_le R D) le_rfl) S
  have hsum (w : ShiftedEnvironment dfix R) : f w-m=f₀ w+f₁ w := by dsimp [f₀,f₁,A]; ring
  have hpos : 0≤Real.log (1+(S:ℝ)/D^2) :=
    Real.log_nonneg (by linarith [show 0≤(S:ℝ)/D^2 by positivity])
  have hbound₀ : ‖h₀.toLp f₀‖^2≤‖h₂.toLp f‖^2 := by linarith [sq_nonneg ‖hA.toLp A‖]
  have hbound₁ : ‖h₁.toLp f₁‖^2≤‖h₂.toLp f‖^2 := by
    linarith [sq_nonneg ‖h₀.toLp f₀‖,sq_nonneg ‖hconst.toLp const‖]
  simp_rw [show ∀ w : ShiftedEnvironment dfix R,f w-(∫ w,f w ∂shiftedEnvironmentLaw R dfix)=f₀ w+f₁ w from hsum]
  calc
    _ ≤ ∫⁻ q,2*B₀ q+2*B₁ q ∂shiftedAnnealedLaw dfix R :=
      lintegral_mono fun q=>occupationRunningSquare_add_le _ _ _ _
    _ = 2*(∫⁻ q,B₀ q ∂shiftedAnnealedLaw dfix R)+2*(∫⁻ q,B₁ q ∂shiftedAnnealedLaw dfix R) := by
      rw [lintegral_add_left (f:=fun q=>(2:ℝ≥0∞)*B₀ q) (measurable_const.mul hB₀),lintegral_const_mul' _ _ (by norm_num),
        lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 2*ENNReal.ofReal (52272*(S:ℝ)*D^2*(1+Real.log (1+(S:ℝ)/D^2))*‖h₀.toLp f₀‖^2)+
        2*ENNReal.ofReal (1296*(S:ℝ)*(R:ℝ)^2*‖h₁.toLp f₁‖^2) :=
      add_le_add (mul_le_mul_right hb₀ _) (mul_le_mul_right hb₁ _)
    _ = ENNReal.ofReal (2*(52272*(S:ℝ)*D^2*(1+Real.log (1+(S:ℝ)/D^2))*‖h₀.toLp f₀‖^2)+
        2*(1296*(S:ℝ)*(R:ℝ)^2*‖h₁.toLp f₁‖^2)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ 2*(52272*(S:ℝ)*D^2*(1+Real.log (1+(S:ℝ)/D^2))*‖h₂.toLp f‖^2)+
              2*(1296*(S:ℝ)*D^2*(1+Real.log (1+(S:ℝ)/D^2))*‖h₂.toLp f‖^2) := by
          apply add_le_add
          · gcongr
          · have hfac : (R:ℝ)^2≤D^2*(1+Real.log (1+(S:ℝ)/D^2)) :=
              ((sq_le_sq₀ (by positivity) (by linarith)).mpr hD).trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
            rw [show 1296*(S:ℝ)*D^2*(1+Real.log (1+(S:ℝ)/D^2))*‖h₂.toLp f‖^2=
                1296*(S:ℝ)*(D^2*(1+Real.log (1+(S:ℝ)/D^2)))*‖h₂.toLp f‖^2 by ring]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hfac (by positivity)) hbound₁ (sq_nonneg _) (by positivity)) (by norm_num)
        _ = _ := by ring

end OrientedLines
