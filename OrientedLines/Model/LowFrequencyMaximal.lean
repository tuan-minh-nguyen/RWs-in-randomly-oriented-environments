module
public import OrientedLines.Model.CurrentEighthMoment
public import OrientedLines.Model.LowFrequencyResolvent
public import OrientedLines.Model.AdditiveMaximal

/-! # The maximal low-frequency drift estimate -/
@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter Set AddCircle
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis
variable {dfix : ℕ}

private theorem walkOccupation_pow_eight_le (f : Lattice→ℝ) (t : ℝ≥0) (z : WalkSpace)
    (hg : GoodGaps z.1) :
    (walkOccupation f t z)^8≤(t:ℝ)^7*walkOccupation (fun x=>(f x)^8) t z := by
  have h1 := walkOccupation_sq_le f t z hg
  have h2 := walkOccupation_sq_le (fun x=>(f x)^2) t z hg
  have h3 := walkOccupation_sq_le (fun x=>(f x)^4) t z hg
  have he1 : (fun x : Lattice=>((f x)^2)^2)=fun x=>(f x)^4 := by funext x; ring
  have he2 : (fun x : Lattice=>((f x)^4)^2)=fun x=>(f x)^8 := by funext x; ring
  rw [he1] at h2
  rw [he2] at h3
  calc
    _ = ((walkOccupation f t z)^2)^4 := by ring
    _ ≤ ((t:ℝ)*walkOccupation (fun x=>(f x)^2) t z)^4 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 4
    _ = (t:ℝ)^4*((walkOccupation (fun x=>(f x)^2) t z)^2)^2 := by ring
    _ ≤ (t:ℝ)^4*((t:ℝ)*walkOccupation (fun x=>(f x)^4) t z)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h2 2) (by positivity)
    _ = (t:ℝ)^6*(walkOccupation (fun x=>(f x)^4) t z)^2 := by ring
    _ ≤ (t:ℝ)^6*((t:ℝ)*walkOccupation (fun x=>(f x)^8) t z) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

theorem lintegral_occupationRunningSquare_pow_four_le (f : Environment dfix→ℝ)
    (hf : Measurable f) (S : ℝ≥0) :
    (∫⁻ q : Environment dfix×WalkSpace,
      (occupationRunningSquare (fun x=>f (translate x q.1)) S q.2)^4 ∂annealedLaw dfix 0)≤
      (S:ℝ≥0∞)^8*∫⁻ ω,ENNReal.ofReal ((f ω)^8) ∂environmentLaw dfix := by
  have hpoint : ∀ᵐ q : Environment dfix×WalkSpace ∂annealedLaw dfix 0,
      (occupationRunningSquare (fun x=>f (translate x q.1)) S q.2)^4≤
      (S:ℝ≥0∞)^7*ENNReal.ofReal
        (walkOccupation (fun x=>(f (translate x q.1))^8) S q.2) := by
    filter_upwards [ae_good_annealed dfix 0] with q hg
    unfold occupationRunningSquare
    rw [ENNReal.iSup_pow]
    apply iSup_le
    intro t
    rw [←ENNReal.ofReal_pow (sq_nonneg _),←pow_mul]
    have h := walkOccupation_pow_eight_le (fun x=>f (translate x q.1)) t.1 q.2 hg
    let g := fun x => (f (translate x q.1))^8
    have hnon : 0≤walkOccupation g t.1 q.2 := by
      simpa only [walkOccupation_zero] using walkOccupation_mono g (fun _=>by positivity)
        (show (0:ℝ≥0)≤t.1 from bot_le) q.2
    have hmono := walkOccupation_mono g (fun _=>by positivity) t.2 q.2
    refine (ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul
      (pow_le_pow_left₀ t.1.coe_nonneg (show (t.1:ℝ)≤S from t.2) 7) hmono hnon (by positivity)))).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow S.coe_nonneg,ENNReal.ofReal_coe_nnreal]
  refine (lintegral_mono_ae hpoint).trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top),
    lintegral_annealed_stationaryOccupation (fun ω=>(f ω)^8) (hf.pow_const 8) (fun _=>by positivity) S]
  ring

theorem occupationRunningSquare_add_pow_four_le (f g : Lattice→ℝ) (S : ℝ≥0) (z : WalkSpace) :
    (occupationRunningSquare (fun x=>f x+g x) S z)^4≤
      256*((occupationRunningSquare f S z)^4+(occupationRunningSquare g S z)^4) := by
  refine (pow_le_pow_left' (occupationRunningSquare_add_le f g S z) 4).trans ?_
  have h := ennreal_add_pow_four_le (2*occupationRunningSquare f S z) (2*occupationRunningSquare g S z)
  refine h.trans_eq ?_
  ring

private theorem abs_pow_eight_eq (x : ℝ) : |x|^8=x^8 := by
  rw [show (8:ℕ)=2*4 by norm_num,pow_mul,pow_mul,sq_abs]

private theorem lintegral_pow_eight_le_of_moment (f : Environment dfix→ℝ)
    (hf : MemLp f 8 (environmentLaw dfix)) (B : ℝ)
    (h : (∫ ω,|f ω|^8 ∂environmentLaw dfix)≤B) :
    (∫⁻ ω,ENNReal.ofReal ((f ω)^8) ∂environmentLaw dfix)≤ENNReal.ofReal B := by
  have hi : Integrable (fun ω=>(f ω)^8) (environmentLaw dfix) := by
    simpa only [Real.norm_eq_abs,abs_pow_eight_eq] using hf.integrable_norm_pow (by decide : (8:ℕ)≠0)
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _=>by positivity)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [abs_pow_eight_eq] using h)


private theorem single_le_transverse_sum (f : Axis→ℝ) (hf : ∀ j,0≤f j) (i j : Axis)
    (hz : f i=0) : f j≤∑ l : {l : Axis // l≠i},f l.1 := by
  classical
  by_cases hj : j=i
  · rw [hj,hz]
    exact Finset.sum_nonneg fun _ _=>hf _
  · exact Finset.single_le_sum (f:=fun l : {l : Axis // l≠i}=>f l.1)
      (fun l _=>hf l.1) (Finset.mem_univ (⟨j,hj⟩ : {l : Axis // l≠i}))

private theorem gradient_norm_sq_le_transverse_sum (h : EnvL2 dfix) (i j : Axis)
    (hz : transLp (unitVec i) h-h=0) :
    ‖transLp (unitVec j) h-h‖^2≤∑ l : {l : Axis // l≠i},‖transLp (unitVec l.1) h-h‖^2 := by
  apply single_le_transverse_sum (fun l=>‖transLp (unitVec l) h-h‖^2) (fun _=>sq_nonneg _) i j
  rw [hz,norm_zero]
  norm_num

local instance positivePeriodLowMax : Fact (0<2*Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 500000 in
/-- The resolvent's eighth moments in the exact form needed by the
continuous-time low-frequency drift estimate. -/
theorem lowFrequency_resolvent_eighth_bounds (i : OrientedAxis dfix)
    {a lam : ℝ} (ha : 0<a) (hlam : 0<lam) :
    let K := ballComplCutoff (T:=2*Real.pi)
      (fun _ : {j : Axis // j≠i.1}=>by norm_num : ∀ _ : {j : Axis // j≠i.1},0<(1/2:ℝ))
      (Real.sqrt_pos.2 ha)
    let h := resolvent hlam (realPartLp (lowFreqDrift i K))
    (∫⁻ ω,ENNReal.ofReal ((h ω)^8) ∂environmentLaw dfix)≤
      ENNReal.ofReal (2*Real.exp (1/2)*(8:ℕ).factorial*(16/Real.pi*lam⁻¹)^4) ∧
    ∀ j : Axis,(∫⁻ ω,ENNReal.ofReal ((gradient j h ω)^8) ∂environmentLaw dfix)≤
      ENNReal.ofReal (2*Real.exp (1/2)*(8:ℕ).factorial*(4/Real.pi*Real.log (1+a/lam))^4) := by
  classical
  let K := ballComplCutoff (T:=2*Real.pi)
      (fun _ : {j : Axis // j≠i.1}=>by norm_num : ∀ _ : {j : Axis // j≠i.1},0<(1/2:ℝ))
      (Real.sqrt_pos.2 ha)
  let h := resolvent hlam (realPartLp (lowFreqDrift i K))
  have hH : MemLp h 8 (environmentLaw dfix) := memLp_resolvent_lowFreqDrift i K hlam 8
  have hHn : ‖h‖^2≤16/Real.pi*lam⁻¹ := norm_sq_resolvent_lowFreqDrift_le i hlam ha
  have hsum : (∑ j : {j : Axis // j≠i.1},‖transLp (unitVec j.1) h-h‖^2)≤
      4/Real.pi*Real.log (1+a/lam) := sum_norm_sq_resolvent_lowFreqDrift_gradient_le i hlam ha
  have hz : transLp (unitVec i.1) h-h=0 := by
    dsimp [h]
    rw [resolvent_lowFreqDrift_gradient_eq,transversePart_unitVec_self,charMul_zero,sub_self,
      multiplierField_zero_fixed,map_zero]
  constructor
  · apply lintegral_pow_eight_le_of_moment h hH
    refine (integral_abs_resolvent_lowFreqDrift_pow_le i K hlam (by decide : (8:ℕ)≠0)).trans ?_
    rw [show ‖h‖^8=(‖h‖^2)^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hHn 4) (by positivity)
  · intro j
    let g := transLp (unitVec j) h-h
    have hg : MemLp g 8 (environmentLaw dfix) := memLp_resolvent_lowFreqDrift_gradient i K hlam j 8
    have he : g=ᵐ[environmentLaw dfix] gradient j h := by
      filter_upwards [Lp.coeFn_sub (transLp (unitVec j) h) h,coeFn_transLp (unitVec j) h] with ω h1 h2
      dsimp only [g]
      rw [h1,Pi.sub_apply,h2]
      rfl
    rw [←lintegral_congr_ae (he.mono fun ω hw=>congrArg (fun x : ℝ=>ENNReal.ofReal (x^8)) hw)]
    apply lintegral_pow_eight_le_of_moment g hg
    have hgn : ‖g‖^2≤4/Real.pi*Real.log (1+a/lam) :=
      (gradient_norm_sq_le_transverse_sum h i.1 j hz).trans hsum
    refine (integral_abs_resolvent_lowFreqDrift_gradient_pow_le i K hlam j (by decide : (8:ℕ)≠0)).trans ?_
    rw [show ‖g‖^8=(‖g‖^2)^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hgn 4) (by positivity)


/-- The eighth-power resolvent maximal estimate, conditional only on the
actual eighth moments of the resolvent and its gradients. -/
theorem lintegral_occupationRunningSquare_resolvent_pow_four_le (f : EnvL2 dfix)
    (S : ℝ≥0) (hS : 1≤(S:ℝ)) (A B : ℝ≥0∞)
    (h8 : MemLp (resolvent (inv_pos.2 (show 0<(S:ℝ) by linarith)) f) 8 (environmentLaw dfix))
    (hA : (∫⁻ ω,ENNReal.ofReal (((resolvent (inv_pos.2 (show 0<(S:ℝ) by linarith)) f) ω)^8)
      ∂environmentLaw dfix)≤A)
    (hB : ∀ j : Axis,(∫⁻ ω,ENNReal.ofReal ((gradient j
      (resolvent (inv_pos.2 (show 0<(S:ℝ) by linarith)) f) ω)^8) ∂environmentLaw dfix)≤B) :
    (∫⁻ q : Environment dfix×WalkSpace,
      (occupationRunningSquare (fun x=>f (translate x q.1)) S q.2)^4 ∂annealedLaw dfix 0)≤
      256*(A+16*(3^4+6^4)*ENNReal.ofReal (8*(168:ℝ)^4*Real.exp 7*(S:ℝ)^4)*36*B) := by
  let lam := (S:ℝ)⁻¹
  have hpos : 0<(S:ℝ) := by linarith
  have hlam : 0<lam := inv_pos.2 hpos
  let h := resolvent hlam f
  let G := fun ω : Environment dfix=>lam*h ω
  let V := fun i (ω : Environment dfix)=>gradient i h ω/2
  let D := fun ω : Environment dfix=>∑ i : Axis,adjGradient i (V i) ω
  have hh : Measurable (h : Environment dfix→ℝ) := (Lp.stronglyMeasurable h).measurable
  have hG : Measurable G := hh.const_mul _
  have hV i : Measurable (V i) := (measurable_gradient i hh).div_const _
  have hVI i : MemLp (V i) 8 (environmentLaw dfix) := by
    have hgrad := (h8.comp_measurePreserving (measurePreserving_translate (unitVec i))).sub h8
    simpa [V,gradient,div_eq_mul_inv,mul_comm] using hgrad.const_mul (2:ℝ)⁻¹
  have hVK i : (∫⁻ ω,ENNReal.ofReal ((V i ω)^8) ∂environmentLaw dfix)≤B := by
    refine (lintegral_mono (g:=fun ω=>ENNReal.ofReal ((gradient i h ω)^8)) fun ω=>ENNReal.ofReal_le_ofReal ?_).trans (hB i)
    unfold V
    rw [div_pow]
    exact div_le_self (by positivity) (by norm_num)
  have hD : Measurable D := Finset.measurable_sum _ fun i _=>measurable_adjGradient i (hV i)
  have hsplit : (f : Environment dfix→ℝ)=ᵐ[environmentLaw dfix] fun ω=>G ω+D ω := ae_resolvent_split hlam f
  rw [lintegral_congr_ae ((ae_annealed_occupationRunningSquare_congr hsplit S).mono fun q hq=>congrArg (fun x : ℝ≥0∞=>x^4) hq)]
  let X := fun q : Environment dfix×WalkSpace=>
    (occupationRunningSquare (fun x=>G (translate x q.1)) S q.2)^4
  let Y := fun q : Environment dfix×WalkSpace=>
    (occupationRunningSquare (fun x=>D (translate x q.1)) S q.2)^4
  have hX : Measurable X := (measurable_annealed_occupationRunningSquare G hG S).pow_const 4
  have hx : (∫⁻ q,X q ∂annealedLaw dfix 0)≤A := by
    refine (lintegral_occupationRunningSquare_pow_four_le G hG S).trans ?_
    have he ω : ENNReal.ofReal ((G ω)^8)=ENNReal.ofReal (lam^8)*ENNReal.ofReal ((h ω)^8) := by
      unfold G
      rw [mul_pow,ENNReal.ofReal_mul (by positivity)]
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←mul_assoc,←ENNReal.ofReal_coe_nnreal,
      ←ENNReal.ofReal_pow S.coe_nonneg,←ENNReal.ofReal_mul (by positivity)]
    have he' : (S:ℝ)^8*lam^8=1 := by dsimp [lam]; field_simp
    rw [he',ENNReal.ofReal_one,one_mul]
    exact hA
  have hy : (∫⁻ q,Y q ∂annealedLaw dfix 0)≤
      16*(3^4+6^4)*ENNReal.ofReal (8*(168:ℝ)^4*Real.exp 7*(S:ℝ)^4)*36*B :=
    lintegral_currentDivergenceRunningSquare_pow_four_le V hV hVI B hVK S hS
  calc
    _ ≤ ∫⁻ q,256*(X q+Y q) ∂annealedLaw dfix 0 := lintegral_mono fun q=>
      occupationRunningSquare_add_pow_four_le _ _ S q.2
    _ = 256*((∫⁻ q,X q ∂annealedLaw dfix 0)+(∫⁻ q,Y q ∂annealedLaw dfix 0)) := by
      rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left hX]
    _ ≤ _ := by gcongr


set_option maxHeartbeats 500000 in
/-- The low-frequency drift maximal eighth moment (v8), with a squared cutoff
radius a > 0. The bound is uniform in the oriented axis and time horizon. -/
theorem exists_lowFrequency_drift_maximal_bound :
    ∃ C : ℝ,0<C ∧ ∀ (i : OrientedAxis dfix) {a : ℝ} (ha : 0<a)
        (S : ℝ≥0) (hS : 1≤(S:ℝ)),
      let K := ballComplCutoff (T:=2*Real.pi)
        (fun _ : {j : Axis // j≠i.1}=>by norm_num : ∀ _ : {j : Axis // j≠i.1},0<(1/2:ℝ))
        (Real.sqrt_pos.2 ha)
      let v := realPartLp (lowFreqDrift i K)
      (∫⁻ q : Environment dfix×WalkSpace,
        (occupationRunningSquare (fun x=>v (translate x q.1)) S q.2)^4 ∂annealedLaw dfix 0)≤
        ENNReal.ofReal (C*(S:ℝ)^4*(1+Real.log (1+a*S))^4) := by
  let D0 : ℝ := 2*Real.exp (1/2)*(8:ℕ).factorial*(16/Real.pi)^4
  let D1 : ℝ := 2*Real.exp (1/2)*(8:ℕ).factorial*(4/Real.pi)^4
  let D2 : ℝ := 16*(3^4+6^4)*8*(168:ℝ)^4*Real.exp 7*36*D1
  have h0 : 0<D0 := by dsimp [D0]; positivity
  have h1 : 0<D1 := by dsimp [D1]; positivity
  have h2 : 0<D2 := by dsimp [D2]; positivity
  refine ⟨256*(D0+D2),by positivity,?_⟩
  intro i a ha S hS
  let K := ballComplCutoff (T:=2*Real.pi)
        (fun _ : {j : Axis // j≠i.1}=>by norm_num : ∀ _ : {j : Axis // j≠i.1},0<(1/2:ℝ))
        (Real.sqrt_pos.2 ha)
  let v := realPartLp (lowFreqDrift i K)
  let lam := (S:ℝ)⁻¹
  have hpos : 0<(S:ℝ) := by linarith
  have hlam : 0<lam := inv_pos.2 hpos
  let h := resolvent hlam v
  let L := Real.log (1+a*(S:ℝ))
  have hL : 0≤L := Real.log_nonneg (by linarith [mul_nonneg ha.le S.coe_nonneg])
  let A := ENNReal.ofReal (D0*(S:ℝ)^4)
  let B := ENNReal.ofReal (D1*L^4)
  have hm := lowFrequency_resolvent_eighth_bounds i ha hlam
  have hA : (∫⁻ ω,ENNReal.ofReal ((h ω)^8) ∂environmentLaw dfix)≤A := by
    refine hm.1.trans_eq ?_
    unfold A D0 lam
    rw [inv_inv,mul_pow]
    congr 1
    ring
  have hB (j : Axis) : (∫⁻ ω,ENNReal.ofReal ((gradient j h ω)^8) ∂environmentLaw dfix)≤B := by
    refine (hm.2 j).trans_eq ?_
    unfold B D1 L lam
    rw [div_eq_mul_inv a,inv_inv,mul_pow]
    congr 1
    ring
  have h8 : MemLp h 8 (environmentLaw dfix) := memLp_resolvent_lowFreqDrift i K hlam 8
  have hbnd := lintegral_occupationRunningSquare_resolvent_pow_four_le v S hS A B h8 hA hB
  change (∫⁻ q : Environment dfix×WalkSpace,
        (occupationRunningSquare (fun x=>v (translate x q.1)) S q.2)^4 ∂annealedLaw dfix 0)≤_
  refine hbnd.trans ?_
  have hB' : 16*(3^4+6^4)*ENNReal.ofReal (8*(168:ℝ)^4*Real.exp 7*(S:ℝ)^4)*36*B =
      ENNReal.ofReal (D2*(S:ℝ)^4*L^4) := by
    rw [show (16*(3^4+6^4):ℝ≥0∞)=ENNReal.ofReal (16*(3^4+6^4):ℝ) by norm_num,
      show (36:ℝ≥0∞)=ENNReal.ofReal 36 by norm_num,show B=ENNReal.ofReal (D1*L^4) from rfl,
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold D2
    ring
  rw [hB',show A=ENNReal.ofReal (D0*(S:ℝ)^4) from rfl,
    ←ENNReal.ofReal_add (by positivity) (by positivity),
    show (256:ℝ≥0∞)=ENNReal.ofReal 256 by norm_num,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change 256*(D0*(S:ℝ)^4+D2*(S:ℝ)^4*L^4)≤256*(D0+D2)*(S:ℝ)^4*(1+L)^4
  rw [show 256*(D0+D2)*(S:ℝ)^4*(1+L)^4=256*((D0+D2)*(S:ℝ)^4*(1+L)^4) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hL1 : 1≤(1+L)^4 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (by linarith : 1≤1+L) 4
  have hL2 : L^4≤(1+L)^4 := pow_le_pow_left₀ hL (by linarith) 4
  calc
    _ ≤ D0*(S:ℝ)^4*(1+L)^4+D2*(S:ℝ)^4*(1+L)^4 := by
      apply add_le_add
      · exact le_mul_of_one_le_right (by positivity) hL1
      · exact mul_le_mul_of_nonneg_left hL2 (by positivity)
    _ = _ := by ring


/-- The manuscript's (v8) for the actual annealed continuous-time walk,
written as the eighth power over the whole time interval. -/
theorem exists_lowFrequency_drift_v8 :
    ∃ C : ℝ,0<C ∧ ∀ (i : OrientedAxis dfix) {R : ℝ} (hR : 0<R)
        (S : ℝ≥0) (hS : 1≤(S:ℝ)),
      let K := ballComplCutoff (T:=2*Real.pi)
        (fun _ : {j : Axis // j≠i.1}=>by norm_num : ∀ _ : {j : Axis // j≠i.1},0<(1/2:ℝ))
        (inv_pos.2 hR)
      let v := realPartLp (lowFreqDrift i K)
      (∫⁻ q : Environment dfix×WalkSpace,
        ⨆ t : Set.Iic S,ENNReal.ofReal ((walkOccupation (fun x=>v (translate x q.1)) t.1 q.2)^8)
        ∂annealedLaw dfix 0)≤ENNReal.ofReal (C*(S:ℝ)^4*(1+Real.log (1+S/R^2))^4) := by
  obtain ⟨C,hC,h⟩ := exists_lowFrequency_drift_maximal_bound (dfix:=dfix)
  refine ⟨C,hC,?_⟩
  intro i R hR S hS
  have ha : 0<(R^2)⁻¹ := inv_pos.2 (sq_pos_of_pos hR)
  have hsqrt : Real.sqrt (R^2)⁻¹=R⁻¹ := by rw [Real.sqrt_inv,Real.sqrt_sq hR.le]
  have hk : ballComplCutoff (T:=2*Real.pi)
      (fun _ : {j : Axis // j≠i.1}=>by norm_num : ∀ _ : {j : Axis // j≠i.1},0<(1/2:ℝ))
        (Real.sqrt_pos.2 ha)=
      ballComplCutoff (T:=2*Real.pi)
      (fun _ : {j : Axis // j≠i.1}=>by norm_num : ∀ _ : {j : Axis // j≠i.1},0<(1/2:ℝ))
        (inv_pos.2 hR) := by
    congr 1
  have hh := h i ha S hS
  dsimp only at hh ⊢
  rw [hk,show (R^2)⁻¹*(S:ℝ)=S/R^2 by ring] at hh
  simp only [occupationRunningSquare,ENNReal.iSup_pow,←ENNReal.ofReal_pow (sq_nonneg _),←pow_mul] at hh
  exact hh

end OrientedLines
