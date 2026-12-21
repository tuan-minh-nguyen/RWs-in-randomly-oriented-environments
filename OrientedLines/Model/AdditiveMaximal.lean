module
public import OrientedLines.Model.CurrentForwardBackward
public import OrientedLines.Model.LaplacianL2

/-! # The continuous-time maximal resolvent inequality -/

@[expose] public section

open MeasureTheory Set Finset Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
variable {dfix : ℕ}

/-- Cauchy-Schwarz for the occupation integral, using the exact completed
and incomplete holding times. -/
theorem walkOccupation_sq_le (f : Lattice → ℝ) (t : ℝ≥0) (z : WalkSpace)
    (hg : GoodGaps z.1) :
    (walkOccupation f t z)^2≤(t:ℝ)*walkOccupation (fun x => (f x)^2) t z := by
  let N := (realizedJumpClock z.1).count t
  let a := fun n => observedHolding t n z
  let F := fun n => f (walkState 0 z.2 n)
  have ha n : 0≤a n := by
    rw [show a n=observedHolding t n z from rfl,observedHolding_eq_gap _ _ hg]
    exact le_min (hg.positive n).le (le_max_left _ _)
  have hsum : (∑ n ∈ range (N+1),a n)=(t:ℝ) := by
    have h := walkOccupation_eq_sum_of_count_le (fun _ => (1:ℝ)) t z N le_rfl
    simpa [walkOccupation,intervalIntegral.integral_const,a] using h.symm
  rw [walkOccupation_eq_sum_of_count_le _ t z N le_rfl,
    walkOccupation_eq_sum_of_count_le _ t z N le_rfl]
  change (∑ n ∈ range (N+1),a n*F n)^2≤(t:ℝ)*∑ n ∈ range (N+1),a n*(F n)^2
  rw [← hsum]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun n _ => ha n
  · exact fun n _ => mul_nonneg (ha n) (sq_nonneg _)
  · intro n hn
    ring_nf
    rfl

theorem occupationRunningSquare_le (f : Lattice → ℝ) (S : ℝ≥0) (z : WalkSpace)
    (hg : GoodGaps z.1) :
    occupationRunningSquare f S z ≤
      (S:ℝ≥0∞)*ENNReal.ofReal (walkOccupation (fun x => (f x)^2) S z) := by
  apply iSup_le
  intro t
  have h := walkOccupation_sq_le f t.val z hg
  have hm := walkOccupation_mono (fun x => (f x)^2) (fun _ => sq_nonneg _) (show t.val≤S from t.property) z
  have hnon : 0≤walkOccupation (fun x => (f x)^2) t.val z := by
    have hh := walkOccupation_mono (fun x => (f x)^2) (fun _ => sq_nonneg _) (show (0:ℝ≥0)≤t.val from bot_le) z
    simpa only [walkOccupation_zero] using hh
  refine (ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul (show (t.val:ℝ)≤S from t.property)
    hm hnon S.coe_nonneg))).trans_eq ?_
  rw [ENNReal.ofReal_mul S.coe_nonneg,ENNReal.ofReal_coe_nnreal]

theorem measurable_annealed_occupationRunningSquare (f : Environment dfix → ℝ) (hf : Measurable f)
    (S : ℝ≥0) : Measurable (fun q : Environment dfix × WalkSpace =>
      occupationRunningSquare (fun x => f (translate x q.1)) S q.2) := by
  simp_rw [occupationRunningSquare_eq_rat]
  exact Measurable.iSup fun a => ENNReal.measurable_ofReal.comp
    ((measurable_annealed_stationaryOccupation f hf (min S (a:ℝ).toNNReal)).pow_const 2)

theorem lintegral_occupationRunningSquare_le (f : Environment dfix → ℝ) (hf : Measurable f)
    (S : ℝ≥0) :
    (∫⁻ q : Environment dfix × WalkSpace,occupationRunningSquare (fun x => f (translate x q.1))
      S q.2 ∂annealedLaw dfix 0) ≤
      (S:ℝ≥0∞)^2*∫⁻ ω,ENNReal.ofReal ((f ω)^2) ∂environmentLaw dfix := by
  have h := (ae_good_annealed dfix 0).mono fun q hg =>
    occupationRunningSquare_le (fun x => f (translate x q.1)) S q.2 hg
  refine (lintegral_mono_ae h).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_annealed_stationaryOccupation (fun ω => (f ω)^2) (hf.pow_const 2) (fun _ => sq_nonneg _) S]
  ring

theorem occupationRunningSquare_add_le (f g : Lattice → ℝ) (S : ℝ≥0) (z : WalkSpace) :
    occupationRunningSquare (fun x => f x+g x) S z≤
      2*occupationRunningSquare f S z+2*occupationRunningSquare g S z := by
  apply iSup_le
  intro t
  have he : walkOccupation (fun x => f x+g x) t.val z=
      walkOccupation f t.val z+walkOccupation g t.val z := by
    unfold walkOccupation
    exact intervalIntegral.integral_add
      ((realizedJumpClock z.1).intervalIntegrable_subordinate (f ∘ walkState 0 z.2) 0 t.val)
      ((realizedJumpClock z.1).intervalIntegrable_subordinate (g ∘ walkState 0 z.2) 0 t.val)
  rw [he]
  have hs : (walkOccupation f t.val z+walkOccupation g t.val z)^2 ≤
      2*(walkOccupation f t.val z)^2+2*(walkOccupation g t.val z)^2 := by
    nlinarith [sq_nonneg (walkOccupation f t.val z-walkOccupation g t.val z)]
  refine (ENNReal.ofReal_le_ofReal hs).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num)]
  simp only [ENNReal.ofReal_ofNat]
  gcongr
  · exact le_iSup (fun u : Set.Iic S => ENNReal.ofReal ((walkOccupation f u.val z)^2)) t
  · exact le_iSup (fun u : Set.Iic S => ENNReal.ofReal ((walkOccupation g u.val z)^2)) t

theorem ae_annealed_occupationRunningSquare_congr {f g : Environment dfix → ℝ}
    (h : f=ᵐ[environmentLaw dfix]g) (S : ℝ≥0) :
    (fun q : Environment dfix × WalkSpace => occupationRunningSquare (fun x => f (translate x q.1)) S q.2)
      =ᵐ[annealedLaw dfix 0]
    fun q => occupationRunningSquare (fun x => g (translate x q.1)) S q.2 := by
  have ha : ∀ᵐ q : Environment dfix × WalkSpace ∂annealedLaw dfix 0,
      ∀ n, f (annealedEnvAtJump n q)=g (annealedEnvAtJump n q) :=
    ae_all_iff.2 fun n =>
      (show MeasurePreserving (annealedEnvAtJump n) (annealedLaw dfix 0) (environmentLaw dfix) from
        ⟨measurable_annealedEnvAtJump n,map_annealedEnvAtJump n⟩).quasiMeasurePreserving.ae h
  filter_upwards [ha] with q hq
  unfold occupationRunningSquare
  congr 1
  funext t
  congr 2
  unfold walkOccupation
  apply intervalIntegral.integral_congr
  intro s hs
  exact hq ((realizedJumpClock q.2.1).count s)

theorem lintegral_L2_square (f : EnvL2 dfix) :
    (∫⁻ ω,ENNReal.ofReal ((f ω)^2) ∂environmentLaw dfix)=ENNReal.ofReal (‖f‖^2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).integrable_sq (Eventually.of_forall fun _ => sq_nonneg _),
    ← real_inner_self_eq_norm_sq,L2.inner_def]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by simp [pow_two]

theorem lintegral_gradient_square (f : EnvL2 dfix) (i : Axis) :
    (∫⁻ ω,ENNReal.ofReal ((gradient i f ω)^2) ∂environmentLaw dfix) =
      ENNReal.ofReal (‖transLp (unitVec i) f-f‖^2) := by
  rw [← lintegral_L2_square]
  apply lintegral_congr_ae
  filter_upwards [Lp.coeFn_sub (transLp (unitVec i) f) f,coeFn_transLp (unitVec i) f] with ω h1 h2
  rw [h1,Pi.sub_apply,h2]
  rfl

/-- The pointwise splitting of an L² resolvent, valid almost everywhere. -/
theorem ae_resolvent_split {lam : ℝ} (hlam : 0<lam) (f : EnvL2 dfix) :
    (f : Environment dfix → ℝ) =ᵐ[environmentLaw dfix]
      fun ω => lam*(resolvent hlam f) ω+
        ∑ i : Axis,adjGradient i (fun η => gradient i (resolvent hlam f) η/2) ω := by
  let h := resolvent hlam f
  have hf : lam • h+laplacianLp h=f := shiftedLaplacian_resolvent hlam f
  filter_upwards [Lp.coeFn_add (lam • h) (laplacianLp h),
    Lp.coeFn_smul lam h,coeFn_laplacianLp h] with ω ha hb hc
  rw [hf] at ha
  rw [ha,Pi.add_apply,hb,Pi.smul_apply,smul_eq_mul,hc]
  congr 1
  unfold laplacian adjGradient gradient
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [translate_translate,add_neg_cancel,translate_zero]
  ring

/-- The manuscript's (maxadd), for the unshifted stationary environment
and the actual continuous-time walk, with an explicit universal constant. -/
theorem lintegral_occupationRunningSquare_resolvent_le (f : EnvL2 dfix)
    (S : ℝ≥0) (hS : 0<S) :
    (∫⁻ q : Environment dfix × WalkSpace,
      occupationRunningSquare (fun x => f (translate x q.1)) S q.2 ∂annealedLaw dfix 0) ≤
      ENNReal.ofReal (72*(S:ℝ)*⟪f,resolvent (inv_pos.2 (show (0:ℝ)<S from hS)) f⟫) := by
  let lam := (S:ℝ)⁻¹
  have hpos : (0:ℝ)<S := hS
  have hlam : 0<lam := inv_pos.2 hpos
  let h := resolvent hlam f
  let G := fun ω : Environment dfix => lam*h ω
  let V := fun i (ω : Environment dfix) => gradient i h ω/2
  let D := fun ω : Environment dfix => ∑ i : Axis,adjGradient i (V i) ω
  have hh : Measurable (h : Environment dfix → ℝ) := (Lp.stronglyMeasurable h).measurable
  have hG : Measurable G := hh.const_mul _
  have hV i : Measurable (V i) := (measurable_gradient i hh).div_const _
  have hVI i : MemLp (V i) 2 (environmentLaw dfix) := by
    have hgrad := ((Lp.memLp h).comp_measurePreserving (measurePreserving_translate (unitVec i))).sub (Lp.memLp h)
    simpa [V,gradient,div_eq_mul_inv,mul_comm] using hgrad.const_mul (2:ℝ)⁻¹
  have hD : Measurable D := Finset.measurable_sum _ fun i _ => measurable_adjGradient i (hV i)
  have hsplit : (f : Environment dfix → ℝ)=ᵐ[environmentLaw dfix] fun ω => G ω+D ω :=
    ae_resolvent_split hlam f
  rw [lintegral_congr_ae (ae_annealed_occupationRunningSquare_congr hsplit S)]
  let A := fun q : Environment dfix × WalkSpace =>
    occupationRunningSquare (fun x => G (translate x q.1)) S q.2
  let B := fun q : Environment dfix × WalkSpace =>
    occupationRunningSquare (fun x => D (translate x q.1)) S q.2
  have hA : Measurable A := measurable_annealed_occupationRunningSquare G hG S
  have ha : (∫⁻ q,A q ∂annealedLaw dfix 0)≤ENNReal.ofReal (‖h‖^2) := by
    refine (lintegral_occupationRunningSquare_le G hG S).trans_eq ?_
    have hGsq (ω : Environment dfix) : ENNReal.ofReal ((G ω)^2) =
        ENNReal.ofReal (lam^2)*ENNReal.ofReal ((h ω)^2) := by
      rw [show (G ω)^2=lam^2*(h ω)^2 by simp [G,mul_pow],ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [hGsq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_L2_square,
      ← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_pow S.coe_nonneg,
      ← ENNReal.ofReal_mul (sq_nonneg lam),← ENNReal.ofReal_mul (sq_nonneg (S:ℝ))]
    congr 1
    dsimp [lam]
    field_simp
  have hVsq (i : Axis) :
      (∫⁻ ω,ENNReal.ofReal ((V i ω)^2) ∂environmentLaw dfix) =
        ENNReal.ofReal (1/4:ℝ)*ENNReal.ofReal (‖transLp (unitVec i) h-h‖^2) := by
    have he (ω : Environment dfix) : ENNReal.ofReal ((V i ω)^2) =
        ENNReal.ofReal (1/4:ℝ)*ENNReal.ofReal ((gradient i h ω)^2) := by
      rw [show (V i ω)^2=(1/4:ℝ)*(gradient i h ω)^2 by unfold V; ring,
        ENNReal.ofReal_mul (by norm_num)]
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_gradient_square]
  have hVsum : (∑ i : Axis, ∫⁻ ω,ENNReal.ofReal ((V i ω)^2) ∂environmentLaw dfix) =
      ENNReal.ofReal (⟪h,laplacianLp h⟫/2) := by
    simp_rw [hVsq]
    rw [← Finset.mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num : 0≤(1/4:ℝ)),inner_laplacianLp_self]
    congr 1
    ring
  have hb : (∫⁻ q,B q ∂annealedLaw dfix 0)≤
      ENNReal.ofReal (36*(S:ℝ)*⟪h,laplacianLp h⟫) := by
    refine (lintegral_currentDivergenceRunningSquare_le V hV hVI S).trans_eq ?_
    rw [hVsum,← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_ofNat 72,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤72),
      ← ENNReal.ofReal_mul (by positivity : (0:ℝ)≤72*(S:ℝ))]
    congr 1
    ring
  have he : ⟪f,h⟫=lam*‖h‖^2+⟪h,laplacianLp h⟫ := inner_resolvent hlam f
  have hfinal : 2*‖h‖^2+2*(36*(S:ℝ)*⟪h,laplacianLp h⟫)≤72*(S:ℝ)*⟪f,h⟫ := by
    rw [he]
    have hn : (S:ℝ)*lam=1 := mul_inv_cancel₀ hpos.ne'
    calc
      _ ≤ 72*‖h‖^2+72*(S:ℝ)*⟪h,laplacianLp h⟫ := by nlinarith [sq_nonneg ‖h‖]
      _ = _ := by linear_combination -72*‖h‖^2*hn
  have hpoint (q : Environment dfix × WalkSpace) :
    occupationRunningSquare (fun x => G (translate x q.1)+D (translate x q.1)) S q.2 ≤
        2*A q+2*B q := occupationRunningSquare_add_le _ _ _ _
  calc
    _ ≤ ∫⁻ q,2*A q+2*B q ∂annealedLaw dfix 0 := lintegral_mono hpoint
    _ = 2*(∫⁻ q,A q ∂annealedLaw dfix 0)+2*(∫⁻ q,B q ∂annealedLaw dfix 0) := by
      rw [lintegral_add_left (f:=fun q => (2:ℝ≥0∞)*A q) (measurable_const.mul hA),
        lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 2*ENNReal.ofReal (‖h‖^2)+2*ENNReal.ofReal (36*(S:ℝ)*⟪h,laplacianLp h⟫) := by gcongr
    _ = ENNReal.ofReal (2*‖h‖^2+2*(36*(S:ℝ)*⟪h,laplacianLp h⟫)) := by
      have hn := inner_laplacianLp_self_nonneg h
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfinal

end OrientedLines
