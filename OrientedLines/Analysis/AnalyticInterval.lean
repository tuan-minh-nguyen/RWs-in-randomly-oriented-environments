module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Quantitative continuation from a real interval -/

@[expose] public section
open Set Metric Complex
open scoped Topology
namespace OrientedLines.Analysis

private noncomputable def halfDiskPolynomial (z : ℂ) : ℂ := (1+Complex.I*z)^2

private theorem halfDiskPolynomial_re (z : ℂ) :
    (halfDiskPolynomial z).re=(1-z.im)^2-z.re^2 := by
  simp [halfDiskPolynomial,pow_two,Complex.mul_re,Complex.mul_im]
  ring

private theorem norm_sq_complex (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

/-- A small bound on the diameter of the upper unit half disk gives a
power bound on a disk strictly inside that half disk. -/
theorem norm_le_on_halfDisk {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 1))
    {ε : ℝ} (hε : 0<ε) (hε₁ : ε≤1)
    (hb : ∀ z : ℂ, ‖z‖≤1 → ‖f z‖≤1)
    (hl : ∀ x : ℝ, |x|≤1 → ‖f (x:ℂ)‖≤ε)
    {z : ℂ} (hz : ‖z-Complex.I/2‖≤1/8) :
    ‖f z‖≤ε^(1/8:ℝ) := by
  let U := ball (0:ℂ) 1 ∩ {z : ℂ | 0<z.im}
  let t := -Real.log ε
  have ht : 0≤t := neg_nonneg.mpr (Real.log_nonpos hε.le hε₁)
  let G := fun w : ℂ => f w*Complex.exp ((t:ℂ)*halfDiskPolynomial w)
  have hGnorm (w : ℂ) : ‖G w‖=‖f w‖*Real.exp (t*(halfDiskPolynomial w).re) := by
    change ‖f w*Complex.exp ((t:ℂ)*halfDiskPolynomial w)‖=_
    rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring_nf
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hcl : closure U⊆closedBall (0:ℂ) 1 ∩ {w | 0≤w.im} := by
    apply closure_minimal
    · intro w hw
      refine ⟨ball_subset_closedBall hw.1,?_⟩
      change 0≤w.im
      exact le_of_lt hw.2
    · exact isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im)
  have hP : Differentiable ℂ (fun w => Complex.exp ((t:ℂ)*halfDiskPolynomial w)) := by
    unfold halfDiskPolynomial
    fun_prop
  have hd : DiffContOnCl ℂ G U :=
    ⟨(hf.differentiableOn.mono inter_subset_left).mul hP.differentiableOn,
      (hf.continuousOn_ball.mono (fun _ hw => (hcl hw).1)).mul hP.continuous.continuousOn⟩
  have hfront (w : ℂ) (hw : w∈frontier U) : ‖G w‖≤1 := by
    have hwc := hcl (frontier_subset_closure hw)
    have hwn : ‖w‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hwc.1
    have hwi : 0≤w.im := hwc.2
    have hcases : w.im=0 ∨ ‖w‖=1 := by
      by_contra! h
      have hwU : w∈U := ⟨by simpa [mem_ball,dist_zero_right] using lt_of_le_of_ne hwn h.2,
        lt_of_le_of_ne hwi (Ne.symm h.1)⟩
      rw [hU.frontier_eq] at hw
      exact hw.2 hwU
    rw [hGnorm]
    rcases hcases with hwi'|hwn'
    · have hwr : w=(w.re:ℂ) := by
        apply Complex.ext <;> simp [hwi']
      have h₁ : ‖f w‖≤ε := by
        rw [hwr]
        exact hl _ ((Complex.abs_re_le_norm w).trans hwn)
      have h₂ : t*(halfDiskPolynomial w).re≤t := by
        have h₀ : (halfDiskPolynomial w).re≤1 := by
          rw [halfDiskPolynomial_re,hwi']
          nlinarith only [sq_nonneg w.re]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h₀ ht
      calc
        _ ≤ ε*Real.exp t := mul_le_mul h₁ (Real.exp_le_exp.2 h₂) (Real.exp_nonneg _) hε.le
        _ = 1 := by rw [show t= -Real.log ε by rfl,Real.exp_neg,Real.exp_log hε,mul_inv_cancel₀ (ne_of_gt hε)]
    · have h₁ : w.re^2+w.im^2=1 := by
        rw [← norm_sq_complex,hwn']; norm_num
      have h₂ : w.im≤1 := (Complex.im_le_norm _).trans hwn
      have h₃ : (halfDiskPolynomial w).re≤0 := by
        rw [halfDiskPolynomial_re]
        nlinarith only [h₁,mul_nonneg hwi (sub_nonneg.mpr h₂)]
      have h₄ : Real.exp (t*(halfDiskPolynomial w).re)≤1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht h₃)
      simpa using mul_le_mul (hb w hwn) h₄ (Real.exp_nonneg _) zero_le_one
  have hz₁ : |z.re|≤1/8 := by
    have h := (Complex.abs_re_le_norm (z-Complex.I/2)).trans hz
    simpa [Complex.sub_re,Complex.div_re] using h
  have hz₂ : |z.im-1/2|≤1/8 := by
    have h := (Complex.abs_im_le_norm (z-Complex.I/2)).trans hz
    simpa [Complex.sub_im,Complex.div_im] using h
  have hz₃ : ‖z‖≤5/8 := by
    calc
      ‖z‖ = ‖z-Complex.I/2+Complex.I/2‖ := by rw [sub_add_cancel]
      _ ≤ ‖z-Complex.I/2‖+‖Complex.I/2‖ := norm_add_le _ _
      _ ≤ 5/8 := by rw [norm_div,Complex.norm_I]; norm_num; linarith only [hz]
  have hzU : z∈U := ⟨by
      rw [mem_ball,dist_zero_right]; linarith only [hz₃],
      by change 0<z.im; have h := (abs_le.mp hz₂).1; linarith only [h]⟩
  have hbG := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset (show U⊆ball (0:ℂ) 1 from inter_subset_left)) hd hfront (subset_closure hzU)
  rw [hGnorm] at hbG
  have hRe : 1/8≤(halfDiskPolynomial z).re := by
    have hr := abs_le.mp hz₁
    have hi := abs_le.mp hz₂
    rw [halfDiskPolynomial_re]
    nlinarith only [hr.1,hr.2,hi.1,hi.2,
      mul_nonneg (sub_nonneg.mpr hr.2) (show 0≤z.re+1/8 by linarith only [hr.1]),
      mul_nonneg (show 0≤1-z.im-3/8 by linarith only [hi.2])
        (show 0≤1-z.im+3/8 by linarith only [hi.2])]
  have hp : ‖f z‖*Real.exp (t/8)≤1 := by
    apply le_trans _ hbG
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left hRe ht
      linarith only [this])) (norm_nonneg _)
  have hh := (le_div_iff₀ (Real.exp_pos (t/8))).2 hp
  rw [one_div,← Real.exp_neg] at hh
  have he : -(t/8)=Real.log ε*(1/8:ℝ) := by dsimp [t]; ring
  rw [he] at hh
  rw [Real.rpow_def_of_pos hε]
  exact hh

private theorem annulus_exponent_bounds {r d R ε : ℝ}
    (hr : 0<r) (hrd : r<d) (hdR : d<R) (hε : 0<ε) (hε₁ : ε≤1) :
    ∃ n : ℕ, ε/r^n≤1/R^n ∧
      (d/R)^n≤(R/d)*ε^(Real.log (R/d)/Real.log (R/r)) := by
  have hd := hr.trans hrd
  have hR := hd.trans hdR
  have hlog : 0<Real.log (R/r) := Real.log_pos ((one_lt_div hr).2 (hrd.trans hdR))
  have hlog' : 0<Real.log (R/d) := Real.log_pos ((one_lt_div hd).2 hdR)
  let t := -Real.log ε/Real.log (R/r)
  have ht : 0≤t := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hε.le hε₁)) hlog.le
  let n := ⌊t⌋₊
  have hn := Nat.floor_le ht
  have hn' := Nat.lt_floor_add_one t
  change (n:ℝ)≤t at hn
  change t<(n:ℝ)+1 at hn'
  have h₁ : (R/r)^n≤ε⁻¹ := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (div_pos hR hr),← Real.exp_log (inv_pos.mpr hε),
      Real.log_inv,Real.exp_le_exp]
    have h := (le_div_iff₀ hlog).mp hn
    linarith only [h]
  have h₂ : (d/R)^(n+1)≤ε^(Real.log (R/d)/Real.log (R/r)) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (div_pos hd hR),Real.rpow_def_of_pos hε,
      Real.exp_le_exp,show d/R=(R/d)⁻¹ by rw [inv_div],Real.log_inv]
    push_cast
    have hh := mul_le_mul_of_nonneg_right hn'.le hlog'.le
    dsimp [t] at hh
    calc
      _ = -((↑n+1)*Real.log (R/d)) := by ring
      _ ≤ -(-Real.log ε / Real.log (R/r) * Real.log (R/d)) := neg_le_neg hh
      _ = _ := by ring
  refine ⟨n,?_,?_⟩
  · rw [div_le_div_iff₀ (pow_pos hr _) (pow_pos hR _)]
    rw [div_pow,le_inv_comm₀ (div_pos (pow_pos hR _) (pow_pos hr _)) hε] at h₁
    rw [inv_div] at h₁
    have hh := (le_div_iff₀ (pow_pos hR _)).mp h₁
    simpa using hh
  · rw [pow_succ] at h₂
    have hh := (le_div_iff₀ (div_pos hd hR)).2 h₂
    calc
      _ ≤ ε^(Real.log (R/d)/Real.log (R/r))/(d/R) := hh
      _ = _ := by rw [div_div_eq_mul_div]; ring

/-- A bound on a small circle propagates to an intermediate radius
by the maximum modulus principle on an annulus. -/
theorem norm_le_on_annulus {f : ℂ → ℂ} {c z : ℂ} {r R ε : ℝ}
    (hr : 0<r) (hz₁ : r<‖z-c‖) (hz₂ : ‖z-c‖<R)
    (hf : DifferentiableOn ℂ f (closedBall c R))
    (hε : 0<ε) (hε₁ : ε≤1)
    (hb : ∀ w : ℂ, ‖w-c‖=R → ‖f w‖≤1)
    (hs : ∀ w : ℂ, ‖w-c‖=r → ‖f w‖≤ε) :
    ‖f z‖≤(R/‖z-c‖)*ε^(Real.log (R/‖z-c‖)/Real.log (R/r)) := by
  have hR : 0<R := (hr.trans hz₁).trans hz₂
  obtain ⟨n,hn,hn'⟩ := annulus_exponent_bounds hr hz₁ hz₂ hε hε₁
  let U := ball c R ∩ {w : ℂ | r<‖w-c‖}
  let g := fun w : ℂ => f w/(w-c)^n
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  have hcl : closure U⊆closedBall c R ∩ {w | r≤‖w-c‖} := by
    apply closure_minimal
    · intro w hw
      refine ⟨ball_subset_closedBall hw.1,?_⟩
      change r≤‖w-c‖
      exact le_of_lt hw.2
    · exact isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop))
  have hd : DiffContOnCl ℂ g U := by
    apply DifferentiableOn.diffContOnCl
    apply (hf.mono (fun w hw => (hcl hw).1)).div (by fun_prop)
    intro w hw
    have hwr : r≤‖w-c‖ := (hcl hw).2
    exact pow_ne_zero _ (norm_pos_iff.mp (hr.trans_le hwr))
  have hfront (w : ℂ) (hw : w∈frontier U) : ‖g w‖≤1/R^n := by
    have hwc := hcl (frontier_subset_closure hw)
    have h₁ : ‖w-c‖≤R := by simpa [mem_closedBall,dist_eq_norm] using hwc.1
    have h₂ : r≤‖w-c‖ := hwc.2
    have hcases : ‖w-c‖=R ∨ ‖w-c‖=r := by
      by_contra! h
      have hwU : w∈U := ⟨by simpa [mem_ball,dist_eq_norm] using lt_of_le_of_ne h₁ h.1,
        lt_of_le_of_ne h₂ (Ne.symm h.2)⟩
      rw [hU.frontier_eq] at hw
      exact hw.2 hwU
    change ‖f w/(w-c)^n‖≤_
    rw [norm_div,norm_pow]
    rcases hcases with h|h
    · rw [h]
      exact div_le_div_of_nonneg_right (hb w h) (pow_nonneg hR.le _)
    · rw [h]
      exact (div_le_div_of_nonneg_right (hs w h) (pow_nonneg hr.le _)).trans hn
  have hzU : z∈U := ⟨by simpa [mem_ball,dist_eq_norm] using hz₂,hz₁⟩
  have hh := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset (show U⊆ball c R from inter_subset_left)) hd hfront (subset_closure hzU)
  change ‖f z/(z-c)^n‖≤_ at hh
  rw [norm_div,norm_pow] at hh
  have hm := (div_le_iff₀ (pow_pos (hr.trans hz₁) _)).mp hh
  rw [one_div,inv_mul_eq_div,← div_pow] at hm
  exact hm.trans hn'

/-- Quantitative continuation from an arbitrarily short real interval
around the origin to an interior point of the unit disk. The constants
depend only on the interval and the point. -/
theorem exists_analytic_interval_power {z : ℂ} (hz : 0<‖z‖) (hz₁ : ‖z‖<1)
    {δ : ℝ} (hδ : 0<δ) :
    ∃ s r θ C : ℝ, 0<s ∧ s<1 ∧ 0<r ∧ r≤δ ∧ 0<θ ∧ 0<C ∧
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
        (∀ w : ℂ, ‖w‖≤s → ‖f w‖≤1) →
        ∀ ε : ℝ, 0<ε → ε≤1 →
          (∀ x : ℝ, |x|≤r → ‖f (x:ℂ)‖≤ε) → ‖f z‖≤C*ε^θ := by
  let r := min δ (min ((1-‖z‖)/4) (‖z‖/4))
  let R := (‖z‖+1)/2
  let s := (‖z‖+3)/4
  let c : ℂ := (r:ℂ)*(Complex.I/2)
  have hr : 0<r := lt_min hδ (lt_min (by linarith only [hz₁]) (by positivity))
  have hr₁ : r≤(1-‖z‖)/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₂ : r≤‖z‖/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hs : 0<s := by dsimp [s]; positivity
  have hs₁ : s<1 := by dsimp [s]; linarith only [hz₁]
  have hc : ‖c‖=r/2 := by
    dsimp [c]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,norm_div,Complex.norm_I]
    norm_num
    ring
  have hR : 0<R := by dsimp [R]; positivity
  have hRs : R+‖c‖≤s := by rw [hc]; dsimp [R,s]; linarith only [hr₁,hz₁]
  have hrs : r≤s := by dsimp [s]; linarith only [hr₂]
  have hzr : r/8<‖z-c‖ := by
    have h := norm_le_insert' z c
    rw [hc] at h
    linarith only [h,hr₂,hz]
  have hzR : ‖z-c‖<R := by
    have h := norm_sub_le z c
    rw [hc] at h
    dsimp [R]
    linarith only [h,hr₁,hz₁]
  let d := ‖z-c‖
  have hd : 0<d := (by positivity : 0<r/8).trans hzr
  let θ := (1/8)*(Real.log (R/d)/Real.log (R/(r/8)))
  have hθ : 0<θ := by
    unfold θ
    apply mul_pos (by norm_num)
    exact div_pos (Real.log_pos ((one_lt_div hd).2 hzR))
      (Real.log_pos ((one_lt_div (by positivity : 0<r/8)).2 (hzr.trans hzR)))
  refine ⟨s,r,θ,R/d,hs,hs₁,hr,min_le_left _ _,hθ,div_pos hR hd,?_⟩
  intro f hf hb ε hε hε₁ hl
  let F := fun w : ℂ => f ((r:ℂ)*w)
  have hmul (w : ℂ) : ‖(r:ℂ)*w‖=r*‖w‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hF : DiffContOnCl ℂ F (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    intro w hw
    have hw' : ‖w‖≤1 := by
      simpa [mem_closedBall,dist_zero_right] using closure_ball_subset_closedBall hw
    have hm : ‖(r:ℂ)*w‖≤s := by
      rw [hmul]
      exact (mul_le_mul_of_nonneg_left hw' hr.le).trans (by simpa using hrs)
    have hmem : (r:ℂ)*w∈ball (0:ℂ) 1 := by
      rw [mem_ball,dist_zero_right]
      exact hm.trans_lt hs₁
    exact ((hf.differentiableAt (isOpen_ball.mem_nhds hmem)).comp w (by fun_prop)).differentiableWithinAt
  have hFb (w : ℂ) (hw : ‖w‖≤1) : ‖F w‖≤1 := by
    apply hb
    rw [hmul]
    exact (mul_le_mul_of_nonneg_left hw hr.le).trans (by simpa using hrs)
  have hFl (x : ℝ) (hx : |x|≤1) : ‖F (x:ℂ)‖≤ε := by
    change ‖f ((r:ℂ)*(x:ℂ))‖≤ε
    rw [← Complex.ofReal_mul]
    apply hl
    rw [abs_mul,abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left hx hr.le
  have hsmall (w : ℂ) (hw : ‖w-c‖=r/8) : ‖f w‖≤ε^(1/8:ℝ) := by
    let u := (r:ℂ)⁻¹*w
    have hr' : (r:ℂ)≠0 := by exact_mod_cast ne_of_gt hr
    have hu : u-Complex.I/2=(r:ℂ)⁻¹*(w-c) := by dsimp [u,c]; field_simp
    have hu' : ‖u-Complex.I/2‖≤1/8 := by
      rw [hu,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hw]
      field_simp
      norm_num
    have h := norm_le_on_halfDisk hF hε hε₁ hFb hFl hu'
    change ‖f ((r:ℂ)*((r:ℂ)⁻¹*w))‖≤_ at h
    simpa only [← mul_assoc,mul_inv_cancel₀ hr',one_mul] using h
  have hball (w : ℂ) (hw : w∈closedBall c R) : ‖w‖≤s := by
    have h : ‖w-c‖≤R := by simpa [mem_closedBall,dist_eq_norm] using hw
    exact (norm_le_insert' w c).trans ((add_le_add le_rfl h).trans (by simpa only [add_comm] using hRs))
  have hD : DifferentiableOn ℂ f (closedBall c R) := by
    apply hf.mono
    intro w hw
    rw [mem_ball,dist_zero_right]
    exact (hball w hw).trans_lt hs₁
  have houter (w : ℂ) (hw : ‖w-c‖=R) : ‖f w‖≤1 := hb w (hball w (by
    simp [mem_closedBall,dist_eq_norm,hw]))
  have h := norm_le_on_annulus (by positivity : 0<r/8) hzr hzR hD
    (Real.rpow_pos_of_pos hε _) (Real.rpow_le_one hε.le hε₁ (by norm_num))
    houter hsmall
  rw [← Real.rpow_mul hε.le] at h
  exact h

end OrientedLines.Analysis
