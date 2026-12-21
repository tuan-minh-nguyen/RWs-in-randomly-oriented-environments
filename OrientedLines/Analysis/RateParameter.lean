module

public import OrientedLines.Analysis.AnalyticInterval

/-! # The normalized rate parameter and its holomorphic comparison function -/

@[expose] public section
open Complex Metric Set
open scoped Topology
namespace OrientedLines.Analysis

noncomputable def rateRatio (ρ v : ℝ) : ℝ := (v/ρ-ρ/v)/(v/ρ+ρ/v)

noncomputable def rateAverage (ρ v : ℝ) : ℝ := (v/ρ+ρ/v)/2

theorem rateAverage_pos {ρ v : ℝ} (hρ : 0<ρ) (hv : 0<v) :
    0<rateAverage ρ v := by unfold rateAverage; positivity

theorem abs_rateRatio_lt_one {ρ v : ℝ} (hρ : 0<ρ) (hv : 0<v) :
    |rateRatio ρ v|<1 := by
  have h₁ : 0<v/ρ := div_pos hv hρ
  have h₂ : 0<ρ/v := div_pos hρ hv
  rw [rateRatio,abs_div,abs_of_pos (add_pos h₁ h₂),div_lt_one (add_pos h₁ h₂),abs_lt]
  constructor <;> linarith

theorem rateAverage_add {ρ v : ℝ} (hρ : 0<ρ) (hv : 0<v) :
    rateAverage ρ v*(1+rateRatio ρ v)=v/ρ := by
  unfold rateAverage rateRatio
  field_simp [ne_of_gt (add_pos (div_pos hv hρ) (div_pos hρ hv))]
  ring

theorem rateAverage_sub {ρ v : ℝ} (hρ : 0<ρ) (hv : 0<v) :
    rateAverage ρ v*(1-rateRatio ρ v)=ρ/v := by
  unfold rateAverage rateRatio
  field_simp [ne_of_gt (add_pos (div_pos hv hρ) (div_pos hρ hv))]
  ring

theorem rateAverage_one_le {ρ v : ℝ} (hρ : 0<ρ) (hv : 0<v) :
    1≤rateAverage ρ v := by
  have h : 0<v/ρ := div_pos hv hρ
  unfold rateAverage
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
  have hh : (v/ρ)*(ρ/v)=1 := by field_simp
  have hs := sq_nonneg (v/ρ-1)
  apply (mul_le_mul_iff_right₀ h).mp
  nlinarith only [hs,hh]

theorem rateRatio_one_nonzero {ρ : ℝ} (hρ : 1<ρ) : rateRatio ρ 1≠0 := by
  have hp : 0<ρ := zero_lt_one.trans hρ
  unfold rateRatio
  apply div_ne_zero
  · simp only [div_one]
    apply sub_ne_zero.mpr
    have hi : (1:ℝ)/ρ<1 := (div_lt_one hp).2 hρ
    exact ne_of_lt (hi.trans hρ)
  · positivity

/-- Every point of the short real interval in the normalized parameter
corresponds to a rate between half and twice the reference rate. -/
theorem exists_rateRatio_eq {ρ q : ℝ} (hρ : 0<ρ) (hq : |q|≤1/2) :
    ∃ v : ℝ, 0<v ∧ ρ/2≤v ∧ v≤2*ρ ∧ rateRatio ρ v=q := by
  have hq₁ := abs_le.mp hq
  let a := (1+q)/(1-q)
  have hpos : 0<a := div_pos (by linarith only [hq₁.1]) (by linarith only [hq₁.2])
  have ha₁ : 1/4≤a := (le_div_iff₀ (by linarith only [hq₁.2] : 0<1-q)).2 (by linarith only [hq₁.1])
  have ha₂ : a≤4 := (div_le_iff₀ (by linarith only [hq₁.2] : 0<1-q)).2 (by linarith only [hq₁.2])
  let v := ρ*Real.sqrt a
  have hv : 0<v := mul_pos hρ (Real.sqrt_pos.2 hpos)
  have hv₁ : ρ/2≤v := by
    have hs : 1/2≤Real.sqrt a := (Real.le_sqrt (by norm_num) hpos.le).2 (by convert ha₁ using 1; norm_num)
    dsimp [v]
    linarith only [mul_le_mul_of_nonneg_left hs hρ.le]
  have hv₂ : v≤2*ρ := by
    have hs : Real.sqrt a≤2 := (Real.sqrt_le_iff).2 ⟨by norm_num,by convert ha₂ using 1; norm_num⟩
    dsimp [v]
    linarith only [mul_le_mul_of_nonneg_left hs hρ.le]
  refine ⟨v,hv,hv₁,hv₂,?_⟩
  have he : (v/ρ)^2=a := by
    dsimp [v]
    rw [mul_div_cancel_left₀ _ (ne_of_gt hρ),Real.sq_sqrt hpos.le]
  have hq₂ : (1-q)*(v/ρ)^2=1+q := by
    rw [he]
    dsimp [a]
    field_simp [show 1-q≠0 by linarith only [hq₁.2]]
  unfold rateRatio
  apply (div_eq_iff (ne_of_gt (add_pos (div_pos hv hρ) (div_pos hρ hv)))).2
  have hprod : (v/ρ)*(ρ/v)=1 := by field_simp
  apply (mul_right_cancel₀ (ne_of_gt (div_pos hv hρ)))
  nlinarith only [hq₂,hprod]

/-- The comparison function for a limiting power of the rate, divided
by the scalar rate average. -/
noncomputable def ratePowerTarget (ρ β : ℝ) (z : ℂ) : ℂ :=
  (ρ^β : ℝ) * (1+z)^(((1+β)/2:ℝ):ℂ) * (1-z)^(((1-β)/2:ℝ):ℂ)

theorem differentiableOn_ratePowerTarget (ρ β : ℝ) :
    DifferentiableOn ℂ (ratePowerTarget ρ β) (ball 0 1) := by
  have hplus : DifferentiableOn ℂ (fun z : ℂ => (1+z)^(((1+β)/2:ℝ):ℂ)) (ball 0 1) := by
    apply DifferentiableOn.cpow_const (by fun_prop)
    intro z hz
    rw [Complex.mem_slitPlane_iff]
    apply Or.inl
    rw [mem_ball,dist_zero_right] at hz
    have h := (Complex.abs_re_le_norm z).trans_lt hz
    simp only [Complex.add_re,Complex.one_re]
    linarith only [(abs_lt.mp h).1]
  have hminus : DifferentiableOn ℂ (fun z : ℂ => (1-z)^(((1-β)/2:ℝ):ℂ)) (ball 0 1) := by
    apply DifferentiableOn.cpow_const (by fun_prop)
    intro z hz
    rw [Complex.mem_slitPlane_iff]
    apply Or.inl
    rw [mem_ball,dist_zero_right] at hz
    have h := (Complex.abs_re_le_norm z).trans_lt hz
    simp only [Complex.sub_re,Complex.one_re]
    linarith only [(abs_lt.mp h).2]
  exact (hplus.const_mul _).mul hminus

theorem norm_ratePowerTarget_le {ρ β : ℝ} (hρ : 1≤ρ) (hβ : -1≤β) (hβ₁ : β≤1)
    {z : ℂ} (hz : ‖z‖≤1) : ‖ratePowerTarget ρ β z‖≤2*ρ := by
  have hρ₀ := zero_lt_one.trans_le hρ
  have h₁ : ‖1+z‖≤2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith only [hz])
  have h₂ : ‖1-z‖≤2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hz])
  have hplus : 0≤(1+β)/2 := by linarith only [hβ]
  have hminus : 0≤(1-β)/2 := by linarith only [hβ₁]
  unfold ratePowerTarget
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hρ₀.le _),
    Complex.norm_cpow_real,Complex.norm_cpow_real]
  calc
    _ ≤ ρ^β * (2:ℝ)^((1+β)/2) * (2:ℝ)^((1-β)/2) := by
      gcongr
    _ = ρ^β*2 := by
      rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2),show (1+β)/2+(1-β)/2=1 by ring,Real.rpow_one]
    _ ≤ _ := by
      have h := Real.rpow_le_rpow_of_exponent_le hρ hβ₁
      rw [Real.rpow_one] at h
      linarith only [h]

theorem ratePowerTarget_real {ρ v : ℝ} (hρ : 0<ρ) (hv : 0<v) (β : ℝ) :
    ratePowerTarget ρ β (rateRatio ρ v : ℝ) = ((v^β/rateAverage ρ v:ℝ):ℂ) := by
  let c := rateAverage ρ v
  let q := rateRatio ρ v
  have hc : 0<c := rateAverage_pos hρ hv
  have hq := abs_lt.mp (abs_rateRatio_lt_one hρ hv)
  have hplus : 0<1+q := by dsimp [q]; linarith only [hq.1]
  have hminus : 0<1-q := by dsimp [q]; linarith only [hq.2]
  have he₁ : 1+q=(v/ρ)/c := by
    apply (eq_div_iff (ne_of_gt hc)).2
    rw [mul_comm]
    exact rateAverage_add hρ hv
  have he₂ : 1-q=(ρ/v)/c := by
    apply (eq_div_iff (ne_of_gt hc)).2
    rw [mul_comm]
    exact rateAverage_sub hρ hv
  unfold ratePowerTarget
  change (↑(ρ^β):ℂ)*(1+(q:ℂ))^_*(1-(q:ℂ))^_ = _
  rw [← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_sub,
    ← Complex.ofReal_cpow hplus.le,← Complex.ofReal_cpow hminus.le,
    ← Complex.ofReal_mul,← Complex.ofReal_mul]
  apply Complex.ofReal_inj.mpr
  -- Compare logarithms of the positive quantities.
  change ρ^β*(1+q)^((1+β)/2:ℝ)*(1-q)^((1-β)/2:ℝ)=v^β/c
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (ne_of_gt hc),Real.log_rpow hρ,Real.log_rpow hplus,
    Real.log_rpow hminus,Real.log_rpow hv,he₁,he₂,
    Real.log_div (ne_of_gt (div_pos hv hρ)) (ne_of_gt hc),
    Real.log_div (ne_of_gt (div_pos hρ hv)) (ne_of_gt hc),
    Real.log_div (ne_of_gt hv) (ne_of_gt hρ),Real.log_div (ne_of_gt hρ) (ne_of_gt hv)]
  ring

/-- The real estimate on the large-rate interval transfers to rate one,
with a positive exponent independent of the limiting power and the cell. -/
theorem exists_rate_one_bound {ρ M : ℝ} (hρ : 1<ρ) (hM : 0<M) :
    ∃ C θ : ℝ, 0<C ∧ 0<θ ∧ ∀ (E : ℝ → ℝ) (g : ℂ → ℂ) (β ε : ℝ),
      -1≤β → β≤1 → 0<ε → ε≤1 →
      DifferentiableOn ℂ g (ball 0 1) →
      (∀ s : ℝ, s<1 → ∀ z : ℂ, ‖z‖≤s → ‖g z‖≤M/(1-s)) →
      (∀ v : ℝ, 0<v → g (rateRatio ρ v : ℝ)=((E v/rateAverage ρ v:ℝ):ℂ)) →
      (∀ v : ℝ, ρ/2≤v → v≤2*ρ → |E v-v^β|≤M*ε) →
      |E 1-1|≤C*ε^θ := by
  let z₀ : ℂ := (rateRatio ρ 1 : ℝ)
  have hρ₀ : 0<ρ := zero_lt_one.trans hρ
  have hz₀ : 0<‖z₀‖ := by
    rw [norm_pos_iff]
    change ((rateRatio ρ 1:ℝ):ℂ)≠0
    exact_mod_cast rateRatio_one_nonzero hρ
  have hz₁ : ‖z₀‖<1 := by
    dsimp [z₀]
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_rateRatio_lt_one hρ₀ zero_lt_one
  obtain ⟨s,r,θ,K,hs,hs₁,hr,hr',hθ,hK,h⟩ :=
    exists_analytic_interval_power hz₀ hz₁ (by norm_num : (0:ℝ)<1/2)
  let N := M/(1-s)+2*ρ
  have hN : 0<N := add_pos (div_pos hM (by linarith only [hs₁])) (by positivity)
  have hNM : M≤N := by
    have h₁ : M≤M/(1-s) := (le_div_iff₀ (by linarith only [hs₁])).2 (by nlinarith only [mul_nonneg hM.le hs.le])
    dsimp [N]
    linarith only [h₁,hρ]
  refine ⟨rateAverage ρ 1*N*K,θ,mul_pos (mul_pos (rateAverage_pos hρ₀ zero_lt_one) hN) hK,hθ,?_⟩
  intro E g β ε hβ hβ₁ hε hε₁ hg hgb hge hE
  let F := fun z : ℂ => (g z-ratePowerTarget ρ β z)/(N:ℂ)
  have hF : DifferentiableOn ℂ F (ball 0 1) :=
    (hg.sub (differentiableOn_ratePowerTarget ρ β)).div_const _
  have hFnorm (w : ℂ) : ‖F w‖=‖g w-ratePowerTarget ρ β w‖/N := by
    change ‖(g w-ratePowerTarget ρ β w)/(N:ℂ)‖=_
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN]
  have hFb (w : ℂ) (hw : ‖w‖≤s) : ‖F w‖≤1 := by
    rw [hFnorm,div_le_one hN]
    exact (norm_sub_le _ _).trans (add_le_add (hgb s hs₁ w hw)
      (norm_ratePowerTarget_le hρ.le hβ hβ₁ (hw.trans hs₁.le)))
  have hFreal (v : ℝ) (hv : 0<v) :
      ‖F (rateRatio ρ v : ℝ)‖=|E v-v^β|/(rateAverage ρ v*N) := by
    rw [hFnorm,hge v hv,ratePowerTarget_real hρ₀ hv β,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← sub_div,abs_div,
      abs_of_pos (rateAverage_pos hρ₀ hv),div_div]
  have hFl (x : ℝ) (hx : |x|≤r) : ‖F (x:ℂ)‖≤ε := by
    obtain ⟨v,hv,hv₁,hv₂,hx'⟩ := exists_rateRatio_eq hρ₀ (hx.trans hr')
    rw [← hx',hFreal v hv]
    have hc := rateAverage_pos hρ₀ hv
    apply (div_le_iff₀ (mul_pos hc hN)).2
    refine (hE v hv₁ hv₂).trans ?_
    have hcN : M≤rateAverage ρ v*N := hNM.trans (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right (rateAverage_one_le hρ₀ hv) hN.le))
    nlinarith only [mul_le_mul_of_nonneg_right hcN hε.le]
  have hh := h F hF hFb ε hε hε₁ hFl
  change ‖F (rateRatio ρ 1 : ℝ)‖≤_ at hh
  rw [hFreal 1 zero_lt_one,Real.one_rpow] at hh
  have hfinal := (div_le_iff₀ (mul_pos (rateAverage_pos hρ₀ zero_lt_one) hN)).mp hh
  calc
    _ ≤ (K*ε^θ)*(rateAverage ρ 1*N) := hfinal
    _ = _ := by ring

end OrientedLines.Analysis
