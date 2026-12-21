module

public import OrientedLines.Model.IterationInitial

/-! # Exponents and scalar estimates for the wide iteration -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


/-- The powers p and α and the coefficient λν in Section 4.4. -/
noncomputable def iterationPower (d : ℕ) : ℝ := if d=2 then 3/2 else 2
noncomputable def iterationExponent (d : ℕ) : ℝ := if d=2 then 1/8 else 1/4
noncomputable def iterationLambda (d : ℕ) (v : ℝ) : ℝ :=
  if d=2 then Real.pi*Real.sqrt v/3 else Real.pi/4

theorem iterationPower_bounds (d : ℕ) : (3/2:ℝ) ≤ iterationPower d ∧ iterationPower d ≤ 2 := by
  unfold iterationPower; split <;> norm_num

theorem iterationExponent_bounds (d : ℕ) : (1/8:ℝ) ≤ iterationExponent d ∧ iterationExponent d ≤ 1/4 := by
  unfold iterationExponent; split <;> norm_num

theorem iterationHeight_eq (d : ℕ) (s v : ℝ) :
    iterationHeight d s v = iterationLambda d v*s^iterationPower d := by
  unfold iterationHeight iterationLambda iterationPower
  split <;> simp [*]

theorem iterationLambda_lower (d : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    (3/4:ℝ) ≤ iterationLambda d v := by
  unfold iterationLambda
  split
  · have hh := Real.sqrt_le_sqrt hv
    rw [Real.sqrt_one] at hh
    nlinarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le,Real.pi_gt_three]
  · linarith [Real.pi_gt_three]

theorem iterationLambda_pos (d : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    0 < iterationLambda d v := by linarith [iterationLambda_lower d hv]

theorem wideGap_eq (d : ℕ) (s : ℝ) :
    wideGap d s = s^(iterationPower d-iterationExponent d)+Real.log 2 := by
  unfold wideGap iterationPower iterationExponent
  split <;> simp [*] <;> ring_nf

theorem meanStepB_eq_iteration (d : ℕ) {s v : ℝ} (hs : 0 < s) (hv : 0 < v) (n : ℕ) :
    meanStepB d s v n =
      ((n:ℝ)*Real.log 2)/(iterationPower d*iterationLambda d v*s^iterationPower d) := by
  unfold meanStepB meanStepT iterationPower iterationLambda
  split <;> simp [*]
  · rw [Real.sqrt_mul hs.le]
    have he : s^(3/2:ℝ) = s*Real.sqrt s := by
      rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hs,Real.rpow_one,Real.sqrt_eq_rpow]
    rw [he]
    field_simp
  · field_simp
    ring

/-- In the wide comparison the rate of the error has the required power
after multiplication by λν. -/
theorem iterationLambda_wideRate_le (d : ℕ) {s v : ℝ} (hv : 1 ≤ v) (hs : 0 < s) :
    iterationLambda d v*wideRate d s v ≤ Real.pi*s^(-2*iterationExponent d) := by
  have hv₀ : 0 < v := by linarith
  unfold iterationLambda wideRate iterationExponent
  split
  · rw [Real.sqrt_eq_rpow]
    have he : (Real.pi*v^(1/2:ℝ)/3)*(s^(-(1:ℝ)/4)*v^(-(3:ℝ)/4)) =
        Real.pi/3*s^(-(1:ℝ)/4)*v^(-(1/4:ℝ)) := by
      rw [show (Real.pi*v^(1/2:ℝ)/3)*(s^(-(1:ℝ)/4)*v^(-(3:ℝ)/4)) =
        Real.pi/3*s^(-(1:ℝ)/4)*(v^(1/2:ℝ)*v^(-(3:ℝ)/4)) by ring,← Real.rpow_add hv₀]
      norm_num
    rw [he,show -2*(1/8:ℝ)= -(1:ℝ)/4 by norm_num]
    refine (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hv (by norm_num))).trans ?_
    gcongr
    linarith [Real.pi_pos]
  · rw [show -2*(1/4:ℝ)= -(1:ℝ)/2 by norm_num]
    gcongr
    linarith [Real.pi_pos]

/-- The short-iteration error, with the precise rate dependence needed
after a wide step. -/
theorem iterationLambda_meanStepF_log_le (d : ℕ) {s v : ℝ} (hv : 3 ≤ v) (hs : v ≤ s)
    (hl : 1 ≤ Real.log s) :
    iterationLambda d v*meanStepF d s v*Real.log s ≤
      2*Real.pi*(Real.log s)^2*s^(-2*iterationExponent d-1/4) := by
  have hv₀ : 0 < v := by linarith
  have hs₀ := hv₀.trans_le hs
  have hv₁ : 1 ≤ v := by linarith
  have hs₁ : 1 ≤ s := by linarith
  have hlog : 0 ≤ Real.log s := by linarith
  have hratio : v*Real.log s/s ≤ Real.log s := by
    rw [div_le_iff₀ hs₀,mul_comm (Real.log s)]
    exact mul_le_mul_of_nonneg_right hs hlog
  have ht : iterationLambda d v*meanStepT d s v ≤
      Real.pi*s^(-2*iterationExponent d-1/4) := by
    unfold iterationLambda meanStepT iterationExponent
    split
    · rw [show -2*(1/8:ℝ)-1/4= -(1/2:ℝ) by norm_num,Real.sqrt_mul hs₀.le,
        Real.rpow_neg hs₀.le,← Real.sqrt_eq_rpow]
      calc
        _ = Real.pi/3/(v*Real.sqrt s) := by field_simp
        _ ≤ Real.pi*(Real.sqrt s)⁻¹ := by
          rw [div_eq_mul_inv,mul_inv,← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc
            _ ≤ Real.pi/3*1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hv₁) (by positivity)
            _ ≤ _ := by linarith [Real.pi_pos]
    · rw [show -2*(1/4:ℝ)-1/4= -(3/4:ℝ) by norm_num]
      calc
        _ ≤ Real.pi*s⁻¹ := by
          rw [mul_inv]
          calc
            _ = Real.pi/4*v⁻¹*s⁻¹ := by ring
            _ ≤ _ := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              calc
                _ ≤ Real.pi/4*1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hv₁) (by positivity)
                _ ≤ _ := by linarith [Real.pi_pos]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hs₁ (by norm_num)) Real.pi_pos.le
  have hlam := iterationLambda_pos d hv₁
  have ht0 : 0 ≤ meanStepT d s v := (by positivity : 0 ≤ (s^2)⁻¹).trans (meanStepT_bounds hv hs d).1
  unfold meanStepF
  rw [← mul_assoc]
  calc
    _ ≤ Real.pi*s^(-2*iterationExponent d-1/4)*(2*Real.log s)*Real.log s := by
      gcongr
      linarith
    _ = _ := by ring

/-- The remainder after the linear term of the power function near 1. -/
theorem iterationPower_taylor (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr2 : r ≤ 2) :
    |r^iterationPower d-1-iterationPower d*(r-1)| ≤ 3*(r-1)^2 := by
  unfold iterationPower
  split
  · have he : r^(3/2:ℝ) = r*Real.sqrt r := by
      rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add' hr (by norm_num),Real.rpow_one,Real.sqrt_eq_rpow]
    rw [he]
    have hsq := Real.sq_sqrt hr
    have hroot := Real.sqrt_nonneg r
    have hroot2 : Real.sqrt r ≤ 2 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num,by linarith⟩
    have hE : r*Real.sqrt r-1-3/2*(r-1) =
      (Real.sqrt r-1)^2*(Real.sqrt r+1/2) := by
      calc
        _ = (Real.sqrt r)^2*Real.sqrt r-1-3/2*((Real.sqrt r)^2-1) := by rw [hsq]
        _ = _ := by ring
    rw [hE,abs_of_nonneg (by positivity)]
    have hdiff : (Real.sqrt r-1)^2 ≤ (r-1)^2 := by
      calc
        _ ≤ (Real.sqrt r-1)^2*(Real.sqrt r+1)^2 :=
          le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith : 1 ≤ Real.sqrt r+1) (n:=2))
        _ = ((Real.sqrt r)^2-1)^2 := by ring
        _ = _ := by rw [hsq]
    calc
      _ ≤ (r-1)^2*3 := mul_le_mul hdiff (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  · rw [Real.rpow_two,show r^2-1-2*(r-1)=(r-1)^2 by ring,abs_of_nonneg (sq_nonneg _)]
    nlinarith only [sq_nonneg (r-1)]

theorem iterationPower_lipschitz (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr2 : r ≤ 2) :
    |r^iterationPower d-1| ≤ 5*|r-1| := by
  have ht := iterationPower_taylor d hr hr2
  have hp := iterationPower_bounds d
  have ha : |r-1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have he : (r-1)^2 ≤ |r-1| := by
    rw [← sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left ha (abs_nonneg (r-1))]
  calc
    _ ≤ |r^iterationPower d-1-iterationPower d*(r-1)|+|iterationPower d*(r-1)| := by
      have hh := abs_add_le (r^iterationPower d-1-iterationPower d*(r-1)) (iterationPower d*(r-1))
      rw [sub_add_cancel] at hh
      exact hh
    _ ≤ _ := by rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ iterationPower d)]; nlinarith [mul_le_mul_of_nonneg_right hp.2 (abs_nonneg (r-1))]


/-- The wide comparison gives control of the increment of λν S^p and
of the defect, simultaneously at every intermediate scale. -/
theorem exists_wide_power_increment {J : ℝ} (hJ : 0 < J) :
    ∃ S₀ D : ℝ, 3 ≤ S₀ ∧ 0 < D ∧ ∀ (d : ℕ) {s v T δ h : ℝ},
      3 ≤ v → v ≤ s → S₀ ≤ s → v ≤ T → 0 ≤ δ → 0 ≤ h → h ≤ wideGap d s →
      let p := iterationPower d
      let a := iterationExponent d
      let L := iterationLambda d v
      |T/s-1-h/(p*L*s^p)|+δ ≤ J*wideRate d s v →
      |T/s-1| ≤ 1/4 ∧ L*|T/s-1| ≤ D*s^(-a) ∧
      |L*(T^p-s^p)-h| ≤ D*s^(p-2*a) ∧ L*δ ≤ D*s^(-2*a) := by
  let K := 2+J*Real.pi
  have hK : 0 < K := by unfold K; positivity
  let D := K+2*J*Real.pi+4*K^2
  have hD : 0 < D := by unfold D; positivity
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).eventually
    (eventually_ge_atTop (16*K/3))
  obtain ⟨A,hA⟩ := eventually_atTop.1 ht
  refine ⟨max 3 A,D,le_max_left _ _,hD,?_⟩
  intro d s v T δ h hv hs hlarge hT hδ hh hgap p a L hwide
  have hv1 : 1 ≤ v := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hs₀ : 0 < s := by linarith
  have hT₀ : 0 < T := by linarith
  have hp := iterationPower_bounds d
  change 3/2≤p ∧ p≤2 at hp
  have hp₀ : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have ha := iterationExponent_bounds d
  change 1/8≤a ∧ a≤1/4 at ha
  have hL := iterationLambda_lower d hv1
  change 3/4≤L at hL
  have hL₀ : 0 < L := by linarith
  have hscale := iterationLambda_wideRate_le d hv1 hs₀
  change L*wideRate d s v ≤ Real.pi*s^(-2*a) at hscale
  let b := h/(p*L*s^p)
  let x := T/s-1
  have hJ' : L*|x-b|+L*δ ≤ J*Real.pi*s^(-2*a) := by
    have hm := mul_le_mul_of_nonneg_left hwide hL₀.le
    have hn := mul_le_mul_of_nonneg_left hscale hJ.le
    change L*(|x-b|+δ) ≤ L*(J*wideRate d s v) at hm
    linarith only [hm,hn]
  have hb₀ : 0 ≤ b := by unfold b; positivity
  have hb : L*b ≤ 2*s^(-a) := by
    rw [wideGap_eq] at hgap
    change h≤s^(p-a)+Real.log 2 at hgap
    have hp' : 0 ≤ p-a := by linarith
    have hgap' : h ≤ 2*s^(p-a) := by
      linarith only [hgap,Real.one_le_rpow hs1 hp',Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ = h/(p*s^p) := by unfold b; field_simp
      _ ≤ (2*s^(p-a))/(p*s^p) := by gcongr
      _ ≤ 2*s^(p-a)/s^p := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact le_mul_of_one_le_left (by positivity) hp1
      _ = _ := by rw [mul_div_assoc,← Real.rpow_sub hs₀]; ring_nf
  have hratio : L*|x| ≤ K*s^(-a) := by
    have he := abs_add_le (x-b) b
    rw [sub_add_cancel,abs_of_nonneg hb₀] at he
    have hm := mul_le_mul_of_nonneg_left he hL₀.le
    have hpow := Real.rpow_le_rpow_of_exponent_le hs1 (show -2*a≤ -a by linarith)
    have hn := mul_le_mul_of_nonneg_left hpow (show 0≤J*Real.pi by positivity)
    unfold K
    linarith only [hm,hJ',hb,hn,mul_nonneg hL₀.le hδ]
  have hx : |x|≤1/4 := by
    have hbig : 16*K/3≤s^a := (hA s ((le_max_right _ _).trans hlarge)).trans
      (Real.rpow_le_rpow_of_exponent_le hs1 ha.1)
    have hsmall : K*s^(-a) ≤ 3/16 := by
      rw [Real.rpow_neg hs₀.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      linarith
    nlinarith only [hL,hratio,hsmall,abs_nonneg x,
      mul_le_mul_of_nonneg_right hL (abs_nonneg x)]
  have htr : T/s≤2 := by change |T/s-1|≤1/4 at hx; linarith [(abs_le.mp hx).2]
  have htaylor := iterationPower_taylor d (show 0≤T/s by positivity) htr
  change |(T/s)^p-1-p*x|≤3*x^2 at htaylor
  have hlin : L*|x-b| ≤ J*Real.pi*s^(-2*a) := by linarith [mul_nonneg hL₀.le hδ]
  have hlin'' : L*s^p*p*|x-b| ≤ 2*J*Real.pi*s^(p-2*a) := by
    calc
      _ = (p*s^p)*(L*|x-b|) := by ring
      _ ≤ p*s^p*(J*Real.pi*s^(-2*a)) := by gcongr
      _ ≤ 2*s^p*(J*Real.pi*s^(-2*a)) := by gcongr; exact hp.2
      _ = _ := by
        rw [show 2*s^p*(J*Real.pi*s^(-2*a))=2*J*Real.pi*(s^p*s^(-2*a)) by ring,← Real.rpow_add hs₀]
        ring_nf
  have hsq : L*x^2 ≤ (4/3)*K^2*s^(-2*a) := by
    have hsquare := pow_le_pow_left₀ (mul_nonneg hL₀.le (abs_nonneg x)) hratio 2
    rw [mul_pow,sq_abs,mul_pow,← Real.rpow_two (s^(-a)),← Real.rpow_mul hs₀.le,
      show -a*2 = -2*a by ring] at hsquare
    have hmul := mul_le_mul_of_nonneg_right hL (show 0≤L*x^2 by positivity)
    nlinarith only [hsquare,hmul]
  have hquad : L*s^p*|(T/s)^p-1-p*x| ≤ 4*K^2*s^(p-2*a) := by
    calc
      _ ≤ L*s^p*(3*x^2) := by gcongr
      _ = 3*s^p*(L*x^2) := by ring
      _ ≤ 3*s^p*((4/3)*K^2*s^(-2*a)) := by gcongr
      _ = _ := by
        rw [show 3*s^p*((4/3)*K^2*s^(-2*a))=4*K^2*(s^p*s^(-2*a)) by ring,← Real.rpow_add hs₀]
        ring_nf
  have hrpow : T^p = s^p*(T/s)^p := by
    rw [← Real.mul_rpow hs₀.le (by positivity : 0≤T/s)]
    congr 1
    field_simp
  have hiden : L*(T^p-s^p)-h =
      L*s^p*((T/s)^p-1-p*x)+L*s^p*p*(x-b) := by
    rw [hrpow]
    unfold b
    field_simp
    ring
  have herror : |L*(T^p-s^p)-h| ≤ D*s^(p-2*a) := by
    rw [hiden]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hL₀.le,abs_of_nonneg (by positivity : 0≤s^p),
      abs_mul,abs_mul,abs_mul,abs_of_nonneg hL₀.le,abs_of_nonneg (by positivity : 0≤s^p),
      abs_of_nonneg (by linarith : 0≤p)]
    unfold D
    linarith only [hquad,hlin'',show 0≤K*s^(p-2*a) by positivity]
  refine ⟨hx,hratio.trans ?_,herror,?_⟩
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold D
    nlinarith [mul_nonneg hJ.le Real.pi_pos.le,sq_nonneg K]
  · have hh : L*δ ≤ J*Real.pi*s^(-2*a) := by
      linarith only [hJ',mul_nonneg hL₀.le (abs_nonneg (x-b))]
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    unfold D
    nlinarith only [hK,mul_nonneg hJ.le Real.pi_pos.le,sq_nonneg K]


theorem rpow_near_bounds {s T q : ℝ} (hs : 0 < s) (hT : 0 < T)
    (hnear : |T/s-1|≤1/4) (hq : 0 ≤ q) (hq2 : q≤2) :
    (9/16:ℝ)*s^q ≤ T^q ∧ T^q ≤ 2*s^q := by
  have hh := abs_le.mp hnear
  have hlo : (3/4)*s ≤ T := (le_div_iff₀ hs).mp (by linarith)
  have hhi : T ≤ (5/4)*s := (div_le_iff₀ hs).mp (by linarith)
  constructor
  · have h := Real.rpow_le_rpow (by positivity : 0≤(3/4:ℝ)*s) hlo hq
    rw [Real.mul_rpow (by norm_num : 0≤(3/4:ℝ)) hs.le] at h
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h
    exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<3/4)
      (by norm_num) hq2).trans' (by norm_num)
  · have h := Real.rpow_le_rpow hT.le hhi hq
    rw [Real.mul_rpow (by norm_num : 0≤(5/4:ℝ)) hs.le] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤5/4) hq2).trans (by norm_num)

theorem rpow_neg_near_le {s T q : ℝ} (hs : 0 < s) (_hT : 0 < T)
    (hnear : |T/s-1|≤1/4) (hq : 0≤q) (hq1 : q≤1) :
    T^(-q) ≤ 2*s^(-q) := by
  have hh := abs_le.mp hnear
  have hlo : s/2 ≤ T := by
    have h := (le_div_iff₀ hs).mp (show (1/2:ℝ)≤T/s by linarith)
    linarith
  refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0<s/2) hlo (by linarith)).trans ?_
  rw [div_eq_inv_mul,Real.mul_rpow (by norm_num : 0≤(2:ℝ)⁻¹) hs.le,
    ← Real.rpow_neg_one,← Real.rpow_mul (by norm_num : 0≤(2:ℝ)),show (-1:ℝ)*(-q)=q by ring]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hq1).trans_eq (Real.rpow_one _))
      (by positivity)

/-- The stronger starting range persists up to the end of a wide step,
in the weaker form required for Lemma 4.8. -/
theorem exists_after_wide_threshold (D : ℝ) :
    ∃ S₀ : ℝ, 3≤S₀ ∧ ∀ (d : ℕ) {s v T δ h L₀ : ℝ},
      3≤v → v≤s → S₀≤s → v≤T → 0≤δ → 0≤h → h≤wideGap d s →
      4*s^(3/2:ℝ)≤L₀ → L₀≤2*iterationHeight d s v →
      |T/s-1|≤1/4 → iterationLambda d v*δ≤D*s^(-2*iterationExponent d) →
      2*T^(3/2:ℝ)≤L₀+h ∧ L₀+h≤4*iterationHeight d T v ∧ δ≤T^(-(1/6:ℝ)) := by
  have h₁ := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).eventually
    (eventually_ge_atTop (32/3 : ℝ))
  have h₂ := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).eventually
    (eventually_ge_atTop (8*D/3))
  obtain ⟨A,hA⟩ := eventually_atTop.1 (h₁.and h₂)
  refine ⟨max 3 A,le_max_left _ _,?_⟩
  intro d s v T δ h L₀ hv hs hlarge hT hδ hh hgap hlow hhigh hnear hdef
  have hs₀ : 0<s := by linarith
  have hT₀ : 0<T := by linarith
  have hs1 : 1≤s := by linarith
  have hL := iterationLambda_lower d (by linarith : 1≤v)
  have hL₀ := iterationLambda_pos d (by linarith : 1≤v)
  obtain ⟨ha,hb⟩ := hA s ((le_max_right _ _).trans hlarge)
  have hP := iterationPower_bounds d
  have hα := iterationExponent_bounds d
  let p := iterationPower d
  let a := iterationExponent d
  let L := iterationLambda d v
  change 3/2≤p ∧ p≤2 at hP
  change 1/8≤a ∧ a≤1/4 at hα
  change 3/4≤L at hL
  change 0<L at hL₀
  have hTa := (rpow_near_bounds hs₀ hT₀ hnear (by norm_num : (0:ℝ)≤3/2) (by norm_num)).2
  have hTp := (rpow_near_bounds hs₀ hT₀ hnear (by linarith : 0≤p) hP.2).1
  rw [iterationHeight_eq] at hhigh ⊢
  change L₀≤2*(L*s^p) at hhigh
  change 2*T^(3/2:ℝ)≤L₀+h ∧ L₀+h≤4*(L*T^p) ∧ δ≤T^(-(1/6:ℝ))
  have hbig : 8≤L*s^a := by
    have h := ha.trans (Real.rpow_le_rpow_of_exponent_le hs1 hα.1)
    have hm := mul_le_mul hL h (by norm_num) (by positivity : 0≤L)
    norm_num at hm
    exact hm
  have hh' : h ≤ (1/4)*L*s^p := by
    rw [wideGap_eq] at hgap
    change h≤s^(p-a)+Real.log 2 at hgap
    have he : h ≤ 2*s^(p-a) := by
      linarith only [hgap,Real.one_le_rpow hs1 (by linarith : 0≤p-a),
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hm := mul_le_mul_of_nonneg_right hbig (show 0≤s^(p-a) by positivity)
    rw [mul_assoc,← Real.rpow_add hs₀,show a+(p-a)=p by ring] at hm
    linarith only [he,hm]
  refine ⟨by linarith only [hTa,hlow,hh],?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left hTp hL₀.le
    linarith only [h,hh',hhigh]
  · have hbig' : 8*D/3≤s^(2*a-1/6) := hb.trans
      (Real.rpow_le_rpow_of_exponent_le hs1 (by linarith))
    have hD' : D*s^(-2*a) ≤ (3/8)*s^(-(1/6:ℝ)) := by
      rw [show -2*a= -(2*a) by ring,Real.rpow_neg hs₀.le,← div_eq_mul_inv,
        div_le_iff₀ (by positivity),mul_assoc,← Real.rpow_add hs₀,
        show -(1/6:ℝ)+2*a=2*a-1/6 by ring]
      linarith
    have hδ' : δ≤s^(-(1/6:ℝ))/2 := by
      change L*δ≤D*s^(-2*a) at hdef
      have hm := mul_le_mul_of_nonneg_right hL hδ
      linarith only [hdef,hm,hD']
    refine hδ'.trans ?_
    have hnear' : T≤2*s := (div_le_iff₀ hs₀).mp (by linarith [(abs_le.mp hnear).2])
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hT₀ hnear' (by norm_num))
    rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hs₀.le,div_eq_mul_inv,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)


/-- Uniform estimates on the whole short interval that follows a wide
comparison. The factor λν is retained in both error bounds. -/
theorem exists_after_short_power {C D : ℝ} (hC : 0<C) (hD : 0<D) :
    ∃ v₀ E : ℝ, 3≤v₀ ∧ 0<E ∧ D≤E ∧ ∀ (d : ℕ) {v s T U δT δU h k : ℝ},
      v₀≤v → v≤s → v≤T → v≤U → 0≤δU → 0≤k →
      |T/s-1|≤1/4 → let p := iterationPower d
      let a := iterationExponent d
      let L := iterationLambda d v
      |L*(T^p-s^p)-h|≤D*s^(p-2*a) →
      L*δT≤D*s^(-2*a) →
      |U/T-1|+δU≤C*(δT+meanStepF d T v*Real.log T) →
      k≤C*(Real.log T)^2 →
      s/2≤U ∧ U≤2*s ∧
      |L*(U^p-s^p)-(h+k)|≤E*s^(p-2*a) ∧ L*δU≤E*s^(-2*a) := by
  let H := C*(D+4*Real.pi)
  have hH : 0<H := by unfold H; positivity
  let E := D+10*H+2
  have hE : 0<E := by unfold E; positivity
  have hDE : D≤E := by unfold E; linarith
  have h₁ := eventually_log_sq_le_rpow (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/4)
  have h₂ := eventually_log_sq_le_rpow hC (by norm_num : (0:ℝ)<1)
  have h₃ := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually
    (eventually_ge_atTop (16*H/3))
  obtain ⟨A,hA⟩ := eventually_atTop.1 ((Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)).and (h₁.and (h₂.and h₃)))
  refine ⟨max 3 A,E,le_max_left _ _,hE,hDE,?_⟩
  intro d v s T U δT δU h k hvlarge hs hT hU hδU hk hnear p a L hpower hdef hshort hlen
  have hv : 3≤v := (le_max_left _ _).trans hvlarge
  have hv1 : 1≤v := by linarith
  have hs₀ : 0<s := by linarith
  have hT₀ : 0<T := by linarith
  have hU₀ : 0<U := by linarith
  have hs1 : 1≤s := by linarith
  have hL := iterationLambda_lower d hv1
  have hL₀ := iterationLambda_pos d hv1
  change (3/4:ℝ)≤L at hL
  change 0<L at hL₀
  have hp := iterationPower_bounds d
  have ha := iterationExponent_bounds d
  change 3/2≤p ∧ p≤2 at hp
  change 1/8≤a ∧ a≤1/4 at ha
  have hp₀ : 0<p := by linarith
  obtain ⟨hlog,hlogpow,hlogpow',_⟩ := hA T (((le_max_right _ _).trans hvlarge).trans hT)
  change 1≤Real.log T at hlog
  rw [one_mul] at hlogpow
  have hF := iterationLambda_meanStepF_log_le d hv hT hlog
  change L*meanStepF d T v*Real.log T ≤ 2*Real.pi*(Real.log T)^2*T^(-2*a-1/4) at hF
  have hF' : L*meanStepF d T v*Real.log T ≤ 4*Real.pi*s^(-2*a) := by
    calc
      _ ≤ 2*Real.pi*(T^(1/4:ℝ))*T^(-2*a-1/4) := hF.trans (by gcongr)
      _ = 2*Real.pi*T^(-2*a) := by
        rw [mul_assoc,← Real.rpow_add hT₀,show (1/4:ℝ)+(-2*a-1/4) = -2*a by ring]
      _ ≤ _ := by
        have hh := rpow_neg_near_le hs₀ hT₀ hnear (show 0≤2*a by linarith) (by linarith)
        rw [show -(2*a) = -2*a by ring] at hh
        linarith only [mul_le_mul_of_nonneg_left hh (show 0≤2*Real.pi by positivity)]
  have hshort' : L*(|U/T-1|+δU)≤H*s^(-2*a) := by
    have hm := mul_le_mul_of_nonneg_left hshort hL₀.le
    have hn := mul_le_mul_of_nonneg_left (add_le_add hdef hF') hC.le
    unfold H
    linarith only [hm,hn]
  have hratio : L*|U/T-1| ≤ H*s^(-2*a) := by
    linarith only [hshort',mul_nonneg hL₀.le hδU]
  have hdefU : L*δU ≤ H*s^(-2*a) := by
    linarith only [hshort',mul_nonneg hL₀.le (abs_nonneg (U/T-1))]
  have hnear' : |U/T-1|≤1/4 := by
    have hbig := (hA s (((le_max_right _ _).trans hvlarge).trans hs)).2.2.2
    change 16*H/3 ≤ s^(1/4:ℝ) at hbig
    have hbig' := hbig.trans (Real.rpow_le_rpow_of_exponent_le hs1 (show 1/4≤2*a by linarith))
    have hsmall : H*s^(-2*a)≤3/16 := by
      rw [show -2*a= -(2*a) by ring,Real.rpow_neg hs₀.le,← div_eq_mul_inv,
        div_le_iff₀ (by positivity)]
      linarith
    linarith only [hratio,hsmall,mul_le_mul_of_nonneg_right hL (abs_nonneg (U/T-1))]
  have hTs : (3/4)*s≤T ∧ T≤(5/4)*s :=
    ⟨(le_div_iff₀ hs₀).mp (by linarith [(abs_le.mp hnear).1]),
      (div_le_iff₀ hs₀).mp (by linarith [(abs_le.mp hnear).2])⟩
  have hUT : (3/4)*T≤U ∧ U≤(5/4)*T :=
    ⟨(le_div_iff₀ hT₀).mp (by linarith [(abs_le.mp hnear').1]),
      (div_le_iff₀ hT₀).mp (by linarith [(abs_le.mp hnear').2])⟩
  have hTp := (rpow_near_bounds hs₀ hT₀ hnear hp₀.le hp.2).2
  have hlip := iterationPower_lipschitz d (show 0≤U/T by positivity)
    (show U/T≤2 by linarith [(abs_le.mp hnear').2])
  change |(U/T)^p-1|≤5*|U/T-1| at hlip
  have hUchange : L*|U^p-T^p| ≤ 10*H*s^(p-2*a) := by
    have he : U^p-T^p=T^p*((U/T)^p-1) := by
      rw [mul_sub,mul_one,← Real.mul_rpow hT₀.le (by positivity : 0≤U/T)]
      congr 1
      field_simp
    rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤T^p)]
    calc
      _ = T^p*(L*|(U/T)^p-1|) := by ring
      _ ≤ T^p*(5*(L*|U/T-1|)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [mul_le_mul_of_nonneg_left hlip hL₀.le]
      _ ≤ 2*s^p*(5*(H*s^(-2*a))) := by gcongr
      _ = _ := by
        rw [show 2*s^p*(5*(H*s^(-2*a)))=10*H*(s^p*s^(-2*a)) by ring,← Real.rpow_add hs₀]
        ring_nf
  have hk' : k≤2*s^(p-2*a) := by
    rw [Real.rpow_one] at hlogpow'
    have h := Real.rpow_le_rpow_of_exponent_le hs1 (show 1≤p-2*a by linarith)
    rw [Real.rpow_one] at h
    linarith only [hlen,hlogpow',hTs.2,h,hs₀]
  have herror : |L*(U^p-s^p)-(h+k)|≤E*s^(p-2*a) := by
    have he : L*(U^p-s^p)-(h+k)=(L*(T^p-s^p)-h)+L*(U^p-T^p)-k := by ring
    rw [he]
    have htriangle := abs_sub (L*(T^p-s^p)-h+L*(U^p-T^p)) k
    refine htriangle.trans ?_
    refine (add_le_add (abs_add_le (L*(T^p-s^p)-h) (L*(U^p-T^p))) (le_refl |k|)).trans ?_
    rw [abs_mul,abs_of_nonneg hL₀.le,abs_of_nonneg hk]
    unfold E
    linarith only [hpower,hUchange,hk']
  exact ⟨by linarith [hTs.1,hUT.1,hs₀],by linarith [hTs.2,hUT.2,hs₀],herror,
    hdefU.trans (mul_le_mul_of_nonneg_right (by unfold E; linarith) (by positivity))⟩


theorem iterationLambda_growth (d : ℕ) {v s : ℝ} (hv : 128≤v) (hs : v≤s) :
    8 ≤ iterationLambda d v*s^(iterationPower d-3/2) := by
  have hv₀ : 0<v := by linarith
  have hs₀ : 0<s := by linarith
  have hroot : (32/3:ℝ)≤Real.sqrt v := (Real.le_sqrt (by norm_num) hv₀.le).mpr (by linarith)
  unfold iterationLambda iterationPower
  split
  · rw [sub_self,Real.rpow_zero,mul_one]
    have h := mul_le_mul_of_nonneg_left (show 1≤Real.pi/3 by linarith [Real.pi_gt_three])
      (Real.sqrt_nonneg v)
    nlinarith only [h,hroot]
  · rw [show (2:ℝ)-3/2=1/2 by norm_num,← Real.sqrt_eq_rpow]
    have h' : (3/4:ℝ)≤Real.pi/4 := by linarith [Real.pi_gt_three]
    have hh := mul_le_mul h' (hroot.trans (Real.sqrt_le_sqrt hs)) (by norm_num)
      (show 0≤Real.pi/4 by positivity)
    norm_num at hh
    exact hh

/-- The endpoint estimates preserve the range and give a strictly positive
increment of the effective coefficient. -/
theorem exists_large_range_preservation (E : ℝ) :
    ∃ v₀ : ℝ, 128≤v₀ ∧ ∀ (d : ℕ) {v s T h L₀ : ℝ},
      v₀≤v → v≤s → v≤T →
      4*s^(3/2:ℝ)≤L₀ → L₀≤2*iterationHeight d s v →
      let p := iterationPower d
      let a := iterationExponent d
      let L := iterationLambda d v
      s^(p-a)≤h → |L*(T^p-s^p)-h|≤E*s^(p-2*a) →
      s<T ∧ h/2≤L*(T^p-s^p) ∧ L*(T^p-s^p)≤2*h ∧
      4*T^(3/2:ℝ)≤L₀+h ∧ L₀+h≤2*iterationHeight d T v := by
  have he := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).eventually
    (eventually_ge_atTop (2*E))
  obtain ⟨A,hA⟩ := eventually_atTop.1 he
  refine ⟨max 128 A,le_max_left _ _,?_⟩
  intro d v s T h L₀ hvlarge hs hT hlow hhigh p a L hh herr
  have hv : 128≤v := (le_max_left _ _).trans hvlarge
  have hs₀ : 0<s := by linarith
  have hT₀ : 0<T := by linarith
  have hs1 : 1≤s := by linarith
  have hL := iterationLambda_pos d (by linarith : 1≤v)
  change 0<L at hL
  have hp := iterationPower_bounds d
  have ha := iterationExponent_bounds d
  change 3/2≤p ∧ p≤2 at hp
  change 1/8≤a ∧ a≤1/4 at ha
  have hp₀ : 0<p := by linarith
  have hlarge := (hA s (((le_max_right _ _).trans hvlarge).trans hs)).trans
    (Real.rpow_le_rpow_of_exponent_le hs1 ha.1)
  have hsmall : E*s^(p-2*a)≤h/2 := by
    have hm := mul_le_mul_of_nonneg_right hlarge (show 0≤s^(p-2*a) by positivity)
    rw [← Real.rpow_add hs₀,show a+(p-2*a)=p-a by ring] at hm
    linarith only [hh,hm]
  have hh₀ : 0<h := (Real.rpow_pos_of_pos hs₀ _).trans_le hh
  have hinc : h/2≤L*(T^p-s^p) ∧ L*(T^p-s^p)≤2*h :=
    ⟨by linarith [hsmall,(abs_le.mp herr).1],by linarith [hsmall,(abs_le.mp herr).2]⟩
  have hstrict : s<T := by
    by_contra! h
    have hn := Real.rpow_le_rpow hT₀.le h hp₀.le
    have hm := mul_nonpos_of_nonneg_of_nonpos hL.le (sub_nonpos.mpr hn)
    linarith only [hm,hinc.1,hh₀]
  have hpow : s^(p-3/2)*(T^(3/2:ℝ)-s^(3/2:ℝ))≤T^p-s^p := by
    have he (x : ℝ) (hx : 0<x) : x^p=x^(p-3/2)*x^(3/2:ℝ) := by
      rw [← Real.rpow_add hx,show p-3/2+3/2=p by ring]
    rw [he s hs₀,he T hT₀,mul_sub]
    refine sub_le_sub_right ?_ _
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hs₀.le hstrict.le (by linarith : 0≤p-3/2)) (by positivity)
  have hlamgrow := iterationLambda_growth d hv hs
  change 8≤L*s^(p-3/2) at hlamgrow
  have hq := Real.rpow_le_rpow hs₀.le hstrict.le (by norm_num : (0:ℝ)≤3/2)
  have hh' : 4*(T^(3/2:ℝ)-s^(3/2:ℝ))≤h := by
    have hm := mul_le_mul_of_nonneg_left hpow hL.le
    have hn := mul_le_mul_of_nonneg_right hlamgrow (sub_nonneg.mpr hq)
    linarith only [hm,hn,hinc.2]
  rw [iterationHeight_eq] at hhigh ⊢
  change L₀≤2*(L*s^p) at hhigh
  refine ⟨hstrict,hinc.1,hinc.2,by linarith only [hh',hlow],?_⟩
  change L₀+h≤2*(L*T^p)
  linarith only [hinc.1,hhigh]

/-- A discrete power comparison for summing the errors. No passage to
an integral is needed when successive effective coefficients have ratio at most 2. -/
theorem iteration_error_sum_step {s T p a : ℝ} (hs : 0<s) (hT : s≤T) (hT2 : T≤2*s)
    (ha : 0≤a) (ha1 : a≤1) (hp : 2*a≤p) :
    s^(-a)*(T^p-s^p)≤3*(T^(p-a)-s^(p-a)) := by
  have hT₀ := hs.trans_le hT
  let r := T/s
  have hr : 1≤r := (le_div_iff₀ hs).mpr (by simpa using hT)
  have hr2 : r≤2 := (div_le_iff₀ hs).mpr hT2
  have hr₀ : 0<r := by linarith
  have hrp : r^p-1 ≤ 3*(r^(p-a)-1) := by
    rw [show p=(p-a)+a by ring,Real.rpow_add hr₀]
    have h₁ : r^a ≤ 2 := by
      refine (Real.rpow_le_rpow hr₀.le hr2 ha).trans ?_
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ha1).trans_eq (Real.rpow_one _)
    have h₂ := Real.rpow_le_rpow_of_exponent_le hr (show a≤p-a by linarith)
    have h₃ := Real.one_le_rpow hr (show 0≤p-a by linarith)
    have hm := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h₃)
    rw [show p-a+a-a=p-a by ring] at *
    linarith only [h₂,hm]
  have he (q : ℝ) : T^q=s^q*r^q := by
    rw [← Real.mul_rpow hs.le hr₀.le]
    congr 1
    unfold r
    field_simp
  have hm := mul_le_mul_of_nonneg_left hrp (show 0≤s^(p-a) by positivity)
  rw [he p,he (p-a)]
  calc
    _ = s^(p-a)*(r^p-1) := by
      rw [show s^p*r^p-s^p=s^p*(r^p-1) by ring,← mul_assoc,← Real.rpow_add hs,show -a+p=p-a by ring]
    _ ≤ s^(p-a)*(3*(r^(p-a)-1)) := hm
    _ = _ := by ring

end OrientedLines

