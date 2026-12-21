module

public import OrientedLines.Model.WideTheorem
public import OrientedLines.Model.ShortIteration

/-! # Starting the iteration at large rate -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


/-- When the Fourier parameter is between the jump rate and twice that rate,
the variance of every multiplier grows at most logarithmically in the scale. -/
theorem dyadicMultiplier_initial_bound (d : ℕ) {s v : ℝ} (hv : 0 < v)
    (hs : v ≤ s) (hsv : s ≤ 2*v) (l : ℕ) (i : OrientedAxis d)
    (j : {k : Axis // k ≠ i.1}) :
    ‖dyadicMultipliers d (hv.trans_le hs) hv l i j‖^2 ≤
      Real.pi*(1+Real.log ((2:ℝ)^l)) := by
  let σ := lineStreamDiagonal d s v i
  have hl (k) : v ≤ σ k := by unfold σ lineStreamDiagonal; split <;> linarith
  have hu (k) : σ k ≤ 2*v := by unfold σ lineStreamDiagonal; split <;> linarith
  have hp : v^2 ≤ ∏ k, σ k := by
    have h := Finset.prod_le_prod (s:=Finset.univ) (f:=fun _ : {k : Axis // k ≠ i.1} => v)
      (g:=σ) (fun _ _ => hv.le) (fun k _ => hl k)
    simpa [card_transverse_axes] using h
  have hroot : v ≤ Real.sqrt (∏ k,σ k) := (Real.le_sqrt hv.le ((sq_nonneg v).trans hp)).mpr hp
  have hroot' : 0 < Real.sqrt (∏ k,σ k) := hv.trans_le hroot
  let R : ℝ := 2^l
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hr : 0 < R⁻¹ := by positivity
  have hr5 : R⁻¹ ≤ 5 := (inv_le_one_of_one_le₀ hR).trans (by norm_num)
  rw [dyadicMultipliers_eq_cutoff]
  change ‖cutLp (ballComplCutoff (lineStreamDiagonal_pos (hv.trans_le hs) hv i) hr) j‖^2 ≤ _
  refine (norm_sq_ballComplCutLp_anisotropic_le (card_transverse_axes i.1)
    (lineStreamDiagonal_pos (hv.trans_le hs) hv i) hr hr5 j).trans ?_
  change σ j/(8*Real.pi*Real.sqrt (∏ k,σ k))*Real.pi^2*Real.log (5/R⁻¹) ≤ _
  have hratio : σ j/(8*Real.pi*Real.sqrt (∏ k,σ k)) ≤ 1/(4*Real.pi) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (hu j) Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hroot Real.pi_pos.le]
  have hlog : 0 ≤ Real.log (5/R⁻¹) := Real.log_nonneg (by
    rw [div_inv_eq_mul]; linarith)
  have hlog' : Real.log (5/R⁻¹) ≤ 4*(1+Real.log R) := by
    rw [div_inv_eq_mul,Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5),Real.log_nonneg hR]
  calc
    _ ≤ (1/(4*Real.pi))*Real.pi^2*(4*(1+Real.log R)) := by gcongr
    _ = _ := by change (1/(4*Real.pi))*Real.pi^2*(4*(1+Real.log R))=Real.pi*(1+Real.log R); field_simp

/-- The constant pure-gradient trial gives the jump rate as leading coefficient
with an error of order the variance divided by the rate. -/
theorem meanCoarseBil_initial_bound (d : ℕ) {s v : ℝ} (hv : 0 < v)
    (hs : v ≤ s) (hsv : s ≤ 2*v) (l : ℕ) (i : Axis) :
    (dyadicBox l).meanCoarseBil (environmentLaw d) (dyadicBox_pos l) (fun _ _ => hv)
      (multiplierPlaquette (dyadicMultipliers d (hv.trans_le hs) hv l))
      (Pi.single i 1,0) (Pi.single i 1,0)
      ≤ v + (6144*Real.pi)*(1+Real.log ((2:ℝ)^l))/v := by
  let m := dyadicMultipliers d (hv.trans_le hs) hv l
  let V := Real.pi*(1+Real.log ((2:ℝ)^l))
  have hV : 0 ≤ V := mul_nonneg Real.pi_pos.le
    (by linarith [Real.log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=l))])
  have hκ (x : Site 3) (j k : Axis) :
      lpNorm (fun ω => multiplierPlaquette m ω x j k) 2 (environmentLaw d)
        ≤ 4*Real.sqrt V := by
    have he := ae_lineField_streamLineCoeffs m x j k
    change (lineField d (streamLineCoeffs m x j k) : Environment d → ℝ)
      =ᵐ[environmentLaw d] fun ω => multiplierPlaquette m ω x j k at he
    rw [lpNorm_congr_ae_line he.symm (Lp.memLp _),← toReal_eLpNorm (Lp.memLp (lineField d (streamLineCoeffs m x j k))).aestronglyMeasurable,← Lp.norm_def,
      (lineField d).norm_map]
    have h := norm_sq_streamLineCoeffs_le m hV (dyadicMultiplier_initial_bound d hv hs hsv l) x j k
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hV]
    nlinarith
  have h := (dyadicBox l).lpNorm_coarseForm_le 1 (by decide)
    ((dyadicBox l).volume_pos_iff.mp (dyadicBox_pos l)) hv
    (measurable_multiplierPlaquette m) (by simpa using memLp_multiplierPlaquette m)
    (show 0 ≤ 4*Real.sqrt V by positivity) (by simpa using hκ) (Pi.single i 1) 0
  simp only [Nat.cast_one] at h
  have he := lpNorm_pow_eq_integral_nonneg (n:=1) (by decide) h.1.aestronglyMeasurable
      (fun ω => (dyadicBox l).coarseForm_nonneg (fun _ _ => hv.le) _ _ _)
  simp only [Nat.cast_one,pow_one] at he
  have hb := h.2
  rw [he] at hb
  simp only [Pi.zero_apply,zero_pow two_ne_zero,sum_const_zero,mul_zero,add_zero] at hb
  have hsum : (∑ j : Axis, ((Pi.single i 1 : Axis → ℝ) j)^2)=1 := by simp [Pi.single_apply]
  have habs : (∑ j : Axis, |(Pi.single i 1 : Axis → ℝ) j|)=1 := by
    simp only [Pi.single_apply,apply_ite (fun a : ℝ => |a|),abs_one,abs_zero]
    simp
  rw [hsum,habs,mul_one,mul_one,mul_pow,mul_pow,Real.sq_sqrt hV] at hb
  unfold Box.meanCoarseBil
  simp_rw [← Box.coarseForm_eq_coarseBil]
  exact hb.trans (by dsimp [V]; ring_nf; rfl)


/-- A bound on the effective coefficient at every dyadic scale, without a
restriction on the scale or on the size of the rate. -/
theorem dyadicDiffusivity_initial_bound (hd : 0 < dfix) {v : ℝ} (hv : 0 < v) (l : ℕ) :
    dyadicDiffusivity hd hv l ≤ v+(6144*Real.pi)*(1+Real.log ((2:ℝ)^l))/v := by
  have h := (dyadic_canonical hd hv l hv).2 (Pi.single (0:Axis) 1)
  have h' := meanCoarseBil_initial_bound dfix hv le_rfl (by linarith) l 0
  refine le_trans ?_ h'
  simpa [Pi.single_apply,lineWeights,hd] using h

/-- The same constant trial, at the effective Fourier parameter, controls the
trace defect when this parameter is still within twice the original rate. -/
theorem dyadicDefect_initial_bound (hd : 0 < dfix) {v : ℝ} (hv : 0 < v) (l : ℕ)
    (h : dyadicDiffusivity hd hv l ≤ 2*v) :
    dyadicDefect hd hv l ≤ (18432*Real.pi)*(1+Real.log ((2:ℝ)^l))/v^2 := by
  let s := dyadicDiffusivity hd hv l
  have hs : v ≤ s := dyadicDiffusivity_ge hd hv l
  let a := lineWeights dfix s v
  have ha : ∀ i, 0 < a i := lineWeights_pos _ (hv.trans_le hs) hv
  have hav (i) : v ≤ a i := by unfold a lineWeights; split <;> linarith
  let m := dyadicMultipliers dfix (hv.trans_le hs) hv l
  change (dyadicBox l).meanGradientDefect (dyadicBox_pos l) hv m a ≤ _
  rw [defect_eq_sum_gradientEntry l hv m a ha]
  have hbound (i : Axis) : gradientEntry l hv m a i - 1 ≤
      (6144*Real.pi)*(1+Real.log ((2:ℝ)^l))/v^2 := by
    unfold gradientEntry
    have hb := meanCoarseBil_initial_bound dfix hv hs h l i
    have hn : 0 ≤ (6144*Real.pi)*(1+Real.log ((2:ℝ)^l))/v^2 := by
      have := Real.log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=l))
      positivity
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ (ha i)).mpr
    refine hb.trans ?_
    calc
      _ = ((6144*Real.pi)*(1+Real.log ((2:ℝ)^l))/v^2+1)*v := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hav i) (by linarith)
  calc
    _ ≤ ∑ _i : Axis, (6144*Real.pi)*(1+Real.log ((2:ℝ)^l))/v^2 :=
      Finset.sum_le_sum fun i _ => hbound i
    _ = _ := by simp [Axis]; ring


theorem exists_dyadic_log_ge (x : ℝ) (hx : 0 ≤ x) :
    ∃ l : ℕ, x ≤ Real.log ((2:ℝ)^l) ∧ Real.log ((2:ℝ)^l) ≤ x+Real.log 2 := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  let l := ⌈x/Real.log 2⌉₊
  refine ⟨l,?_,?_⟩
  · rw [Real.log_pow]
    exact (div_le_iff₀ h₂).mp (Nat.le_ceil _)
  · rw [Real.log_pow]
    have h := Nat.ceil_lt_add_one (a:=x/Real.log 2) (by positivity)
    have := (lt_div_iff₀ h₂).mp (sub_lt_iff_lt_add.mpr h)
    linarith

theorem iterationHeight_ge_rate_sq (d : ℕ) {s v : ℝ} (hv : 0 < v) (hs : v ≤ s) :
    (3/4:ℝ)*v^2 ≤ iterationHeight d s v := by
  have hs₀ := hv.trans_le hs
  unfold iterationHeight
  split
  · have h := Real.rpow_le_rpow hv.le hs (by norm_num : (0:ℝ) ≤ 3/2)
    have he : Real.sqrt v*v^(3/2:ℝ) = v^2 := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hv,show (1/2:ℝ)+3/2=2 by norm_num,Real.rpow_two]
    have h₁ := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg v)
    rw [he] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (show (3/4:ℝ)≤Real.pi/3 by linarith [Real.pi_gt_three])
      (sq_nonneg v)
    calc
      _ ≤ (Real.pi/3)*v^2 := h₂
      _ ≤ (Real.pi/3)*(Real.sqrt v*s^(3/2:ℝ)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by ring
  · have h₁ := pow_le_pow_left₀ hv.le hs 2
    exact (mul_le_mul_of_nonneg_right (show (3/4:ℝ)≤Real.pi/4 by linarith [Real.pi_gt_three])
      (sq_nonneg v)).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))

/-- A uniform initial scale for Lemma 4.8. -/
theorem exists_initial_dyadic (hd : 0 < dfix) :
    ∃ v₀ B : ℝ, 3 ≤ v₀ ∧ 0 < B ∧ ∀ {v : ℝ} (hv : 0 < v), v₀ ≤ v →
      ∃ l : ℕ, let S := dyadicDiffusivity hd hv l
        v^(7/4:ℝ) ≤ Real.log ((2:ℝ)^l) ∧
        Real.log ((2:ℝ)^l) ≤ v^(7/4:ℝ)+Real.log 2 ∧
        v ≤ S ∧ S/v-1 ≤ B*v^(-(1/4:ℝ)) ∧ S ≤ 2*v ∧
        dyadicDefect hd hv l ≤ B*v^(-(1/4:ℝ)) ∧
        2*S^(3/2:ℝ) ≤ Real.log ((2:ℝ)^l) ∧
        Real.log ((2:ℝ)^l) ≤ 4*iterationHeight dfix S v ∧
        dyadicDefect hd hv l ≤ S^(-(1/6:ℝ)) := by
  let B := 55296*Real.pi
  have hB : 0 < B := by unfold B; positivity
  have h₁ := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).eventually
    (eventually_ge_atTop (2*B))
  have h₂ := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually
    (eventually_ge_atTop (max 8 (2*B)))
  obtain ⟨v₀,hv₀⟩ := eventually_atTop.1 (h₁.and h₂)
  refine ⟨max 3 v₀,B,le_max_left _ _,hB,?_⟩
  intro v hv hvlarge
  have hv3 : 3 ≤ v := (le_max_left _ _).trans hvlarge
  have hv1 : 1 ≤ v := by linarith
  obtain ⟨hsmall,hlarge⟩ := hv₀ v ((le_max_right _ _).trans hvlarge)
  change 2*B ≤ v^(1/12:ℝ) at hsmall
  change max 8 (2*B) ≤ v^(1/4:ℝ) at hlarge
  have hv8 := (le_max_left _ _).trans hlarge
  have hvB := (le_max_right _ _).trans hlarge
  obtain ⟨l,hlo,hhi⟩ := exists_dyadic_log_ge (v^(7/4:ℝ)) (by positivity)
  let S := dyadicDiffusivity hd hv l
  have hs : v ≤ S := dyadicDiffusivity_ge hd hv l
  have hs₀ := hv.trans_le hs
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hvpow : 1 ≤ v^(7/4:ℝ) := Real.one_le_rpow hv1 (by norm_num)
  have hvpow' : 1+Real.log ((2:ℝ)^l) ≤ 3*v^(7/4:ℝ) := by linarith
  have hE : (18432*Real.pi)*(1+Real.log ((2:ℝ)^l))/v^2 ≤ B*v^(-(1/4:ℝ)) := by
    calc
      _ ≤ (18432*Real.pi)*(3*v^(7/4:ℝ))/v^2 := by gcongr
      _ = _ := by
        rw [← Real.rpow_two]
        have he : (7/4:ℝ)-2= -(1/4:ℝ) := by norm_num
        rw [show (18432*Real.pi)*(3*v^(7/4:ℝ))/v^(2:ℝ) =
          B*(v^(7/4:ℝ)/v^(2:ℝ)) by unfold B; ring,← Real.rpow_sub hv,he]
  have hE' : 0 ≤ (6144*Real.pi)*(1+Real.log ((2:ℝ)^l))/v^2 := by
    have := Real.log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=l))
    positivity
  have hS := dyadicDiffusivity_initial_bound hd hv l
  have hrel : S/v-1 ≤ B*v^(-(1/4:ℝ)) := by
    apply le_trans _ hE
    have h := (div_le_div_of_nonneg_right hS hv.le)
    rw [add_div,div_self hv.ne',div_div,← pow_two] at h
    change S/v ≤ _ at h
    rw [show (18432*Real.pi)*(1+Real.log ((2:ℝ)^l))/v^2 = 3*((6144*Real.pi)*(1+Real.log ((2:ℝ)^l))/v^2) by ring]
    linarith only [h,hE']
  have hBsmall : B*v^(-(1/4:ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hv.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  have hs2 : S ≤ 2*v := (div_le_iff₀ hv).mp (by linarith)
  have hδ := (dyadicDefect_initial_bound hd hv l hs2).trans hE
  have hδ' : B*v^(-(1/4:ℝ)) ≤ S^(-(1/6:ℝ)) := by
    have he : B*v^(-(1/4:ℝ)) ≤ v^(-(1/6:ℝ))/2 := by
      rw [Real.rpow_neg hv.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),
        div_mul_eq_mul_div,← Real.rpow_add hv,show -(1/6:ℝ)+1/4=1/12 by norm_num]
      linarith
    refine he.trans ?_
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hs₀ hs2 (by norm_num))
    rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hv.le,div_eq_mul_inv,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hpow : S^(3/2:ℝ) ≤ 4*v^(3/2:ℝ) := by
    refine (Real.rpow_le_rpow hs₀.le hs2 (by norm_num : (0:ℝ)≤3/2)).trans ?_
    rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hv.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (3/2:ℝ)≤2)).trans (by norm_num)
  have hlow : 2*S^(3/2:ℝ) ≤ Real.log ((2:ℝ)^l) := by
    have hm := mul_le_mul_of_nonneg_right hv8 (by positivity : 0≤v^(3/2:ℝ))
    rw [← Real.rpow_add hv,show (1/4:ℝ)+3/2=7/4 by norm_num] at hm
    linarith
  have hhigh : Real.log ((2:ℝ)^l) ≤ 4*iterationHeight dfix S v := by
    have hm := Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num : (7/4:ℝ)≤2)
    rw [Real.rpow_two] at hm
    have hh := iterationHeight_ge_rate_sq dfix hv hs
    nlinarith
  exact ⟨l,hlo,hhi,hs,hrel,hs2,hδ,hlow,hhigh,hδ.trans hδ'⟩


/-- The short iteration from the initial scale leaves the stronger range
required for the successive wide comparisons. -/
theorem exists_post_initial_threshold {C B : ℝ} (hC : 0 < C) (hB : 0 < B) :
    ∃ v₀ : ℝ, 3 ≤ v₀ ∧ ∀ {v S T L L' : ℝ}, v₀ ≤ v →
      v ≤ S → S ≤ 2*v → S/v-1 ≤ B*v^(-(1/4:ℝ)) → v ≤ T →
      |T/S-1| ≤ C*(B*v^(-(1/4:ℝ))+meanStepF dfix S v*Real.log S) →
      v^(7/4:ℝ) ≤ L → L ≤ v^(7/4:ℝ)+Real.log 2 →
      L ≤ L' → L'-L ≤ C*(Real.log S)^2 →
      T ≤ 4*v ∧ T/v-1 ≤ (B+2*C*(B+1))*v^(-(1/4:ℝ)) ∧
      L' ≤ v^(7/4:ℝ)+1+4*C*(Real.log v)^2 ∧
      4*T^(3/2:ℝ) ≤ L' ∧ L' ≤ 2*iterationHeight dfix T v := by
  have h₁ := eventually_log_sq_le_rpow (by norm_num : (0:ℝ)<8) (by norm_num : (0:ℝ)<1/4)
  have h₂ := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually
    (eventually_ge_atTop (max 64 (C*(B+1))))
  have h₃ := eventually_log_sq_le_rpow (by positivity : 0<1+4*C) (by norm_num : (0:ℝ)<7/4)
  obtain ⟨v₀,hv₀⟩ := eventually_atTop.1 ((Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)).and (h₁.and (h₂.and h₃)))
  refine ⟨max 3 v₀,le_max_left _ _,?_⟩
  intro v S T L L' hvlarge hs hs2 hsrel ht htrel hL hLu hL' hlen
  have hv3 : 3 ≤ v := (le_max_left _ _).trans hvlarge
  have hv : 0 < v := by linarith
  have hs₀ : 0 < S := hv.trans_le hs
  have ht₀ : 0 < T := hv.trans_le ht
  obtain ⟨hlog,hpow,h64,hlogpow⟩ := hv₀ v ((le_max_right _ _).trans hvlarge)
  change 1 ≤ Real.log v at hlog
  change max 64 (C*(B+1)) ≤ v^(1/4:ℝ) at h64
  have hlogs : 1 ≤ Real.log S := hlog.trans (Real.log_le_log hv hs)
  have hlogs' := log_le_twice_of_le_twice (by linarith : 2 ≤ v) hs₀ hs2
  have hslog_sq : (Real.log S)^2 ≤ 4*(Real.log v)^2 := by
    have h := pow_le_pow_left₀ (show 0≤Real.log S by linarith) hlogs' 2
    nlinarith only [h]
  have hf : meanStepF dfix S v*Real.log S ≤ v^(-(1/4:ℝ)) := by
    refine (meanStepF_log_le dfix hv3 hs hlogs).trans ?_
    calc
      _ ≤ 8*(Real.log v)^2/Real.sqrt v := by
        rw [show 8*(Real.log v)^2 = 2*(4*(Real.log v)^2) by ring]
        gcongr
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity),Real.sqrt_eq_rpow,← Real.rpow_add hv,
          show -(1/4:ℝ)+1/2=1/4 by norm_num]
        exact hpow
  have hrel : T/S-1 ≤ C*(B+1)*v^(-(1/4:ℝ)) := by
    calc
      _ ≤ |T/S-1| := le_abs_self _
      _ ≤ _ := htrel
      _ ≤ C*(B*v^(-(1/4:ℝ))+v^(-(1/4:ℝ))) := by gcongr
      _ = _ := by ring
  have hsmall : C*(B+1)*v^(-(1/4:ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hv.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact (le_max_right _ _).trans h64
  have ht2 : T ≤ 2*S := (div_le_iff₀ hs₀).mp (by linarith)
  have ht4 : T ≤ 4*v := by linarith
  have hrel' : T/v-1 ≤ (B+2*C*(B+1))*v^(-(1/4:ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right hrel (show 0≤S/v by positivity)
    have hbound := mul_le_mul_of_nonneg_left ((div_le_iff₀ hv).mpr hs2)
      (show 0≤C*(B+1)*v^(-(1/4:ℝ)) by positivity)
    have he : (T/S-1)*(S/v)=T/v-S/v := by field_simp
    rw [he] at hm
    linarith only [hm,hbound,hsrel]
  have hLbound : L' ≤ v^(7/4:ℝ)+1+4*C*(Real.log v)^2 := by
    linarith only [hLu,hlen,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      mul_le_mul_of_nonneg_left hslog_sq hC.le]
  have htPow : T^(3/2:ℝ) ≤ 16*v^(3/2:ℝ) := by
    refine (Real.rpow_le_rpow ht₀.le ht4 (by norm_num : (0:ℝ)≤3/2)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) hv.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4)
      (by norm_num : (3/2:ℝ)≤2)).trans (by norm_num)
  have hlow : 4*T^(3/2:ℝ) ≤ L' := by
    have hh := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans h64)
      (show 0≤v^(3/2:ℝ) by positivity)
    rw [← Real.rpow_add hv,show (1/4:ℝ)+3/2=7/4 by norm_num] at hh
    linarith
  have hhigh : L' ≤ 2*iterationHeight dfix T v := by
    have hh : 1+4*C*(Real.log v)^2 ≤ v^(7/4:ℝ) := by
      linarith only [hlogpow,one_le_pow₀ hlog (n:=2)]
    have hm := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans h64)
      (show 0≤v^(7/4:ℝ) by positivity)
    rw [← Real.rpow_add hv,show (1/4:ℝ)+7/4=2 by norm_num,Real.rpow_two] at hm
    linarith only [hh,hm,hLbound,iterationHeight_ge_rate_sq dfix hv ht,
      show 0≤v^(7/4:ℝ) by positivity]
  exact ⟨ht4,hrel',hLbound,hlow,hhigh⟩


/-- For the constants in Lemma 4.8, the initial short iteration reaches
a scale with the required range and defect bound. -/
theorem exists_large_iteration_start (hd : 0 < dfix) {C Cstar : ℝ} (hC : 0 < C) :
    ∃ v₀ : ℝ, 3 ≤ v₀ ∧ ∀ {v : ℝ} (hv : 0 < v), v₀ ≤ v →
      (∀ l, let S := dyadicDiffusivity hd hv l
        2*S^(3/2:ℝ) ≤ Real.log ((2:ℝ)^l) →
        Real.log ((2:ℝ)^l) ≤ 4*iterationHeight dfix S v →
        dyadicDefect hd hv l ≤ S^(-(1/6:ℝ)) →
        ∃ j, l ≤ j ∧ Real.log ((2:ℝ)^j/2^l) ≤ C*(Real.log S)^2 ∧
          dyadicDefect hd hv j ≤ Cstar*meanStepF dfix (dyadicDiffusivity hd hv j) v ∧
          |dyadicDiffusivity hd hv j/S-1| ≤ C*(dyadicDefect hd hv l+meanStepF dfix S v*Real.log S)) →
      ∃ j, let T := dyadicDiffusivity hd hv j
        T ≤ 4*v ∧ Real.log ((2:ℝ)^j) ≤ v^(7/4:ℝ)+1+4*C*(Real.log v)^2 ∧
        4*T^(3/2:ℝ) ≤ Real.log ((2:ℝ)^j) ∧
        Real.log ((2:ℝ)^j) ≤ 2*iterationHeight dfix T v ∧
        dyadicDefect hd hv j ≤ Cstar*meanStepF dfix T v := by
  obtain ⟨a,B,ha,hB,h⟩ := exists_initial_dyadic hd
  obtain ⟨b,hb,h'⟩ := exists_post_initial_threshold (dfix:=dfix) hC hB
  refine ⟨max a b,ha.trans (le_max_left _ _),?_⟩
  intro v hv hvlarge hshort
  obtain ⟨l,hlow,hhigh,hs,hrel,hs2,hδ,hr1,hr2,hr3⟩ := h hv ((le_max_left _ _).trans hvlarge)
  obtain ⟨j,hj,hlen,hgood,hchange⟩ := hshort l hr1 hr2 hr3
  have hlog : Real.log ((2:ℝ)^l) ≤ Real.log ((2:ℝ)^j) := by
    rw [Real.log_pow,Real.log_pow]
    gcongr
  rw [Real.log_div (by positivity) (by positivity)] at hlen
  have hchange' : |dyadicDiffusivity hd hv j/dyadicDiffusivity hd hv l-1| ≤
      C*(B*v^(-(1/4:ℝ))+meanStepF dfix (dyadicDiffusivity hd hv l) v*Real.log (dyadicDiffusivity hd hv l)) :=
    hchange.trans (by gcongr)
  obtain ⟨ht4,_,hL,hrange1,hrange2⟩ :=
    h' ((le_max_right _ _).trans hvlarge) hs hs2 hrel (dyadicDiffusivity_ge hd hv j)
      hchange' hlow hhigh hlog hlen
  exact ⟨j,ht4,hL,hrange1,hrange2,hgood⟩

end OrientedLines

