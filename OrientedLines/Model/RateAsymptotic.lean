module

public import OrientedLines.Model.RateEnergy

/-! # Uniform comparison at real rates for the fixed rate-one stream -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


/-- The normalization ℓᵣ,ᵢ in the proof of Proposition 4.7. -/
noncomputable def rateWeight (d l : ℕ) (i : Axis) : ℝ :=
  if i.val<d then (Real.log ((2:ℝ)^l)/iterationLambda d 1)^(1/iterationPower d) else 1

/-- The limiting normalized coefficient on the positive real axis. -/
noncomputable def rateTarget (d : ℕ) (v : ℝ) (i : Axis) : ℝ :=
  if i.val<d then (if d=2 then v^(-(1/3:ℝ)) else 1) else v

noncomputable def fixedRateMultipliers (hd : 0<dfix) (l : ℕ) : StreamMultipliers dfix (2*Real.pi) :=
  dyadicMultipliers dfix (dyadicDiffusivity_pos hd (by norm_num : (0:ℝ)<1) l)
    (by norm_num : (0:ℝ)<1) l

theorem rateWeight_pos (d : ℕ) {l : ℕ} (hl : 0<l) (i : Axis) : 0<rateWeight d l i := by
  unfold rateWeight
  split
  · have hlog : 0<Real.log ((2:ℝ)^l) := by
      rw [Real.log_pow]
      positivity
    have hL := iterationLambda_pos d (by norm_num : (1:ℝ)≤1)
    positivity
  · norm_num

theorem rateTarget_bounds (d : ℕ) {v V : ℝ} (hv : 1≤v) (hV : v≤V) (i : Axis) :
    V⁻¹≤rateTarget d v i ∧ rateTarget d v i≤V := by
  have hv₀ : 0<v := by linarith
  have hV₁ := hv.trans hV
  have hV₀ : 0<V := by linarith
  unfold rateTarget
  split
  · split
    · refine ⟨?_,(Real.rpow_le_one_of_one_le_of_nonpos hv (by norm_num)).trans hV₁⟩
      rw [← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_nonpos hv₀ hV (by norm_num : (-1:ℝ)≤0)).trans
        (Real.rpow_le_rpow_of_exponent_le hv (by norm_num))
    · exact ⟨inv_le_one_of_one_le₀ hV₁,hV₁⟩
  · exact ⟨(inv_le_one_of_one_le₀ hV₁).trans hv,hV⟩

theorem rateTarget_oriented_eq (d : ℕ) {v : ℝ} (hv : 0<v) (i : Axis) (hi : i.val<d) :
    rateTarget d v i=(iterationLambda d 1/iterationLambda d v)^(1/iterationPower d) := by
  unfold rateTarget iterationLambda iterationPower
  rw [if_pos hi]
  split
  · rw [Real.sqrt_one,mul_one,show Real.pi/3/(Real.pi*Real.sqrt v/3)=(Real.sqrt v)⁻¹ by field_simp]
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg_one,← Real.rpow_mul hv.le,← Real.rpow_mul hv.le]
    norm_num
  · rw [div_self (by positivity),Real.one_rpow]

/-- The normalized coefficients in the canonical flux block have the
large-rate asymptotic, uniformly on compact intervals. -/
theorem exists_rateWeight_asymptotic (hdim : dfix=2∨dfix=3) :
    ∃ v₀ : ℝ, 128≤v₀ ∧ ∀ V : ℝ, v₀≤V →
      ∃ K : ℝ, 0<K ∧ ∃ lmin : ℕ, 0<lmin ∧ ∀ {v : ℝ} (hv : 0<v), v₀≤v → v≤V →
        ∀ l, lmin≤l → ∀ i,
        let hd : 0<dfix := by omega
        let s := dyadicDiffusivity hd hv l
        let b := lineWeights dfix s v
        let a := rateWeight dfix l
        let e := (Real.log ((2:ℝ)^l))^(-iterationExponent dfix/iterationPower dfix)
        |b i/a i-rateTarget dfix v i|≤K*e ∧ dyadicDefect hd hv l≤K*e^2 := by
  obtain ⟨v₀,hv₀,h⟩ := lemma_4_9 hdim
  refine ⟨v₀,hv₀,?_⟩
  intro V hV
  obtain ⟨K,hK,lmin,h'⟩ := h V hV
  let A := (iterationLambda dfix 1)^(1/iterationPower dfix)
  have hA : 0<A := Real.rpow_pos_of_pos (iterationLambda_pos dfix (by norm_num)) _
  refine ⟨K*(1+A),by positivity,max 1 lmin,by omega,?_⟩
  intro v hv hvlarge hvV l hl i hd s b a e
  have hh := h' hv hvlarge hvV l ((le_max_right _ _).trans hl)
  have hl₀ : 0<l := by omega
  have hW : 0<Real.log ((2:ℝ)^l) := by rw [Real.log_pow]; positivity
  have hL := iterationLambda_pos dfix (by norm_num : (1:ℝ)≤1)
  have hv1 : 1≤v := by linarith only [hv₀,hvlarge]
  have hLv := iterationLambda_pos dfix hv1
  have he : 0<e := Real.rpow_pos_of_pos hW _
  have heq : e^2=(Real.log ((2:ℝ)^l))^(-2*iterationExponent dfix/iterationPower dfix) := by
    unfold e
    rw [← Real.rpow_two,← Real.rpow_mul hW.le]
    ring_nf
  refine ⟨?_,?_⟩
  · by_cases hi : i.val<dfix
    · unfold b a lineWeights rateWeight
      rw [if_pos hi,if_pos hi,rateTarget_oriented_eq dfix hv i hi]
      rw [Real.div_rpow hW.le hL.le,div_div_eq_mul_div,
        Real.div_rpow hL.le hLv.le,div_eq_mul_inv (iterationLambda dfix 1 ^ (1/iterationPower dfix)),
        ← Real.rpow_neg hLv.le,show -(1/iterationPower dfix)= -1/iterationPower dfix by ring]
      have he' : s*A/Real.log ((2:ℝ)^l)^(1/iterationPower dfix)-
          A*(iterationLambda dfix v)^(-1/iterationPower dfix) =
          A*(s/Real.log ((2:ℝ)^l)^(1/iterationPower dfix)-
            (iterationLambda dfix v)^(-1/iterationPower dfix)) := by ring
      rw [he',abs_mul,abs_of_pos hA]
      have hm := mul_le_mul_of_nonneg_left hh.1 hA.le
      change A*|s/Real.log ((2:ℝ)^l)^(1/iterationPower dfix)-
        (iterationLambda dfix v)^(-1/iterationPower dfix)|≤A*(K*e) at hm
      linarith only [hm,mul_nonneg hK.le he.le]
    · simp [b,a,lineWeights,rateWeight,rateTarget,hi]
      positivity
  · rw [heq]
    exact hh.2.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hK.le hA.le])
      (Real.rpow_nonneg hW.le _))

/-- At its own normalization each gradient diagonal entry differs from 1
by at most the trace defect. -/
theorem gradientEntry_canonical_bounds (hd : 0<dfix) {v : ℝ} (hv : 0<v) (l : ℕ) (i : Axis) :
    let s := dyadicDiffusivity hd hv l
    let b := lineWeights dfix s v
    let m := dyadicMultipliers dfix (dyadicDiffusivity_pos hd hv l) hv l
    1≤gradientEntry l hv m b i ∧ gradientEntry l hv m b i≤1+dyadicDefect hd hv l := by
  intro s b m
  have hb : ∀ j,0<b j := lineWeights_pos dfix (dyadicDiffusivity_pos hd hv l) hv
  have hc := dyadic_canonical hd hv l (dyadicDiffusivity_pos hd hv l)
  have hlo (j : Axis) : 1≤gradientEntry l hv m b j := by
    have h := gradientEntry_lower l hv m b hb hc j
    change b j/b j≤gradientEntry l hv m b j at h
    simpa only [div_self (hb j).ne'] using h
  have he : dyadicDefect hd hv l=∑ j, (gradientEntry l hv m b j-1) :=
    defect_eq_sum_gradientEntry l hv m b hb
  have hhi := Finset.single_le_sum (f:=fun j=>gradientEntry l hv m b j-1)
    (fun j _=>sub_nonneg.mpr (hlo j)) (Finset.mem_univ i)
  rw [← he] at hhi
  exact ⟨hlo i,by linarith⟩


/-- The fixed stream agrees with the cutoff at the adapted Fourier parameter
v s(1), for all real positive rates. -/
theorem fixedRateMultipliers_eq (hd : 0<dfix) {v : ℝ} (hv : 0<v) (l : ℕ) :
    let s₁ := dyadicDiffusivity hd (by norm_num : (0:ℝ)<1) l
    dyadicMultipliers dfix (show 0<v*s₁ by
      exact mul_pos hv (dyadicDiffusivity_pos hd (by norm_num : (0:ℝ)<1) l)) hv l =
      fixedRateMultipliers hd l := by
  intro s₁
  exact dyadicMultipliers_eq_of_scale dfix (dyadicDiffusivity_pos hd (by norm_num : (0:ℝ)<1) l)
    (by norm_num) hv (mul_pos hv (dyadicDiffusivity_pos hd (by norm_num : (0:ℝ)<1) l))
    hv rfl (by ring) l

/-- The power controlling the real-rate errors can be made uniformly as
small as desired at sufficiently large dyadic lengths. -/
theorem exists_rate_error_threshold (d : ℕ) {η : ℝ} (hη : 0<η) :
    ∃ l₀ : ℕ, 0<l₀ ∧ ∀ l, l₀≤l →
      1≤Real.log ((2:ℝ)^l) ∧
      (Real.log ((2:ℝ)^l))^(-iterationExponent d/iterationPower d)≤η := by
  have hp := iterationPower_bounds d
  have ha := iterationExponent_bounds d
  have hp₀ : 0 < iterationPower d := by linarith only [hp.1]
  have ha₀ : 0 < iterationExponent d := by linarith only [ha.1]
  have hlim := tendsto_rpow_neg_atTop (div_pos ha₀ hp₀)
  obtain ⟨A,hA⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 η hη)
  obtain ⟨l₀,hl₀,_⟩ := exists_dyadic_log_ge (max 1 A) (by positivity)
  refine ⟨max 1 l₀,by omega,?_⟩
  intro l hl
  have hh : max 1 A≤Real.log ((2:ℝ)^l) := by
    refine hl₀.trans ?_
    rw [Real.log_pow,Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_trans (le_max_right 1 l₀) hl))
      (Real.log_nonneg (by norm_num))
  exact ⟨(le_max_left _ _).trans hh,by
    rw [neg_div]
    exact (hA _ ((le_max_right _ _).trans hh)).le⟩

/-- A uniform quantitative bound on the fixed-gauge gradient and flux
energies on compact intervals of large real rates. This is the real-axis
estimate used in the holomorphic continuation. -/
theorem exists_fixedRate_diagonal_asymptotic (hdim : dfix=2∨dfix=3) :
    ∃ v₀ : ℝ, 128≤v₀ ∧ ∀ V : ℝ, v₀≤V →
      ∃ K : ℝ, 0<K ∧ ∃ l₀ : ℕ, 0<l₀ ∧ ∀ {v : ℝ} (hv : 0<v), v₀≤v → v≤V →
        ∀ l, l₀≤l → ∀ i,
        let hd : 0<dfix := by omega
        let a := rateWeight dfix l
        let m := fixedRateMultipliers hd l
        let e := (Real.log ((2:ℝ)^l))^(-iterationExponent dfix/iterationPower dfix)
        |gradientEntry l hv m a i-rateTarget dfix v i|≤K*e ∧
        |dyadicEnergy l hv m a (Sum.elim 0 (Pi.single i 1))-(rateTarget dfix v i)⁻¹|≤K*e := by
  obtain ⟨v₀,hv₀,h⟩ := exists_rateWeight_asymptotic hdim
  refine ⟨v₀,hv₀,?_⟩
  intro V hV
  have hV128 := hv₀.trans hV
  have hV₀ : 0<V := by linarith only [hV128]
  have hV1 : 1≤V := by linarith only [hV128]
  obtain ⟨K,hK,l₁,hl₁,h'⟩ := h V hV
  obtain ⟨l₂,hl₂,hsmall⟩ := exists_rate_error_threshold dfix (η:=1/(2*V*K)) (by positivity)
  obtain ⟨C,hC,hpath⟩ := exists_gradientEntry_root_path V (by linarith only [hV128])
  let A := (iterationLambda dfix 1)^(1/iterationPower dfix)
  have hA : 0<A := Real.rpow_pos_of_pos (iterationLambda_pos dfix (by norm_num)) _
  let R := C*(2*V*A)^(1/4:ℝ)*Real.sqrt (V^2*(V+1))
  have hR : 0≤R := by unfold R; positivity
  let M := V+K*(V+2)
  have hM : 0<M := by unfold M; positivity
  let K' := (2*Real.sqrt M*R+R^2)+K*(V+2)+2*V^2*K
  have hK' : 0<K' := by unfold K'; positivity
  refine ⟨K',hK',max l₁ l₂,hl₁.trans_le (le_max_left _ _),?_⟩
  intro v hv hvlarge hvV l hl i hd a m e
  have hv128 := hv₀.trans hvlarge
  have hv3 : 3≤v := by linarith only [hv128]
  have hv1 : 1≤v := by linarith only [hv128]
  have hl1 : l₁≤l := (le_max_left _ _).trans hl
  have hl2 : l₂≤l := (le_max_right _ _).trans hl
  have hapos : ∀ j,0<a j := rateWeight_pos dfix (hl₁.trans_le hl1)
  let s := dyadicDiffusivity hd hv l
  let s₁ := dyadicDiffusivity hd (by norm_num : (0:ℝ)<1) l
  let b := lineWeights dfix s v
  let m₀ := dyadicMultipliers dfix (dyadicDiffusivity_pos hd hv l) hv l
  have hs := dyadicDiffusivity_pos hd hv l
  have hsv := dyadicDiffusivity_ge hd hv l
  have hs₁ := dyadicDiffusivity_pos hd (by norm_num : (0:ℝ)<1) l
  have hb : ∀ j,0<b j := lineWeights_pos dfix hs hv
  let t := v*s₁
  have ht : 0<t := mul_pos hv hs₁
  have hteq : dyadicMultipliers dfix ht hv l=m := fixedRateMultipliers_eq hd hv l
  obtain ⟨hslow,hshigh⟩ := dyadicDiffusivity_rate_comparison hd hv1 l
  have hst : s≤t := hshigh
  have hts : t≤v^2*s := by
    have h := (div_le_iff₀ hv).mp hslow
    change s₁≤s*v at h
    have h' := mul_le_mul_of_nonneg_left h hv.le
    unfold t
    linarith only [h']
  obtain ⟨hW,hη⟩ := hsmall l hl2
  have hW₀ : 0<Real.log ((2:ℝ)^l) := by linarith only [hW]
  have he : 0<e := Real.rpow_pos_of_pos hW₀ _
  have he1 : e≤1 := Real.rpow_le_one_of_one_le_of_nonpos hW
    (div_nonpos_of_nonpos_of_nonneg (by linarith [(iterationExponent_bounds dfix).1])
      (by linarith [(iterationPower_bounds dfix).1]))
  have hKe : K*e≤1/(2*V) := by
    calc
      _ ≤ K*(1/(2*V*K)) := by
        change e≤1/(2*V*K) at hη
        gcongr
      _ = _ := by field_simp
  have hKe1 : K*e≤1 := hKe.trans (by
    rw [div_le_one₀ (by positivity)]
    linarith)
  have hratio (j : Axis) : |b j/a j-rateTarget dfix v j|≤K*e := (h' hv hvlarge hvV l hl1 j).1
  have hdef := (h' hv hvlarge hvV l hl1 i).2
  change dyadicDefect hd hv l≤K*e^2 at hdef
  have hdef' : dyadicDefect hd hv l≤K*e := hdef.trans
    (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left he1 he.le] : e^2≤e) hK.le)
  have hratio_bounds (j : Axis) : 1/(2*V)≤b j/a j ∧ b j/a j≤V+1 := by
    have htarg := rateTarget_bounds dfix hv1 hvV j
    have hh := abs_le.mp (hratio j)
    have heq : V⁻¹=2*(1/(2*V)) := by field_simp
    rw [heq] at htarg
    exact ⟨by linarith only [htarg.1,hh.1,hKe],by linarith only [htarg.2,hh.2,hKe1]⟩
  have hg0 (j : Axis) : 0≤gradientEntry l hv m₀ a j := by
    have h := gradientEntry_lower l hv m₀ a hapos (dyadic_canonical hd hv l hs) j
    exact (div_nonneg (hb j).le (hapos j).le).trans h
  have hg1 (j : Axis) : 0≤gradientEntry l hv m a j := by
    rw [← hteq]
    have h := gradientEntry_lower l hv (dyadicMultipliers dfix ht hv l) a hapos
      (dyadic_canonical hd hv l ht) j
    exact (div_nonneg (hb j).le (hapos j).le).trans h
  have hg : |gradientEntry l hv m₀ a i-rateTarget dfix v i|≤K*(V+2)*e := by
    have hh := gradientEntry_canonical_bounds hd hv l i
    change 1≤gradientEntry l hv m₀ b i ∧
      gradientEntry l hv m₀ b i≤1+dyadicDefect hd hv l at hh
    have heq := gradientEntry_change l hv m₀ b a hb i
    have hL : b i/a i≤gradientEntry l hv m₀ a i := by
      rw [heq]
      exact le_mul_of_one_le_right (div_nonneg (hb i).le (hapos i).le) hh.1
    have hU : gradientEntry l hv m₀ a i-b i/a i≤(V+1)*(K*e) := by
      rw [heq]
      have h := mul_le_mul_of_nonneg_left hh.2 (div_nonneg (hb i).le (hapos i).le)
      have h' := mul_le_mul (hratio_bounds i).2 hdef'
        (dyadicDefect_nonneg hd hv l) (by positivity : 0≤V+1)
      linarith only [h,h']
    have hn := mul_nonneg (show 0≤K*(V+1) by positivity) he.le
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [hL,(abs_le.mp (hratio i)).1,hn]
    · linarith only [hU,(abs_le.mp (hratio i)).2]
  have hgM : gradientEntry l hv m₀ a i≤M := by
    have hh := (abs_le.mp hg).2
    have htarg := (rateTarget_bounds dfix hv1 hvV i).2
    unfold M
    linarith only [hh,htarg,mul_le_mul_of_nonneg_left he1 (show 0≤K*(V+2) by positivity)]
  have hpow : s^(-(1/4:ℝ))≤(2*V*A)^(1/4:ℝ)*e := by
    have hi : (0:Axis).val<dfix := hd
    have h0 := (hratio_bounds 0).1
    change 1/(2*V)≤lineWeights dfix s v (0:Axis)/rateWeight dfix l 0 at h0
    rw [lineWeights,if_pos hi] at h0
    have h0' := (le_div_iff₀ (hapos 0)).mp h0
    have hweight : rateWeight dfix l 0=(Real.log ((2:ℝ)^l))^(1/iterationPower dfix)/A := by
      unfold rateWeight A
      rw [if_pos hi,Real.div_rpow hW₀.le (iterationLambda_pos dfix (by norm_num)).le]
    change 1/(2*V)*rateWeight dfix l 0≤s at h0'
    rw [hweight] at h0'
    have hlow : (Real.log ((2:ℝ)^l))^(1/iterationPower dfix)/(2*V*A)≤s := by
      rw [show Real.log ((2:ℝ)^l)^(1/iterationPower dfix)/(2*V*A)=
          1/(2*V)*(Real.log ((2:ℝ)^l)^(1/iterationPower dfix)/A) by ring]
      exact h0'
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by norm_num : -(1/4:ℝ)≤0)).trans ?_
    rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul hW₀.le,
      Real.rpow_neg (by positivity : 0≤2*V*A),div_inv_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hp₀ : 0 < iterationPower dfix := by linarith [(iterationPower_bounds dfix).1]
    exact Real.rpow_le_rpow_of_exponent_le hW (by
      rw [show (1/iterationPower dfix)*(-(1/4:ℝ))= -(1/4)/iterationPower dfix by ring]
      exact div_le_div_of_nonneg_right (by linarith [(iterationExponent_bounds dfix).2]) hp₀.le)
  have hroot : |Real.sqrt (gradientEntry l hv m a i)-Real.sqrt (gradientEntry l hv m₀ a i)|≤R*e := by
    rcases hdim with hdim|hdim
    · subst dfix
      have hB : lineWeights 2 t v i/a i≤V^2*(V+1) := by
        have hbt : lineWeights 2 t v i≤V^2*b i := by
          unfold b lineWeights
          split
          · exact hts.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le hvV 2) hs.le)
          · exact le_mul_of_one_le_left hv.le (one_le_pow₀ hV1)
        have hh := div_le_div_of_nonneg_right hbt (hapos i).le
        rw [mul_div_assoc] at hh
        exact hh.trans (mul_le_mul_of_nonneg_left (hratio_bounds i).2 (sq_nonneg V))
      have hpath' := hpath l hv hs ht hv3 hvV hsv hst hts a hapos i
        (show 0≤V^2*(V+1) by positivity) hB
      rw [hteq] at hpath'
      refine hpath'.trans ?_
      unfold R
      have hh := mul_le_mul_of_nonneg_left hpow (show 0≤C*Real.sqrt (V^2*(V+1)) by positivity)
      linarith only [hh]
    · subst dfix
      have heq : m=m₀ := hteq.symm.trans (dyadicStreamCutoff_three_parameter_eq ht hs hv l)
      rw [heq,sub_self,abs_zero]
      positivity
  have hgdiff : |gradientEntry l hv m a i-gradientEntry l hv m₀ a i|≤(2*Real.sqrt M*R+R^2)*e := by
    have h := abs_sub_le_of_root_relative (hg1 i) (hg0 i) hM.le hR he.le he1
      (by norm_num : (0:ℝ)≤1) (by simpa only [mul_one] using hgM)
      (by simpa only [Real.sqrt_one,mul_one] using hroot)
    simpa only [mul_one] using h
  constructor
  · have hh := abs_add_le (gradientEntry l hv m a i-gradientEntry l hv m₀ a i)
      (gradientEntry l hv m₀ a i-rateTarget dfix v i)
    rw [sub_add_sub_cancel] at hh
    refine hh.trans ?_
    unfold K'
    linarith only [hgdiff,hg,show 0≤2*V^2*K*e by positivity]
  · have hflux : dyadicEnergy l hv m a (Sum.elim 0 (Pi.single i 1))=a i/b i := by
      rw [← hteq]
      exact dyadicEnergy_flux l hv _ a hapos (dyadic_canonical hd hv l ht) i
    rw [hflux]
    have htarg := rateTarget_bounds dfix hv1 hvV i
    have htargetpos : 0<rateTarget dfix v i := (inv_pos.mpr hV₀).trans_le htarg.1
    have hprod : 1/(2*V^2)≤(b i/a i)*rateTarget dfix v i := by
      calc
        _ = 1/(2*V)*V⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul (hratio_bounds i).1 htarg.1 (inv_nonneg.2 hV₀.le)
          (div_nonneg (hb i).le (hapos i).le)
    have hratio₀ : 0<b i/a i := div_pos (hb i) (hapos i)
    have heq : a i/b i-(rateTarget dfix v i)⁻¹ =
      (rateTarget dfix v i-b i/a i)/((b i/a i)*rateTarget dfix v i) := by
      field_simp [ne_of_gt (hapos i),ne_of_gt (hb i),htargetpos.ne']
    rw [heq,abs_div,abs_sub_comm,abs_of_pos (mul_pos hratio₀ htargetpos)]
    calc
      _ ≤ (K*e)/(1/(2*V^2)) := div_le_div₀ (mul_nonneg hK.le he.le) (hratio i) (by positivity) hprod
      _ = 2*V^2*K*e := by field_simp
      _ ≤ _ := by
        unfold K'
        linarith only [mul_nonneg (show 0≤2*Real.sqrt M*R+R^2+K*(V+2) by positivity) he.le]

end OrientedLines

