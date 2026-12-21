module

public import OrientedLines.Model.LargeIterationSum
public import OrientedLines.Analysis.RateComparison

/-! # Comparison of expected energies at different real rates -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


namespace Analysis
open AddCircle
variable {ι : Type*} [Fintype ι] {T : ℝ} [Fact (0<T)]

/-- Multiplying all coefficients of the Fourier symbol by a positive scalar
does not change any multiplier when the cutoff set is kept fixed. -/
theorem cutLp_mul_coeff_eq {σ τ : ι→ℝ} {v : ℝ} (hv : 0<v) (hτ : τ=fun i=>v*σ i)
    (K : Cutoff σ T) (K' : Cutoff τ T) (hset : K.set=K'.set) (j : ι) :
    cutLp K j=cutLp K' j := by
  subst τ
  apply Lp.ext
  filter_upwards [(memLp_cutMul _ K.measurableSet' K.bound_pos K.le_denom j 2).coeFn_toLp,
    (memLp_cutMul _ K'.measurableSet' K'.bound_pos K'.le_denom j 2).coeFn_toLp] with θ h₁ h₂
  change cutLp K j θ=cutMul _ _ j θ at h₁
  change cutLp K' j θ=cutMul _ _ j θ at h₂
  rw [h₁,h₂,← hset]
  by_cases hθ : θ∈K.set
  · have hden : 0<denom σ θ := K.bound_pos.trans_le (K.le_denom θ hθ)
    have he : denom (fun i=>v*σ i) θ=v*denom σ θ := by
      unfold denom
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _=>by ring
    simp only [cutMul,Set.indicator_of_mem hθ,he,Complex.ofReal_mul]
    field_simp [hv.ne',hden.ne']
  · simp [cutMul,hθ]

end Analysis

/-- Scaling the rate and the two parameters simultaneously leaves the
actual dyadic stream unchanged. -/
theorem dyadicMultipliers_scale_eq (d : ℕ) {s u v : ℝ} (hs : 0<s) (hu : 0<u) (hv : 0<v) (l : ℕ) :
    dyadicMultipliers d (show 0<v*s by positivity) (show 0<v*u by positivity) l =
      dyadicMultipliers d hs hu l := by
  funext i j
  let σ := lineStreamDiagonal d s u i
  let σ' := lineStreamDiagonal d (v*s) (v*u) i
  have hσ : σ'=fun j=>v*σ j := by funext k; unfold σ' σ lineStreamDiagonal; split <;> simp [*]
  let K := ballComplCutoff (T:=2*Real.pi) (lineStreamDiagonal_pos hs hu i)
    (show 0<(2:ℝ)⁻¹^l by positivity)
  let K' := ballComplCutoff (T:=2*Real.pi) (lineStreamDiagonal_pos
    (show 0<v*s by positivity) (show 0<v*u by positivity) i)
    (show 0<(2:ℝ)⁻¹^l by positivity)
  change cutLp K' j=cutLp K j
  have he : K.set=K'.set := by simp [K,K']
  exact (cutLp_mul_coeff_eq hv hσ K K' he j).symm


theorem dyadicMultipliers_eq_of_scale (d : ℕ) {s u v s' u' : ℝ}
    (hs : 0<s) (hu : 0<u) (hv : 0<v) (hs' : 0<s') (hu' : 0<u')
    (he : s'=v*s) (he' : u'=v*u) (l : ℕ) :
    dyadicMultipliers d hs' hu' l=dyadicMultipliers d hs hu l := by
  subst s'
  subst u'
  exact dyadicMultipliers_scale_eq d hs hu hv l

namespace Discrete.Box
variable {d : ℕ} (U : Box d)

theorem energy_rate_comparison {v : ℝ} (hv : 1≤v) (κ : Site d→Fin d→Fin d→ℝ) (z : EdgePair d) :
    v⁻¹*U.energy (fun _ _=>1) κ z≤U.energy (fun _ _=>v) κ z ∧
    U.energy (fun _ _=>v) κ z≤v*U.energy (fun _ _=>1) κ z := by
  have hv₀ : 0<v := by linarith
  simp only [U.energy_eq,U.edgeInner_mulHom_const]
  have h := rate_form_le (U.edgeInner_self_nonneg z.1)
    (U.edgeInner_self_nonneg (z.2-U.streamOp κ z.1)) hv₀ (by norm_num : (0:ℝ)<1)
  have hi : v⁻¹≤v := (inv_le_one_of_one_le₀ hv).trans hv
  simpa only [div_one,one_div,inv_one,one_mul,min_eq_right hi,max_eq_left hi] using h

/-- Minimizing a common pair at the two rates preserves the comparison. -/
theorem coarseForm_rate_comparison (hU : 0<U.volume) {v : ℝ} (hv : 1≤v)
    (κ : Site d→Fin d→Fin d→ℝ) (P : Datum d) :
    v⁻¹*U.coarseForm (fun _ _=>1) κ P.1 P.2≤U.coarseForm (fun _ _=>v) κ P.1 P.2 ∧
    U.coarseForm (fun _ _=>v) κ P.1 P.2≤v*U.coarseForm (fun _ _=>1) κ P.1 P.2 := by
  have h₁ : ∀ (_x : Site d) (_i : Fin d), (0:ℝ)<1 := fun _ _=>by norm_num
  have hv₀ : ∀ (_x : Site d) (_i : Fin d), 0<v := fun _ _=>by linarith
  let z₁ := U.minimiser hU h₁ κ P
  let zv := U.minimiser hU hv₀ κ P
  have hz₁ := U.isAdmissible_minimiser hU h₁ κ P
  have hzv := U.isAdmissible_minimiser hU hv₀ κ P
  rw [U.coarseForm_eq_of_isMin (fun x i=>(h₁ x i).le) hz₁ (fun z hz=>U.energy_minimiser_le hU h₁ κ P hz),
    U.coarseForm_eq_of_isMin (fun x i=>(hv₀ x i).le) hzv (fun z hz=>U.energy_minimiser_le hU hv₀ κ P hz)]
  refine ⟨?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (U.energy_minimiser_le hU h₁ κ P hzv)
      (by positivity)).trans (U.energy_rate_comparison hv κ zv).1
  · exact (U.energy_minimiser_le hU hv₀ κ P hz₁).trans (U.energy_rate_comparison hv κ z₁).2

end Discrete.Box

/-- The canonical flux coefficient is comparable at rates 1 and v, for
every v ≥ 1, without changing the stream used in the comparison. -/
theorem dyadicDiffusivity_rate_comparison (hd : 0<dfix) {v : ℝ} (hv : 1≤v) (l : ℕ) :
    let hv₀ : 0<v := by linarith
    let s₁ := dyadicDiffusivity hd (by norm_num : (0:ℝ)<1) l
    let sv := dyadicDiffusivity hd hv₀ l
    s₁/v≤sv ∧ sv≤v*s₁ := by
  intro hv₀ s₁ sv
  have h1 : (0:ℝ)<1 := by norm_num
  let m := dyadicMultipliers dfix h1 h1 l
  let P : Datum 3 := (0,Pi.single (0:Axis) 1)
  let F (w : ℝ) (ω : Environment dfix) := (dyadicBox l).coarseForm
    (fun _ _=>w) (multiplierPlaquette m ω) P.1 P.2
  have hF (w : ℝ) (hw : 0<w) : Integrable (F w) (environmentLaw dfix) :=
    (dyadicBox l).integrable_coarseForm (fun _ _=>hw.le)
      (measurable_multiplierPlaquette m) (memLp_multiplierPlaquette m) P
  have hflux (w : ℝ) (hw : 0<w) : ∫ ω,F w ω ∂environmentLaw dfix =
      (dyadicDiffusivity hd hw l)⁻¹ := by
    have h := dyadic_canonical hd hw l hw
    have he : dyadicMultipliers dfix hw hw l=m := by
      exact dyadicMultipliers_eq_of_scale dfix h1 h1 hw hw hw (by ring) (by ring) l
    rw [he] at h
    unfold F
    simp_rw [Box.coarseForm_eq_coarseBil _ (dyadicBox_pos l) (fun _ _=>hw)]
    change (dyadicBox l).meanCoarseBil (environmentLaw dfix) (dyadicBox_pos l)
      (fun _ _=>hw) (multiplierPlaquette m) P P = _
    rw [h.1 P P]
    simp [P,Pi.single_apply,lineWeights,hd]
    change (dyadicBox l).meanCoarseBil (environmentLaw dfix) (dyadicBox_pos l)
      (fun _ _=>hw) (multiplierPlaquette m) (0:Datum 3) (0:Datum 3)=0
    rw [← zero_smul ℝ (0:Datum 3),Box.meanCoarseBil_smul_left,zero_mul]
  have hlow : v⁻¹*(∫ ω,F 1 ω ∂environmentLaw dfix)≤∫ ω,F v ω ∂environmentLaw dfix := by
    rw [← integral_const_mul]
    exact integral_mono ((hF 1 h1).const_mul _) (hF v hv₀) fun ω=>
      ((dyadicBox l).coarseForm_rate_comparison (dyadicBox_pos l) hv (multiplierPlaquette m ω) P).1
  have hhigh : (∫ ω,F v ω ∂environmentLaw dfix)≤v*(∫ ω,F 1 ω ∂environmentLaw dfix) := by
    rw [← integral_const_mul]
    exact integral_mono (hF v hv₀) ((hF 1 h1).const_mul _) fun ω=>
      ((dyadicBox l).coarseForm_rate_comparison (dyadicBox_pos l) hv (multiplierPlaquette m ω) P).2
  rw [hflux 1 h1,hflux v hv₀] at hlow hhigh
  change v⁻¹*s₁⁻¹≤sv⁻¹ at hlow
  change sv⁻¹≤v*s₁⁻¹ at hhigh
  have hs₁ : 0<s₁ := dyadicDiffusivity_pos hd h1 l
  have hsv : 0<sv := dyadicDiffusivity_pos hd hv₀ l
  constructor
  · rw [← div_eq_mul_inv] at hhigh
    have h := (div_le_div_iff₀ hsv hs₁).mp (show 1/sv≤v/s₁ by simpa only [one_div] using hhigh)
    exact (div_le_iff₀ hv₀).mpr (by linarith only [h])
  · rw [← mul_inv] at hlow
    exact (inv_le_inv₀ (by positivity) hsv).mp hlow


/-- The square-root gauge comparison for a single normalized diagonal
entry, in any fixed positive normalization. -/
theorem exists_gradientEntry_root_change :
    ∃ C : ℝ, 0≤C ∧ ∀ (l : ℕ) {v s t : ℝ} (hv : 0<v) (hs : 0<s) (ht : 0<t),
      3≤v → v≤s → 1≤t/s → t/s≤2 → ∀ (a : Axis→ℝ) (_ha : ∀ i,0<a i) (i : Axis),
      let m := dyadicMultipliers 2 hs hv l
      let m' := dyadicMultipliers 2 ht hv l
      |Real.sqrt (gradientEntry l hv m' a i)-Real.sqrt (gradientEntry l hv m a i)|≤
        C*s^(-(1/4:ℝ))*Real.sqrt (lineWeights 2 s v i/a i) := by
  obtain ⟨C,hC,h⟩ := exists_gauge_energy_root_constant
  refine ⟨C,hC,?_⟩
  intro l v s t hv hs ht hv3 hvs hratio hratio' a ha i m m'
  let b := lineWeights 2 s v
  have hb : ∀ j,0<b j := lineWeights_pos 2 hs hv
  let p : Axis→ℝ := Pi.single i (Real.sqrt (b i)/Real.sqrt (a i))
  have hp : (fun j : Axis=>p j/Real.sqrt (b j))=
      (fun j : Axis=>(Pi.single i 1 : Axis→ℝ) j/Real.sqrt (a j)) := by
    funext j
    by_cases hij : j=i
    · subst j
      simp only [p,Pi.single_eq_same]
      field_simp [ne_of_gt (Real.sqrt_pos.2 (hb i)),ne_of_gt (Real.sqrt_pos.2 (ha i))]
    · simp [p,hij]
  have hsum : (∑ j,p j^2)=b i/a i := by
    simp only [p,Pi.single_apply,apply_ite (fun x : ℝ=>x^2),zero_pow two_ne_zero]
    simp [div_pow,Real.sq_sqrt (hb i).le,Real.sq_sqrt (ha i).le]
  have h' := h (dyadicBox l) (2^l) l (fun _=>rfl) le_rfl s t v hs ht hv hvs
    (by linarith) hratio' p 0
  change |Real.sqrt (∫ ω,(dyadicBox l).coarseForm (fun _ _=>v) (multiplierPlaquette m' ω)
      (fun j=>p j/Real.sqrt (b j)) 0 ∂environmentLaw 2)-
    Real.sqrt (∫ ω,(dyadicBox l).coarseForm (fun _ _=>v) (multiplierPlaquette m ω)
      (fun j=>p j/Real.sqrt (b j)) 0 ∂environmentLaw 2)|≤_ at h'
  rw [hp,hsum] at h'
  have hentry (u : ℝ) (hu : 0<u) := gradientEntry_eq_coarseForm l (by decide : 0<2) hv hu a ha i
  have hentry' (u : ℝ) (hu : 0<u) :
      gradientEntry l hv (dyadicMultipliers 2 hu hv l) a i =
        ∫ ω,(dyadicBox l).coarseForm (fun _ _=>v) (multiplierPlaquette (dyadicMultipliers 2 hu hv l) ω)
          (fun j=>(Pi.single i 1 : Axis→ℝ) j/Real.sqrt (a j)) 0 ∂environmentLaw 2 := by
    simpa only [Pi.zero_apply,zero_mul,Pi.zero_def] using hentry u hu
  rw [← hentry' t ht,← hentry' s hs] at h'
  have hlog := abs_log_le_one_of_half_le (div_pos ht hs) (by linarith) hratio'
  have hrate := (wideRate_bounds 2 hv3 hvs).1.trans (wideRate_bounds 2 hv3 hvs).2
  have he : Real.sqrt ((Real.sqrt (s*v))⁻¹*v⁻¹)=Real.sqrt (meanStepT 2 s v) := by
    unfold meanStepT
    rw [if_pos rfl,mul_inv,mul_comm]
  rw [he] at h'
  refine h'.trans ?_
  change C * |Real.log (t/s)| * Real.sqrt (meanStepT 2 s v)*Real.sqrt (b i/a i)≤_
  calc
    _ ≤ C*1*s^(-(1/4:ℝ))*Real.sqrt (b i/a i) := by
      gcongr
      simpa only [show (-1/4:ℝ)= -(1/4) by ring] using hrate
    _ = _ := by rw [mul_one]

/-- The same comparison along the finite sequence of doublings up to the
fixed rate-one Fourier parameter. The normalization is independent of the
choice of intermediate parameter. -/
theorem exists_gradientEntry_root_path (V : ℝ) (_hV : 3≤V) :
    ∃ C : ℝ, 0≤C ∧ ∀ l {v s t : ℝ} (hv : 0<v) (hs : 0<s) (ht : 0<t),
      3≤v → v≤V → v≤s → s≤t → t≤v^2*s →
      ∀ (a : Axis→ℝ) (_ha : ∀ i,0<a i) (i : Axis) {B : ℝ}, 0≤B →
        lineWeights 2 t v i/a i≤B →
      |Real.sqrt (gradientEntry l hv (dyadicMultipliers 2 ht hv l) a i)-
        Real.sqrt (gradientEntry l hv (dyadicMultipliers 2 hs hv l) a i)|≤
        C*s^(-(1/4:ℝ))*Real.sqrt B := by
  obtain ⟨C,hC,h⟩ := exists_gradientEntry_root_change
  obtain ⟨N,hN⟩ : ∃ N : ℕ, V^2≤(2:ℝ)^N := by
    have hh := Filter.Eventually.exists ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_ge_atTop (V^2)))
    exact hh
  refine ⟨(N:ℝ)*C,by positivity,?_⟩
  intro l v s t hv hs ht hv3 hvV hvs hst htvs a ha i B hB hB'
  let S (j : ℕ) := min ((2:ℝ)^j*s) t
  have hS (j : ℕ) : s≤S j := le_min
    (le_mul_of_one_le_left hs.le (one_le_pow₀ (by norm_num))) hst
  have hSpos (j : ℕ) : 0<S j := hs.trans_le (hS j)
  have hS0 : S 0=s := by simp [S,hst]
  have hSN : S N=t := by
    unfold S
    apply min_eq_right
    exact htvs.trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hv.le hvV 2).trans hN) hs.le)
  have hSmono (j : ℕ) : S j≤S (j+1) := by
    unfold S
    apply min_le_min_right
    rw [pow_succ]
    nlinarith only [show 0≤(2:ℝ)^j*s by positivity]
  have hS2 (j : ℕ) : S (j+1)≤2*S j := by
    unfold S
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2),pow_succ]
    apply le_min
    · exact (min_le_left _ _).trans_eq (by ring)
    · exact (min_le_right _ _).trans (by linarith)
  let F (j : ℕ) := Real.sqrt (gradientEntry l hv (dyadicMultipliers 2 (hSpos j) hv l) a i)
  have hstep (j : ℕ) : |F (j+1)-F j|≤C*s^(-(1/4:ℝ))*Real.sqrt B := by
    have h' := h l hv (hSpos j) (hSpos (j+1)) hv3 (hvs.trans (hS j))
      ((le_div_iff₀ (hSpos j)).mpr (by simpa only [one_mul] using hSmono j))
      ((div_le_iff₀ (hSpos j)).mpr (hS2 j)) a ha i
    change |F (j+1)-F j|≤_ at h'
    refine h'.trans ?_
    have hb : lineWeights 2 (S j) v i≤lineWeights 2 t v i := by
      unfold lineWeights
      split
      · exact min_le_right _ _
      · exact le_rfl
    have hb' := (div_le_div_of_nonneg_right hb (ha i).le).trans hB'
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hs (hS j) (by norm_num)) hC)
      (Real.sqrt_le_sqrt hb') (Real.sqrt_nonneg _) (by positivity)
  have hsum (j : ℕ) : |F j-F 0|≤(j:ℝ)*C*s^(-(1/4:ℝ))*Real.sqrt B := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show F (j+1)-F 0=(F (j+1)-F j)+(F j-F 0) by ring]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith only [ih,hstep j]
  have hF_congr {u w : ℝ} (hu : 0<u) (hw : 0<w) (he : u=w) :
      Real.sqrt (gradientEntry l hv (dyadicMultipliers 2 hu hv l) a i)=
        Real.sqrt (gradientEntry l hv (dyadicMultipliers 2 hw hv l) a i) := by subst w; rfl
  have h0 : F 0=Real.sqrt (gradientEntry l hv (dyadicMultipliers 2 hs hv l) a i) :=
    hF_congr (hSpos 0) hs hS0
  have hN' : F N=Real.sqrt (gradientEntry l hv (dyadicMultipliers 2 ht hv l) a i) :=
    hF_congr (hSpos N) ht hSN
  simpa only [h0,hN'] using hsum N

end OrientedLines

