module

public import OrientedLines.Model.RateAsymptotic
public import OrientedLines.Discrete.MeanRateSeries

/-! # Passage from the large-rate estimates to the original jump rates -/

@[expose] public section
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

private noncomputable def rateTargetExponent (d : ℕ) (i : Axis) : ℝ :=
  if i.val<d then if d=2 then -(1/3:ℝ) else 0 else 1

private theorem rateTargetExponent_bounds (d : ℕ) (i : Axis) :
    -1≤rateTargetExponent d i ∧ rateTargetExponent d i≤1 := by
  unfold rateTargetExponent
  split
  · split <;> norm_num
  · norm_num

private theorem rateTarget_eq_power (d : ℕ) (v : ℝ) (i : Axis) :
    rateTarget d v i=v^rateTargetExponent d i := by
  unfold rateTarget rateTargetExponent
  split
  · split <;> simp
  · simp

private theorem gradientEntry_fixed_eq_integral (hd : 0<dfix) {v : ℝ} (hv : 0<v)
    (l : ℕ) (a : Axis → ℝ) (ha : ∀ i, 0<a i) (i : Axis) :
    gradientEntry l hv (fixedRateMultipliers hd l) a i =
      ∫ ω, (dyadicBox l).coarseForm (fun _ _=>v) (multiplierPlaquette (fixedRateMultipliers hd l) ω)
        (fun j => (Pi.single i 1 : Axis → ℝ) j/Real.sqrt (a j)) 0 ∂environmentLaw dfix := by
  let s := dyadicDiffusivity hd (by norm_num : (0:ℝ)<1) l
  have hs : 0<v*s := mul_pos hv (dyadicDiffusivity_pos hd (by norm_num : (0:ℝ)<1) l)
  have he : dyadicMultipliers dfix hs hv l=fixedRateMultipliers hd l :=
    fixedRateMultipliers_eq hd hv l
  have h := gradientEntry_eq_coarseForm l hd hv hs a ha i
  simpa only [he,Pi.zero_apply,zero_mul,Pi.zero_def] using h

private theorem fixedRate_diagonal_datum (hd : 0<dfix) (l : ℕ)
    (a : Axis → ℝ) (ha : ∀ i, 0<a i) (i : Axis) (flux : Bool) {v : ℝ} (hv : 0<v) :
    let m := fixedRateMultipliers hd l
    let P : Datum 3 := if flux then (0,fun j=>(Pi.single i 1 : Axis → ℝ) j*Real.sqrt (a j))
      else (fun j=>(Pi.single i 1 : Axis → ℝ) j/Real.sqrt (a j),0)
    (∫ ω, (dyadicBox l).coarseForm (fun _ _=>v) (multiplierPlaquette m ω) P.1 P.2 ∂environmentLaw dfix) =
      if flux then dyadicEnergy l hv m a (Sum.elim 0 (Pi.single i 1))
      else gradientEntry l hv m a i := by
  intro m P
  cases flux
  · exact (gradientEntry_fixed_eq_integral hd hv l a ha i).symm
  · simpa only [P,Bool.true_eq,if_true,Pi.zero_apply,zero_div,Pi.zero_def] using
      (dyadicEnergy_eq_coarseForm l hv m a 0 (Pi.single i 1)).symm

/-- The two diagonal energies at the original rate converge to one at a
positive logarithmic power, with the normalization from Proposition 4.7. -/
theorem exists_rate_one_diagonal_asymptotic (hdim : dfix=2∨dfix=3) :
    ∃ C θ : ℝ, 0<C ∧ 0<θ ∧ ∃ l₀ : ℕ, 0<l₀ ∧ ∀ l, l₀≤l → ∀ i,
        let hd : 0<dfix := by omega
        let hv : (0:ℝ)<1 := by norm_num
        let a := rateWeight dfix l
        let m := fixedRateMultipliers hd l
        let e := (Real.log ((2:ℝ)^l))^(-iterationExponent dfix/iterationPower dfix)
        |gradientEntry l hv m a i-1|≤C*e^θ ∧
        |dyadicEnergy l hv m a (Sum.elim 0 (Pi.single i 1))-1|≤C*e^θ := by
  obtain ⟨v₀,hv₀large,h⟩ := exists_fixedRate_diagonal_asymptotic hdim
  let ρ := 2*v₀
  have hρ : 1<ρ := by dsimp [ρ]; linarith only [hv₀large]
  have hρ₀ : 0<ρ := zero_lt_one.trans hρ
  obtain ⟨K,hK,l₁,hl₁,hlarge⟩ := h (2*ρ) (by dsimp [ρ]; linarith only [hv₀large])
  let M := ρ+K+1
  have hM : 0<M := by dsimp [M]; positivity
  have hMK : K≤M := by dsimp [M]; linarith only [hρ]
  obtain ⟨C,θ,hC,hθ,hcont⟩ := exists_rate_one_bound hρ hM
  obtain ⟨l₂,hl₂,hsmall⟩ := exists_rate_error_threshold dfix (η:=1) (by norm_num)
  refine ⟨C,θ,hC,hθ,max l₁ l₂,hl₁.trans_le (le_max_left _ _),?_⟩
  intro l hl i hd hv a m e
  have hl₀ : 0<l := hl₁.trans_le ((le_max_left _ _).trans hl)
  have he₁ : e≤1 := (hsmall l ((le_max_right _ _).trans hl)).2
  have he₀ : 0<e := Real.rpow_pos_of_pos
    (zero_lt_one.trans_le (hsmall l ((le_max_right _ _).trans hl)).1) _
  have ha := rateWeight_pos dfix hl₀
  have hdiag (flux : Bool) :
      |(if flux then dyadicEnergy l hv m a (Sum.elim 0 (Pi.single i 1))
        else gradientEntry l hv m a i)-1|≤C*e^θ := by
    let U := dyadicBox l
    let P : Datum 3 := if flux then (0,fun j=>(Pi.single i 1 : Axis → ℝ) j*Real.sqrt (a j))
      else (fun j=>(Pi.single i 1 : Axis → ℝ) j/Real.sqrt (a j),0)
    let E := fun v : ℝ => ∫ ω, U.coarseForm (fun _ _=>v) (multiplierPlaquette m ω) P.1 P.2 ∂environmentLaw dfix
    let β := if flux then -rateTargetExponent dfix i else rateTargetExponent dfix i
    have hβ := rateTargetExponent_bounds dfix i
    have hβ' : -1≤β ∧ β≤1 := by
      cases flux <;> simp only [β,Bool.false_eq_true,if_false,if_true] <;>
        constructor <;> linarith only [hβ.1,hβ.2]
    have hE (v : ℝ) (hv₁ : ρ/2≤v) (hv₂ : v≤2*ρ) : |E v-v^β|≤K*e := by
      have hv₀ : v₀≤v := by dsimp [ρ] at hv₁; linarith only [hv₁]
      have hv' : 0<v := by linarith only [hv₀,hv₀large]
      have hh := hlarge hv' hv₀ hv₂ l ((le_max_left _ _).trans hl) i
      have hEq := fixedRate_diagonal_datum hd l a ha i flux hv'
      change E v=_ at hEq
      rw [hEq]
      cases flux
      · simpa only [β,Bool.false_eq_true,if_false,← rateTarget_eq_power] using hh.1
      · simpa only [β,Bool.true_eq,if_true,Real.rpow_neg hv'.le,← rateTarget_eq_power] using hh.2
    have hEρ := (abs_le.mp (hE ρ (by linarith only [hρ]) (by linarith only [hρ]))).2
    have hrpow := Real.rpow_le_rpow_of_exponent_le hρ.le hβ'.2
    rw [Real.rpow_one] at hrpow
    have hEM : E ρ≤M := by
      dsimp [M]
      nlinarith only [hEρ,hrpow,mul_le_mul_of_nonneg_left he₁ hK.le]
    obtain ⟨g,hg,hgb,hge⟩ := U.exists_meanRate_extension (dyadicBox_pos l) hρ₀ P
      (measurable_multiplierPlaquette m) (memLp_multiplierPlaquette m)
    have hh := hcont E g β e hβ'.1 hβ'.2 he₀ he₁ hg
      (fun s hs z hz => (hgb s hs z hz).trans (div_le_div_of_nonneg_right hEM (by linarith only [hs])))
      hge (fun v hv₁ hv₂ => (hE v hv₁ hv₂).trans (mul_le_mul_of_nonneg_right hMK he₀.le))
    have hEq := fixedRate_diagonal_datum hd l a ha i flux hv
    change E 1=_ at hEq
    rwa [hEq] at hh
  exact ⟨hdiag false,hdiag true⟩

private theorem dyadicDefect_rate_trace (hd : 0<dfix) (l : ℕ)
    (a : Axis → ℝ) (ha : ∀ i, 0<a i) :
    let hv : (0:ℝ)<1 := by norm_num
    let m := fixedRateMultipliers hd l
    dyadicDefect hd hv l =
      ∑ i : Axis, (dyadicEnergy l hv m a (Sum.elim 0 (Pi.single i 1)) *
        gradientEntry l hv m a i-1) := by
  intro hv m
  let b := lineWeights dfix (dyadicDiffusivity hd hv l) 1
  have hb := lineWeights_pos dfix (dyadicDiffusivity_pos hd hv l) hv
  have hc : (dyadicBox l).CanonicalMean (dyadicBox_pos l) hv m b :=
    dyadic_canonical hd hv l (dyadicDiffusivity_pos hd hv l)
  change (dyadicBox l).meanGradientDefect (dyadicBox_pos l) hv m b=_
  rw [defect_eq_sum_gradientEntry l hv m b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [gradientEntry_change l hv m a b ha i,dyadicEnergy_flux l hv m a ha hc i]

private theorem tendsto_dyadic_log : Tendsto (fun l : ℕ => Real.log ((2:ℝ)^l)) atTop atTop := by
  apply tendsto_atTop.2
  intro A
  obtain ⟨l,hl,_⟩ := exists_dyadic_log_ge (max 0 A) (by positivity)
  filter_upwards [eventually_ge_atTop l] with k hk
  refine (le_max_right _ _).trans (hl.trans ?_)
  rw [Real.log_pow,Real.log_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (Real.log_nonneg (by norm_num))

private theorem abs_inv_sub_one_le {x t : ℝ} (h : |x-1|≤t) (ht : t≤1/2) :
    |x⁻¹-1|≤2*t := by
  have hx₁ : 1/2≤x := by linarith only [(abs_le.mp h).1,ht]
  have hx : 0<x := by linarith only [hx₁]
  rw [show x⁻¹-1=(1-x)/x by field_simp,abs_div,abs_of_pos hx,abs_sub_comm]
  apply (div_le_iff₀ hx).2
  exact h.trans (by nlinarith only [mul_nonneg (show 0≤t from (abs_nonneg _).trans h) (show 0≤x-1/2 by linarith only [hx₁])])

private theorem product_sub_one_le {x y t : ℝ} (hx : |x-1|≤t) (hy : |y-1|≤t)
    (ht : t≤1/2) : x*y-1≤3*t := by
  have hy' : |y|≤2 := by
    have h := abs_le.mp hy
    apply abs_le.mpr
    constructor <;> linarith only [h.1,h.2,ht]
  calc
    x*y-1 = (x-1)*y+(y-1) := by ring
    _ ≤ |x-1| * |y|+|y-1| := by
      rw [← abs_mul]
      exact add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ t*2+t := add_le_add (mul_le_mul hx hy' (abs_nonneg _) ((abs_nonneg _).trans hx)) hy
    _ = _ := by ring

/-- Quantitative estimates for both the effective coefficient and the
defect at the original rate. -/
theorem exists_rate_one_coefficient_asymptotic (hdim : dfix=2∨dfix=3) :
    ∃ A C : ℝ, 0<A ∧ 0<C ∧ ∀ᶠ l : ℕ in atTop,
      let hd : 0<dfix := by omega
      let hv : (0:ℝ)<1 := by norm_num
      dyadicDefect hd hv l≤C*(Real.log ((2:ℝ)^l))^(-A) ∧
      |dyadicDiffusivity hd hv l/(Real.log ((2:ℝ)^l))^(1/iterationPower dfix)-
        (iterationLambda dfix 1)^(-1/iterationPower dfix)|≤C*(Real.log ((2:ℝ)^l))^(-A) := by
  obtain ⟨C,θ,hC,hθ,l₀,hl₀,h⟩ := exists_rate_one_diagonal_asymptotic hdim
  let A := iterationExponent dfix/iterationPower dfix*θ
  have hα := (iterationExponent_bounds dfix).1
  have hp := (iterationPower_bounds dfix).1
  have hp₀ : 0 < iterationPower dfix := by linarith only [hp]
  have hA : 0<A := mul_pos (div_pos (by linarith only [hα]) hp₀) hθ
  let B := (iterationLambda dfix 1)^(-1/iterationPower dfix)
  have hLambda := iterationLambda_pos dfix (by norm_num : (1:ℝ)≤1)
  have hB : 0<B := Real.rpow_pos_of_pos hLambda _
  have hlim : Tendsto (fun l : ℕ => C*(Real.log ((2:ℝ)^l))^(-A)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      (tendsto_const_nhds (x:=C)).mul ((tendsto_rpow_neg_atTop hA).comp tendsto_dyadic_log)
  have hsmall := (tendsto_order.1 hlim).2 (1/2) (by norm_num)
  refine ⟨A,9*C+2*B*C,by exact hA,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop l₀,hsmall] with l hl ht
  intro hd hv
  let a := rateWeight dfix l
  let m := fixedRateMultipliers hd l
  let S := dyadicDiffusivity hd hv l
  let L := Real.log ((2:ℝ)^l)
  let t := C*L^(-A)
  have hl' : 0<l := hl₀.trans_le hl
  have hL : 0<L := by dsimp [L]; rw [Real.log_pow]; positivity
  have ht₀ : 0<t := mul_pos hC (Real.rpow_pos_of_pos hL _)
  have ha := rateWeight_pos dfix hl'
  have hS := dyadicDiffusivity_pos hd hv l
  have he : (L^(-iterationExponent dfix/iterationPower dfix))^θ=L^(-A) := by
    rw [← Real.rpow_mul hL.le]
    congr 1
    dsimp [A]
    ring
  have hg (i : Axis) : |gradientEntry l hv m a i-1|≤t := by
    have hh := (h l hl i).1
    change _≤C*(L^(-iterationExponent dfix/iterationPower dfix))^θ at hh
    rwa [he] at hh
  have hf (i : Axis) : |dyadicEnergy l hv m a (Sum.elim 0 (Pi.single i 1))-1|≤t := by
    have hh := (h l hl i).2
    change _≤C*(L^(-iterationExponent dfix/iterationPower dfix))^θ at hh
    rwa [he] at hh
  have hcoef : (9*C)*L^(-A)≤(9*C+2*B*C)*L^(-A) :=
    mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg (by positivity : 0≤2*B) hC.le]) (Real.rpow_nonneg hL.le _)
  refine ⟨?_,?_⟩
  · rw [dyadicDefect_rate_trace hd l a ha]
    calc
      _ ≤ ∑ _i : Axis, 3*t := Finset.sum_le_sum fun i _ => product_sub_one_le (hf i) (hg i) ht.le
      _ = 9*C*L^(-A) := by simp [Axis,t]; ring
      _ ≤ _ := hcoef
  · let i : Axis := ⟨0,by decide⟩
    have hi : i.val<dfix := by dsimp [i]; omega
    have hc : (dyadicBox l).CanonicalMean (dyadicBox_pos l) hv m
        (lineWeights dfix S 1) := dyadic_canonical hd hv l hS
    have hh := hf i
    rw [dyadicEnergy_flux l hv m a ha hc i,lineWeights,if_pos hi] at hh
    have hinv := abs_inv_sub_one_le hh ht.le
    rw [inv_div] at hinv
    have haa : a i=L^(1/iterationPower dfix)*B := by
      unfold a rateWeight
      rw [if_pos hi,Real.div_rpow hL.le hLambda.le,div_eq_mul_inv]
      unfold B
      rw [← Real.rpow_neg hLambda.le,show -(1/iterationPower dfix)=-1/iterationPower dfix by ring]
    have hr : S/L^(1/iterationPower dfix)-B=B*(S/a i-1) := by
      rw [haa]
      field_simp [ne_of_gt hB,ne_of_gt (Real.rpow_pos_of_pos hL (1/iterationPower dfix))]
    change |S/L^(1/iterationPower dfix)-B|≤_
    rw [hr,abs_mul,abs_of_pos hB]
    calc
      _ ≤ B*(2*t) := mul_le_mul_of_nonneg_left hinv hB.le
      _ = (2*B*C)*L^(-A) := by dsimp [t]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hC]) (Real.rpow_nonneg hL.le _)

/-- Proposition 4.7: the defect decays at a positive logarithmic power
and the effective coefficient has the stated asymptotic constant. -/
theorem proposition_4_7 (hdim : dfix=2∨dfix=3) :
    ∃ A C : ℝ, 0<A ∧ 0<C ∧
      (∀ᶠ l : ℕ in atTop, dyadicDefect (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l≤
        C*(Real.log ((2:ℝ)^l))^(-A)) ∧
      Tendsto (fun l : ℕ => dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l/
        (Real.log ((2:ℝ)^l))^(1/iterationPower dfix)) atTop
        (𝓝 (if dfix=2 then (3/Real.pi)^(2/3:ℝ) else 2/Real.sqrt Real.pi)) := by
  obtain ⟨A,C,hA,hC,h⟩ := exists_rate_one_coefficient_asymptotic hdim
  refine ⟨A,C,hA,hC,h.mono fun l hl => hl.1,?_⟩
  have hB : (iterationLambda dfix 1)^(-1/iterationPower dfix)=
      (if dfix=2 then (3/Real.pi)^(2/3:ℝ) else 2/Real.sqrt Real.pi) := by
    rcases hdim with rfl|rfl
    · simp only [iterationLambda,iterationPower,if_true,Real.sqrt_one,mul_one]
      rw [show -(1:ℝ)/(3/2)= -(2/3) by norm_num,Real.rpow_neg (by positivity : 0≤Real.pi/3),
        ← Real.inv_rpow (by positivity),inv_div]
    · simp only [iterationLambda,iterationPower,show (3:ℕ)≠2 by decide,if_false]
      rw [show (-1:ℝ)/2= -(1/2) by ring,Real.rpow_neg (by positivity : 0≤Real.pi/4),← Real.sqrt_eq_rpow,
        Real.sqrt_div Real.pi_pos.le,show Real.sqrt 4=2 by rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]]
      field_simp
  rw [← hB,tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun l : ℕ => C*(Real.log ((2:ℝ)^l))^(-A)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (tendsto_const_nhds (x:=C)).mul ((tendsto_rpow_neg_atTop hA).comp tendsto_dyadic_log)
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ hlim
  exact h.mono fun l hl => hl.2

/-- The two-direction case of Proposition 4.7, with the explicit exponent. -/
theorem proposition_4_7_two :
    ∃ A C : ℝ, 0<A ∧ 0<C ∧
      (∀ᶠ l : ℕ in atTop, dyadicDefect (by decide : 0<2) (by norm_num : (0:ℝ)<1) l≤
        C*(Real.log ((2:ℝ)^l))^(-A)) ∧
      Tendsto (fun l : ℕ => dyadicDiffusivity (by decide : 0<2) (by norm_num : (0:ℝ)<1) l/
        (Real.log ((2:ℝ)^l))^(2/3:ℝ)) atTop (𝓝 ((3/Real.pi)^(2/3:ℝ))) := by
  have h := proposition_4_7 (dfix:=2) (Or.inl rfl)
  simpa only [iterationPower,if_true,show (1:ℝ)/(3/2)=2/3 by norm_num] using h

/-- The three-direction case of Proposition 4.7, with the explicit exponent. -/
theorem proposition_4_7_three :
    ∃ A C : ℝ, 0<A ∧ 0<C ∧
      (∀ᶠ l : ℕ in atTop, dyadicDefect (by decide : 0<3) (by norm_num : (0:ℝ)<1) l≤
        C*(Real.log ((2:ℝ)^l))^(-A)) ∧
      Tendsto (fun l : ℕ => dyadicDiffusivity (by decide : 0<3) (by norm_num : (0:ℝ)<1) l/
        Real.sqrt (Real.log ((2:ℝ)^l))) atTop (𝓝 (2/Real.sqrt Real.pi)) := by
  have h := proposition_4_7 (dfix:=3) (Or.inr rfl)
  simpa only [iterationPower,show (3:ℕ)≠2 by decide,if_false,← Real.sqrt_eq_rpow] using h

end OrientedLines
