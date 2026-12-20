module

public import OrientedLines.Analysis.TorusFourier
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Order.Compact

/-! # Fourier coefficient tails from translation estimates -/

@[expose] public section

open Set Finset MeasureTheory
open Set
namespace OrientedLines.Analysis

theorem abs_sinc_lt_one {x : ℝ} (hx : x≠0) : |Real.sinc x|<1 := by
  rw [Real.sinc_of_ne_zero hx,abs_div]
  exact (div_lt_one (abs_pos.mpr hx)).mpr (Real.abs_sin_lt_abs hx)

theorem exists_abs_sinc_gap :
    ∃ c : ℝ, 0≤c ∧ c<1 ∧ ∀ x, (1/2:ℝ)≤|x| → |Real.sinc x|≤c := by
  have hc : Continuous (fun x : ℝ => |Real.sinc x|) := Real.continuous_sinc.abs
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (1/2:ℝ) 2).Nonempty from ⟨1,by norm_num,by norm_num⟩) hc.continuousOn
  let c := max (1/2:ℝ) |Real.sinc t|
  have ht0 : t≠0 := by linarith [ht.1]
  refine ⟨c,le_trans (by norm_num) (le_max_left _ _),max_lt (by norm_num) (abs_sinc_lt_one ht0),?_⟩
  intro x hx
  by_cases h : |x|≤2
  · have he : Real.sinc |x| = Real.sinc x := by
      rcases le_total 0 x with hx'|hx'
      · rw [abs_of_nonneg hx']
      · rw [abs_of_nonpos hx',Real.sinc_neg]
    rw [← he]
    exact (hmax ⟨hx,h⟩).trans (le_max_right _ _)
  · have hx0 : x≠0 := by
      intro he
      subst x
      norm_num at hx
    rw [Real.sinc_of_ne_zero hx0,abs_div]
    exact ((div_le_iff₀ (abs_pos.mpr hx0)).mpr
      (by linarith [Real.abs_sin_le_one x,lt_of_not_ge h] : |Real.sin x|≤(1/2:ℝ)*|x|)).trans
      (le_max_left _ _)

theorem exists_sinc_product_gap :
    ∃ c : ℝ, 0<c ∧ ∀ x y, 1<x^2+y^2 → c≤1-Real.sinc x*Real.sinc y := by
  obtain ⟨a,ha,ha1,h⟩ := exists_abs_sinc_gap
  refine ⟨1-a,sub_pos.mpr ha1,?_⟩
  intro x y hxy
  have hx : (1/2:ℝ)≤|x| ∨ (1/2:ℝ)≤|y| := by
    by_contra hn
    push Not at hn
    have hx := (sq_lt_sq₀ (abs_nonneg x) (by norm_num : (0:ℝ)≤1/2)).mpr hn.1
    have hy := (sq_lt_sq₀ (abs_nonneg y) (by norm_num : (0:ℝ)≤1/2)).mpr hn.2
    rw [sq_abs] at hx hy
    nlinarith
  have hh : Real.sinc x*Real.sinc y≤a := by
    calc
      _ ≤ |Real.sinc x*Real.sinc y| := le_abs_self _
      _ = |Real.sinc x| * |Real.sinc y| := abs_mul _ _
      _ ≤ a := by
        rcases hx with hx|hy
        · exact (mul_le_mul (h x hx) (Real.abs_sinc_le_one y) (abs_nonneg _) ha).trans_eq (mul_one _)
        · exact (mul_le_mul (Real.abs_sinc_le_one x) (h y hy) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  linarith

theorem sinc_product_defect_nonneg (x y : ℝ) : 0≤1-Real.sinc x*Real.sinc y := by
  rw [sub_nonneg]
  calc
    _ ≤ |Real.sinc x*Real.sinc y| := le_abs_self _
    _ = |Real.sinc x| * |Real.sinc y| := abs_mul _ _
    _ ≤ 1 := (mul_le_mul (Real.abs_sinc_le_one x) (Real.abs_sinc_le_one y) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end OrientedLines.Analysis
open MeasureTheory intervalIntegral
namespace OrientedLines.Analysis

theorem integral_cos_scale_eq_sinc (s : ℝ) :
    (∫ t in (-1:ℝ)..1, Real.cos (s*t)) = 2*Real.sinc s := by
  by_cases hs : s=0
  · subst s
    simp
    norm_num
  · have h := mul_integral_comp_mul_left (a:=(-1:ℝ)) (b:=1) (f:=Real.cos) s
    simp only [integral_cos,mul_one,mul_neg,Real.sin_neg] at h
    rw [Real.sinc_of_ne_zero hs]
    apply (mul_left_cancel₀ hs)
    rw [h]
    field_simp
    ring

theorem integral_sin_scale_eq_zero (s : ℝ) :
    (∫ t in (-1:ℝ)..1, Real.sin (s*t)) = 0 := by
  by_cases hs : s=0
  · simp [hs]
  · have h := mul_integral_comp_mul_left (a:=(-1:ℝ)) (b:=1) (f:=Real.sin) s
    simp only [integral_sin,mul_one,mul_neg,Real.cos_neg,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left hs

theorem integral_cos_two_scaled (a b : ℝ) :
    (∫ t in (-1:ℝ)..1, ∫ u in (-1:ℝ)..1, Real.cos (a*t+b*u)) =
      4*Real.sinc a*Real.sinc b := by
  have h (t : ℝ) : (∫ u in (-1:ℝ)..1, Real.cos (a*t+b*u)) =
      Real.cos (a*t)*(2*Real.sinc b) := by
    simp_rw [Real.cos_add]
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_cos_scale_eq_sinc,integral_sin_scale_eq_zero,mul_zero,sub_zero]
    · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id) |>.const_mul _).intervalIntegrable _ _
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id) |>.const_mul _).intervalIntegrable _ _
  simp_rw [h]
  rw [intervalIntegral.integral_mul_const,integral_cos_scale_eq_sinc]
  ring

end OrientedLines.Analysis

namespace OrientedLines.Analysis

theorem integral_cos_shift_scale (a b : ℝ) :
    (∫ u in (-1:ℝ)..1, Real.cos (a+b*u)) = Real.cos a*(2*Real.sinc b) := by
  simp_rw [Real.cos_add]
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_cos_scale_eq_sinc,integral_sin_scale_eq_zero,mul_zero,sub_zero]
  · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id) |>.const_mul _).intervalIntegrable _ _
  · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id) |>.const_mul _).intervalIntegrable _ _

theorem sum_sinc_defect_le_of_cos_bound {ι : Type*} (s : Finset ι) (w x y : ι→ℝ) (B : ℝ)
    (h : ∀ t∈Set.Icc (-1:ℝ) 1, ∀ u∈Set.Icc (-1:ℝ) 1,
       ∑ j∈s,w j*(1-Real.cos (x j*t+y j*u)) ≤ B) :
    ∑ j∈s,w j*(1-Real.sinc (x j)*Real.sinc (y j)) ≤ B := by
  have hi (t : ℝ) :
      (∫ u in (-1:ℝ)..1, ∑ j∈s,w j*(1-Real.cos (x j*t+y j*u))) =
      ∑ j∈s,w j*(2-Real.cos (x j*t)*(2*Real.sinc (y j))) := by
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub,integral_cos_shift_scale]
      · norm_num
      · exact continuous_const.intervalIntegrable _ _
      · exact (Real.continuous_cos.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable _ _
    · intro j _
      exact (continuous_const.mul (continuous_const.sub
        (Real.continuous_cos.comp (continuous_const.add (continuous_const.mul continuous_id))))).intervalIntegrable _ _
  have hb (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 1) :
      ∑ j∈s,w j*(2-Real.cos (x j*t)*(2*Real.sinc (y j))) ≤ 2*B := by
    rw [← hi t]
    have hmono := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (-1:ℝ)≤1)
      ((continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_const.sub
        (Real.continuous_cos.comp (continuous_const.add (continuous_const.mul continuous_id))))).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (h t ht)
    norm_num at hmono
    exact hmono
  have hout :
      (∫ t in (-1:ℝ)..1, ∑ j∈s,w j*(2-Real.cos (x j*t)*(2*Real.sinc (y j)))) =
      4*(∑ j∈s,w j*(1-Real.sinc (x j)*Real.sinc (y j))) := by
    rw [intervalIntegral.integral_finsetSum,Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub,intervalIntegral.integral_mul_const,
        integral_cos_scale_eq_sinc]
      · norm_num
        ring
      · exact continuous_const.intervalIntegrable _ _
      · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_const).intervalIntegrable _ _
    · intro j _
      exact (continuous_const.mul (continuous_const.sub
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_const))).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (-1:ℝ)≤1)
      ((continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_const.sub
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_const))).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) hb
  change (∫ t in (-1:ℝ)..1, ∑ j∈s,w j*(2-Real.cos (x j*t)*(2*Real.sinc (y j)))) ≤ (∫ t in (-1:ℝ)..1,2*B) at hm
  rw [hout] at hm
  simp at hm
  linarith

theorem exists_cos_averaged_tail_bound :
    ∃ C : ℝ, 0<C ∧ ∀ {ι : Type*} (w x y : ι→ℝ) (B : ℝ),
      (∀ j, 0≤w j) →
      (∀ s : Finset ι, ∀ t∈Set.Icc (-1:ℝ) 1, ∀ u∈Set.Icc (-1:ℝ) 1,
        ∑ j∈s,w j*(1-Real.cos (x j*t+y j*u))≤B) →
      (∑' j,if 1<x j^2+y j^2 then w j else 0)≤C*B := by
  obtain ⟨c,hc,hgap⟩ := exists_sinc_product_gap
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  intro ι w x y B hw h
  apply Real.tsum_le_of_sum_le
  · intro j
    change 0≤(if 1<x j^2+y j^2 then w j else 0)
    split_ifs <;> simp [hw j]
  · intro s
    have hb := sum_sinc_defect_le_of_cos_bound s w x y B (h s)
    calc
      _ ≤ ∑ j∈s,c⁻¹*(w j*(1-Real.sinc (x j)*Real.sinc (y j))) := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with hj
        · have hh := hgap (x j) (y j) hj
          have he : w j=c⁻¹*(w j*c) := by
            rw [← mul_assoc,mul_comm c⁻¹ (w j),mul_assoc,inv_mul_cancel₀ hc.ne',mul_one]
          exact he.le.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (hw j)) (inv_nonneg.mpr hc.le))
        · exact mul_nonneg (inv_nonneg.mpr hc.le) (mul_nonneg (hw j) (sinc_product_defect_nonneg _ _))
      _ = c⁻¹*(∑ j∈s,w j*(1-Real.sinc (x j)*Real.sinc (y j))) := (Finset.mul_sum _ _ _).symm
      _ ≤ c⁻¹*B := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hc.le)

end OrientedLines.Analysis

open MeasureTheory Filter AddCircle Finset
open scoped ENNReal Topology
namespace OrientedLines.Analysis
variable {ι : Type*} [Fintype ι] {T : ℝ} [Fact (0<T)]

theorem measurePreserving_torus_add (t : ι → AddCircle T) :
    MeasurePreserving (fun θ => θ+t) (torusMeasure ι T) (torusMeasure ι T) := by
  unfold torusMeasure
  exact measurePreserving_add_right _ t

noncomputable def torusTranslate (t : ι → AddCircle T) :
    Lp ℂ 2 (torusMeasure ι T) →ₗᵢ[ℂ] Lp ℂ 2 (torusMeasure ι T) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun θ => θ+t) (measurePreserving_torus_add t)

theorem coeFn_torusTranslate (t : ι → AddCircle T) (f : Lp ℂ 2 (torusMeasure ι T)) :
    ⇑(torusTranslate t f) =ᵐ[torusMeasure ι T] fun θ => f (θ+t) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_torus_add t)

omit [Fact (0<T)] in
theorem torusChar_add_arg (k : ι → ℤ) (θ t : ι → AddCircle T) :
    torusChar k (θ+t)=torusChar k θ*torusChar k t := by
  unfold torusChar
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp_rw [Pi.add_apply,fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul]

theorem torusTranslate_torusCharLp (t : ι → AddCircle T) (k : ι → ℤ) :
    torusTranslate t (torusCharLp k)=torusChar k t • torusCharLp k := by
  apply Lp.ext
  filter_upwards [coeFn_torusTranslate t (torusCharLp k),
    (measurePreserving_torus_add t).quasiMeasurePreserving.ae (memLp_torusChar k 2).coeFn_toLp,
    Lp.coeFn_smul (torusChar k t) (torusCharLp k),(memLp_torusChar k 2).coeFn_toLp] with θ ha hb hc hd
  rw [ha,hc]
  change torusCharLp k (θ+t)=torusChar k t • torusCharLp k θ
  -- rewrite the representatives after composing the character
  have hb' : torusCharLp k (θ+t)=torusChar k (θ+t) := hb
  have hd' : torusCharLp k θ=torusChar k θ := hd
  rw [hb',hd',torusChar_add_arg,smul_eq_mul,mul_comm]

theorem torusTranslate_neg_apply (t : ι → AddCircle T) (f : Lp ℂ 2 (torusMeasure ι T)) :
    torusTranslate (-t) (torusTranslate t f)=f := by
  apply Lp.ext
  filter_upwards [coeFn_torusTranslate (-t) (torusTranslate t f),
    (measurePreserving_torus_add (-t)).quasiMeasurePreserving.ae (coeFn_torusTranslate t f)] with θ ha hb
  rw [ha]
  change torusTranslate t f (θ + -t)=f θ
  have h : torusTranslate t f (θ + -t)=f ((θ + -t)+t) := hb
  rw [h,neg_add_cancel_right]

theorem torusCoeff_torusTranslate (t : ι → AddCircle T) (f : Lp ℂ 2 (torusMeasure ι T)) (k : ι → ℤ) :
    torusCoeff (torusTranslate t f) k=torusChar k t * torusCoeff f k := by
  rw [torusCoeff_apply,torusCoeff_apply,← (torusTranslate (-t)).inner_map_map,
    torusTranslate_neg_apply,torusTranslate_torusCharLp,inner_smul_left,torusChar_neg_arg]
  simp


theorem hasSum_torusTranslate_sq_sub (t : ι → AddCircle T)
    (f : Lp ℂ 2 (torusMeasure ι T)) :
    HasSum (fun k : ι → ℤ => ‖torusCoeff f k‖^2*‖torusChar k t-1‖^2)
      (‖torusTranslate t f-f‖^2) := by
  have h := lp.hasSum_norm (p:=(2:ℝ≥0∞)) (by norm_num) (torusCoeff (torusTranslate t f-f))
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,norm_torusCoeff_eq] at h
  apply h.congr_fun
  intro k
  have he : torusCoeff (torusTranslate t f-f) k=(torusChar k t-1)*torusCoeff f k := by
    rw [← torusCoeffHom_apply,map_sub,torusCoeffHom_apply,torusCoeffHom_apply]
    change torusCoeff (torusTranslate t f) k-torusCoeff f k = _
    rw [
      torusCoeff_torusTranslate,sub_mul,one_mul]
  rw [he,norm_mul,mul_pow,mul_comm]

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open scoped ENNReal
local instance positiveTailPeriod : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {ι : Type*} [Fintype ι]

theorem torusChar_coe_two (e : Fin 2 ≃ ι) (k : ι → ℤ) (v : ι → ℝ) :
    torusChar k (fun j => (v j : AddCircle (2*Real.pi))) =
      Complex.exp (Complex.I * ((k (e 0):ℝ)*v (e 0)+(k (e 1):ℝ)*v (e 1):ℝ)) := by
  unfold torusChar
  rw [← e.prod_comp,Fin.prod_univ_two,fourier_coe_apply,fourier_coe_apply,← Complex.exp_add]
  congr 1
  push_cast
  have hpi : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp

theorem norm_exp_I_sub_one_sq (x : ℝ) :
    ‖Complex.exp (Complex.I*(x:ℂ))-1‖^2=2*(1-Real.cos x) := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,sq_abs]
  have h := Real.cos_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at h
  nlinarith [Real.sin_sq_add_cos_sq (x/2)]

noncomputable def tailShift (e : Fin 2 ≃ ι) (D t u : ℝ) : ι → AddCircle (2*Real.pi) :=
  fun j => ((if e.symm j=0 then t/D else u/D):ℝ)

theorem norm_torusChar_tailShift_sub_one_sq (e : Fin 2 ≃ ι)
    (k : ι → ℤ) (D t u : ℝ) :
    ‖torusChar k (tailShift e D t u)-1‖^2 =
      2*(1-Real.cos ((k (e 0):ℝ)/D*t+(k (e 1):ℝ)/D*u)) := by
  change ‖torusChar k (fun j => ((if e.symm j=0 then t/D else u/D : ℝ) : AddCircle (2*Real.pi)))-1‖^2 = _
  rw [torusChar_coe_two e,norm_exp_I_sub_one_sq]
  have h10 : (1:Fin 2)≠0 := by decide
  simp [h10]
  congr 2 <;> ring

theorem exists_torusCoeff_tail_bound :
    ∃ C : ℝ, 0<C ∧ ∀ (e : Fin 2 ≃ ι) (f : Lp ℂ 2 (torusMeasure ι (2*Real.pi)))
      (D B : ℝ), (∀ t∈Set.Icc (-1:ℝ) 1, ∀ u∈Set.Icc (-1:ℝ) 1,
        ‖torusTranslate (tailShift e D t u) f-f‖^2≤B) →
      (∑' k : ι→ℤ, if 1<((k (e 0):ℝ)/D)^2+((k (e 1):ℝ)/D)^2 then ‖torusCoeff f k‖^2 else 0)≤C*B := by
  obtain ⟨C,hC,h⟩ := exists_cos_averaged_tail_bound
  refine ⟨C/2,by positivity,?_⟩
  intro e f D B hb
  have ht := h (fun k : ι → ℤ => ‖torusCoeff f k‖^2)
    (fun k => (k (e 0):ℝ)/D) (fun k => (k (e 1):ℝ)/D) (B/2) (fun _ => sq_nonneg _) ?_
  · exact ht.trans_eq (by ring)
  · intro s t ht u hu
    have hs := hasSum_torusTranslate_sq_sub (tailShift e D t u) f
    have he := hs.summable.sum_le_tsum s (fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hs.tsum_eq] at he
    simp_rw [norm_torusChar_tailShift_sub_one_sq] at he
    have heq : (∑ k∈s, ‖torusCoeff f k‖^2 *
      (2*(1-Real.cos ((k (e 0):ℝ)/D*t+(k (e 1):ℝ)/D*u)))) =
      2*(∑ k∈s, ‖torusCoeff f k‖^2 * (1-Real.cos ((k (e 0):ℝ)/D*t+(k (e 1):ℝ)/D*u))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [heq] at he
    linarith [hb t ht u hu]
end OrientedLines.Analysis
