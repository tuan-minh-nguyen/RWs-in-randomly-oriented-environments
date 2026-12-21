module

public import OrientedLines.Model.ResponseCorrections
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # Absorption of scale-polynomial remainders -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines.Analysis

/-- Every fixed polynomial in the effective coefficient is absorbed by the
exponentially large fine-cell length in the lower bound of (range). -/
theorem exists_scale_absorption (c A : ℝ) (hc : 0<c) (hA : 0≤A) (k m : ℕ) :
    ∃ s₀ : ℝ,1≤s₀ ∧ ∀ s R : ℝ,s₀≤s → 1≤R →
      c*s^(3/2:ℝ)≤1+Real.log R → A*s^k*R^(-(1:ℝ)/2)≤(s^m)⁻¹ := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k+m:ℕ):ℝ) (c/2) (by positivity)
  have hh := (tendsto_const_nhds (x:=A*Real.exp (1/2))).mul ht
  rw [mul_zero] at hh
  have hsmall := (tendsto_order.1 hh).2 1 zero_lt_one
  obtain ⟨s₁,hs₁⟩ := eventually_atTop.1 hsmall
  refine ⟨max 1 s₁,le_max_left _ _,?_⟩
  intro s R hs hR hRange
  have hs₁' : s₁≤s := (le_max_right _ _).trans hs
  have hs' : 1≤s := (le_max_left _ _).trans hs
  have hs₀ : 0<s := by linarith
  have hR₀ : 0<R := by linarith
  have hpow : s≤s^(3/2:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hs' (by norm_num : (1:ℝ)≤3/2)
  have hlog : c*s≤1+Real.log R := (mul_le_mul_of_nonneg_left hpow hc.le).trans hRange
  have hRexp : R^(-(1:ℝ)/2)≤Real.exp (1/2)*Real.exp (-(c/2)*s) := by
    rw [Real.rpow_def_of_pos hR₀,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hbound := hs₁ s hs₁'
  change A*Real.exp (1/2)*(s^((k+m:ℕ):ℝ)*Real.exp (-(c/2)*s))<1 at hbound
  rw [Real.rpow_natCast,pow_add] at hbound
  rw [←one_div,le_div_iff₀ (by positivity : 0<s^m)]
  calc
    A*s^k*R^(-(1:ℝ)/2)*s^m ≤ A*s^k*(Real.exp (1/2)*Real.exp (-(c/2)*s))*s^m := by gcongr
    _ = A*Real.exp (1/2)*(s^k*s^m*Real.exp (-(c/2)*s)) := by ring
    _ ≤ 1 := hbound.le

end OrientedLines.Analysis

namespace OrientedLines.Analysis

/-- Collect the explicit error terms in the mean-energy inequality. -/
theorem mean_comparison_error_le {b t γ B T ε ρ K : ℝ}
    (hb : 0≤b) (ht : 0≤t) (htγ : t≤γ) (ht₁ : t≤1) (hγ : γ≤2)
    (hK : 1≤K) (hB : 0≤B) (hBb : B≤K*b) (hT : T≤K*t)
    (hε : ε≤t) (hρ : ρ≤t) (G : ℝ→ℝ)
    (hG : ∀ z,0≤z→G z≤K*(z*γ+t^2)) :
    2*(B+ε)+8*max T (G (1+B))+4*ρ+2*Real.sqrt 2*Real.sqrt (G B)≤100*K^2*(b+γ) := by
  have hγ₀ : 0≤γ := ht.trans htγ
  have hK₀ : 0≤K := by linarith
  have hp : 0≤b+γ := by positivity
  have hK₂ : K≤K^2 := by nlinarith
  have hT' : T≤4*K^2*(b+γ) := by
    calc T≤K*t := hT
         _ ≤ K*(b+γ) := by gcongr; linarith
         _ ≤ _ := by gcongr; linarith
  have hG' : G (1+B)≤4*K^2*(b+γ) := by
    have hBγ : B*γ≤2*K*b := by
      calc _≤B*2 := by gcongr
           _≤K*b*2 := by gcongr
           _=_ := by ring
    have ht₂ : t^2≤t := by nlinarith
    calc
      _ ≤ K*((1+B)*γ+t^2) := hG _ (by positivity)
      _ ≤ K*(γ+2*K*b+t) := by gcongr; linarith only [hBγ,ht₂]
      _ ≤ K*(2*K*(b+γ)) := by
        gcongr
        nlinarith only [htγ,mul_nonneg (show 0≤K-1 by linarith) hγ₀]
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg K) hp]
  have hGB : G B≤(2*K*(b+γ))^2 := by
    calc
      _ ≤ K*(B*γ+t^2) := hG _ hB
      _ ≤ K*(K*b*γ+γ^2) := by gcongr
      _ ≤ K*(K*(b+γ)^2) := by
        gcongr
        nlinarith only [mul_nonneg (mul_nonneg hK₀ hb) hγ₀,mul_nonneg hK₀ (sq_nonneg b),
          mul_nonneg (show 0≤K-1 by linarith) (sq_nonneg γ)]
      _ ≤ _ := by nlinarith [sq_nonneg (K*(b+γ))]
  have hroot : Real.sqrt (G B)≤2*K*(b+γ) := by
    have h := Real.sqrt_le_sqrt hGB
    rwa [Real.sqrt_sq (by positivity)] at h
  have hsqrt2 : Real.sqrt 2≤2 := by rw [Real.sqrt_le_iff]; norm_num
  have hc : 2*Real.sqrt 2*Real.sqrt (G B)≤8*K*(b+γ) := by
    calc _≤2*2*(2*K*(b+γ)) := by gcongr
         _=_ := by ring
  have hmax : max T (G (1+B))≤4*K^2*(b+γ) := max_le hT' hG'
  have hbb : B+ε≤K*(b+γ) := by
    have hh : γ≤K*γ := by nlinarith only [mul_nonneg (show 0≤K-1 by linarith) hγ₀]
    linarith only [hBb,hε,htγ,hh]
  have hρ' : ρ≤K*(b+γ) := by
    calc _≤t := hρ
         _≤b+γ := by linarith
         _≤_ := by nlinarith only [mul_nonneg (show 0≤K-1 by linarith) hp]
  have hKp : K*(b+γ)≤K^2*(b+γ) := mul_le_mul_of_nonneg_right hK₂ hp
  nlinarith [mul_nonneg (sq_nonneg K) hp]

end OrientedLines.Analysis
