module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Function.LpOrder

/-!
# Moments of a sub-Gaussian variable

The estimates `(signmom)` of Section 3 pair an exponential bound with the moment bounds it
gives: a variable whose moment generating function is at most `e^{c t² / 2}` has

`𝐄 |X|^k ≤ C_k c^{k/2}`

for every `k`, with a constant depending on `k` alone. Mathlib proves that such a variable
lies in every `L^p` but gives no bound on the norm, so this module supplies one. The route
is the elementary one: a single term of the exponential series bounds a power, and the
exponential of `t |X|` is at most the sum of those of `t X` and `-t X`, so that

`t^k 𝐄 |X|^k ≤ k! (𝐄 e^{t X} + 𝐄 e^{-t X}) ≤ 2 k! e^{c t² / 2}`

for every `t > 0`; the choice `t = c^{-1/2}` gives the bound with `C_k = 2 √e k!`.

## Main results

* `OrientedLines.pow_le_factorial_mul_exp`: a power is bounded by a term of the
  exponential series.
* `OrientedLines.integral_abs_pow_le`: the moment bound at a free parameter `t > 0`.
* `OrientedLines.integral_abs_pow_le_sqrt`: the moment bound `(signmom)` itself, with the
  constant `2 √e k!`.
* `OrientedLines.integral_sup_abs_pow_le`: the same for the maximum of finitely many such
  variables, where their number enters only through a factor in front — the second bound of
  `(rough)`, which the manuscript obtains by a union bound.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped Nat

namespace OrientedLines

/-- a power of a nonnegative real is at most the matching term of the exponential series,
cleared of its denominator. -/
theorem pow_le_factorial_mul_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k ≤ (k ! : ℝ) * Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.self_mem_range_succ k
  have hle : x ^ k / (k ! : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), x ^ i / (i ! : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => x ^ i / (i ! : ℝ))
      (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) hmem
  have hfac : (0:ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hfac] at hle
  calc x ^ k ≤ (∑ i ∈ Finset.range (k + 1), x ^ i / (i ! : ℝ)) * (k ! : ℝ) := hle
    _ ≤ Real.exp x * (k ! : ℝ) := by gcongr
    _ = (k ! : ℝ) * Real.exp x := mul_comm _ _

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {c : NNReal}

/-- **the moment bound at a free parameter**: a sub-Gaussian variable satisfies
`t^k 𝐄 |X|^k ≤ 2 k! e^{c t² / 2}` for every `t > 0`. -/
theorem integral_abs_pow_le (hX : HasSubgaussianMGF X c μ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ ω, |X ω| ^ k ∂μ ≤ (k ! : ℝ) / t ^ k * (2 * Real.exp (c * t ^ 2 / 2)) := by
  have htk : (0:ℝ) < t ^ k := pow_pos ht k
  have hfac : (0:ℝ) ≤ (k ! : ℝ) := Nat.cast_nonneg _
  set g : Ω → ℝ :=
    fun ω => (k ! : ℝ) / t ^ k * (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) with hgdef
  have hgi : Integrable g μ :=
    ((hX.integrable_exp_mul t).add (hX.integrable_exp_mul (-t))).const_mul _
  have hpt : ∀ ω, |X ω| ^ k ≤ g ω := by
    intro ω
    have habs : (0:ℝ) ≤ t * |X ω| := by positivity
    have h1 : (t * |X ω|) ^ k ≤ (k ! : ℝ) * Real.exp (t * |X ω|) :=
      pow_le_factorial_mul_exp habs k
    have h2 : Real.exp (t * |X ω|) ≤ Real.exp (t * X ω) + Real.exp ((-t) * X ω) := by
      rcases abs_cases (X ω) with ⟨he, _⟩ | ⟨he, _⟩
      · rw [he]
        have hp : (0:ℝ) < Real.exp ((-t) * X ω) := Real.exp_pos _
        linarith
      · rw [he, show t * -X ω = (-t) * X ω by ring]
        have hp : (0:ℝ) < Real.exp (t * X ω) := Real.exp_pos _
        linarith
    have hkey : |X ω| ^ k * t ^ k
        ≤ (k ! : ℝ) * (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) := by
      calc |X ω| ^ k * t ^ k = (t * |X ω|) ^ k := by rw [mul_pow]; ring
        _ ≤ (k ! : ℝ) * Real.exp (t * |X ω|) := h1
        _ ≤ (k ! : ℝ) * (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) := by gcongr
    simp only [hgdef]
    rw [div_mul_eq_mul_div, le_div_iff₀ htk]
    exact hkey
  have hint : ∫ ω, g ω ∂μ ≤ (k ! : ℝ) / t ^ k * (2 * Real.exp (c * t ^ 2 / 2)) := by
    rw [hgdef, integral_const_mul]
    have hsplit : ∫ ω, (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) ∂μ
        = mgf X μ t + mgf X μ (-t) :=
      integral_add (hX.integrable_exp_mul t) (hX.integrable_exp_mul (-t))
    rw [hsplit]
    have h2 := hX.mgf_le (-t)
    rw [show (c : ℝ) * (-t) ^ 2 / 2 = (c : ℝ) * t ^ 2 / 2 by ring] at h2
    have hsum : mgf X μ t + mgf X μ (-t) ≤ 2 * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
      have h1 := hX.mgf_le t
      linarith
    gcongr
  exact le_trans
    (integral_mono_of_nonneg (.of_forall fun ω => by positivity) hgi (.of_forall hpt)) hint

/-- **the moment bound** `(signmom)`: a variable whose moment generating function is at most
`e^{c t² / 2}` has `𝐄 |X|^k ≤ 2 √e k! c^{k/2}` for every `k`. -/
theorem integral_abs_pow_le_sqrt (hX : HasSubgaussianMGF X c μ) (hc : 0 < c) (k : ℕ) :
    ∫ ω, |X ω| ^ k ∂μ ≤ 2 * Real.exp (1 / 2) * (k ! : ℝ) * Real.sqrt c ^ k := by
  have hcR : (0:ℝ) < (c : ℝ) := hc
  have hs : (0:ℝ) < Real.sqrt c := Real.sqrt_pos.2 hcR
  have h := integral_abs_pow_le hX k (t := (Real.sqrt c)⁻¹) (by positivity)
  have hexp : (c : ℝ) * ((Real.sqrt c)⁻¹) ^ 2 / 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt hcR.le]
    field_simp
  have hpow : (k ! : ℝ) / ((Real.sqrt c)⁻¹) ^ k = (k ! : ℝ) * Real.sqrt c ^ k := by
    rw [inv_pow, div_inv_eq_mul]
  rw [hexp, hpow] at h
  calc ∫ ω, |X ω| ^ k ∂μ
      ≤ (k ! : ℝ) * Real.sqrt c ^ k * (2 * Real.exp (1 / 2)) := h
    _ = 2 * Real.exp (1 / 2) * (k ! : ℝ) * Real.sqrt c ^ k := by ring

/-! ### The maximum of finitely many -/

variable {ι : Type*}

/-- **the moment bound for a maximum**: for finitely many sub-Gaussian variables the same
argument applies to their maximum, the exponential of the maximum being at most the sum of
the exponentials, so their number enters only as a factor in front. This is the second bound
of `(rough)`, which the manuscript obtains by a union bound. -/
theorem integral_sup_abs_pow_le {X : ι → Ω → ℝ} {c : NNReal} (s : Finset ι)
    (hs : s.Nonempty) (hX : ∀ j ∈ s, HasSubgaussianMGF (X j) c μ) (k : ℕ) {t : ℝ}
    (ht : 0 < t) :
    ∫ ω, (s.sup' hs fun j => |X j ω|) ^ k ∂μ
      ≤ (k ! : ℝ) / t ^ k * (2 * s.card * Real.exp (c * t ^ 2 / 2)) := by
  classical
  have htk : (0:ℝ) < t ^ k := pow_pos ht k
  have hfac : (0:ℝ) ≤ (k ! : ℝ) := Nat.cast_nonneg _
  set g : Ω → ℝ :=
    fun ω => (k ! : ℝ) / t ^ k * ∑ j ∈ s, (Real.exp (t * X j ω) + Real.exp ((-t) * X j ω))
    with hgdef
  have hgi : Integrable g μ :=
    (integrable_finsetSum s fun j hj =>
      ((hX j hj).integrable_exp_mul t).add ((hX j hj).integrable_exp_mul (-t))).const_mul _
  have hpt : ∀ ω, (s.sup' hs fun j => |X j ω|) ^ k ≤ g ω := by
    intro ω
    obtain ⟨j₀, hj₀, hj₀eq⟩ := Finset.exists_mem_eq_sup' hs fun j => |X j ω|
    have habs : (0:ℝ) ≤ t * |X j₀ ω| := by positivity
    have h1 : (t * |X j₀ ω|) ^ k ≤ (k ! : ℝ) * Real.exp (t * |X j₀ ω|) :=
      pow_le_factorial_mul_exp habs k
    have h2 : Real.exp (t * |X j₀ ω|)
        ≤ Real.exp (t * X j₀ ω) + Real.exp ((-t) * X j₀ ω) := by
      rcases abs_cases (X j₀ ω) with ⟨he, _⟩ | ⟨he, _⟩
      · rw [he]
        have hp : (0:ℝ) < Real.exp ((-t) * X j₀ ω) := Real.exp_pos _
        linarith
      · rw [he, show t * -X j₀ ω = (-t) * X j₀ ω by ring]
        have hp : (0:ℝ) < Real.exp (t * X j₀ ω) := Real.exp_pos _
        linarith
    have h3 : Real.exp (t * X j₀ ω) + Real.exp ((-t) * X j₀ ω)
        ≤ ∑ j ∈ s, (Real.exp (t * X j ω) + Real.exp ((-t) * X j ω)) :=
      Finset.single_le_sum (f := fun j => Real.exp (t * X j ω) + Real.exp ((-t) * X j ω))
        (fun j _ => by positivity) hj₀
    have hkey : (s.sup' hs fun j => |X j ω|) ^ k * t ^ k
        ≤ (k ! : ℝ) * ∑ j ∈ s, (Real.exp (t * X j ω) + Real.exp ((-t) * X j ω)) := by
      calc (s.sup' hs fun j => |X j ω|) ^ k * t ^ k
          = (t * |X j₀ ω|) ^ k := by rw [hj₀eq, mul_pow]; ring
        _ ≤ (k ! : ℝ) * Real.exp (t * |X j₀ ω|) := h1
        _ ≤ (k ! : ℝ) * ∑ j ∈ s, (Real.exp (t * X j ω) + Real.exp ((-t) * X j ω)) := by
            gcongr
            linarith [h2, h3]
    simp only [hgdef]
    rw [div_mul_eq_mul_div, le_div_iff₀ htk]
    exact hkey
  have hint : ∫ ω, g ω ∂μ ≤ (k ! : ℝ) / t ^ k * (2 * s.card * Real.exp (c * t ^ 2 / 2)) := by
    rw [hgdef, integral_const_mul]
    have hsplit : ∫ ω, (∑ j ∈ s, (Real.exp (t * X j ω) + Real.exp ((-t) * X j ω))) ∂μ
        = ∑ j ∈ s, (mgf (X j) μ t + mgf (X j) μ (-t)) := by
      have e1 : ∫ ω, (∑ j ∈ s, (Real.exp (t * X j ω) + Real.exp ((-t) * X j ω))) ∂μ
          = ∑ j ∈ s, ∫ ω, (Real.exp (t * X j ω) + Real.exp ((-t) * X j ω)) ∂μ :=
        integral_finsetSum s fun j hj =>
          ((hX j hj).integrable_exp_mul t).add ((hX j hj).integrable_exp_mul (-t))
      rw [e1]
      exact Finset.sum_congr rfl fun j hj =>
        integral_add ((hX j hj).integrable_exp_mul t) ((hX j hj).integrable_exp_mul (-t))
    rw [hsplit]
    have hterm : ∀ j ∈ s, mgf (X j) μ t + mgf (X j) μ (-t)
        ≤ 2 * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
      intro j hj
      have h1 := (hX j hj).mgf_le t
      have h2 := (hX j hj).mgf_le (-t)
      rw [show (c : ℝ) * (-t) ^ 2 / 2 = (c : ℝ) * t ^ 2 / 2 by ring] at h2
      linarith
    have hsum : ∑ j ∈ s, (mgf (X j) μ t + mgf (X j) μ (-t))
        ≤ 2 * s.card * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
      calc ∑ j ∈ s, (mgf (X j) μ t + mgf (X j) μ (-t))
          ≤ ∑ _j ∈ s, 2 * Real.exp ((c : ℝ) * t ^ 2 / 2) := Finset.sum_le_sum hterm
        _ = 2 * s.card * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
    gcongr
  have hsupnn : ∀ ω, (0:ℝ) ≤ s.sup' hs fun j => |X j ω| := by
    intro ω
    obtain ⟨j, hj⟩ := hs
    exact le_trans (abs_nonneg (X j ω)) (Finset.le_sup' (fun j => |X j ω|) hj)
  exact le_trans
    (integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg (hsupnn ω) k) hgi
      (.of_forall hpt)) hint

end OrientedLines

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Nat
namespace OrientedLines
variable {Ω ι : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem memLp_finset_sup_abs {X : ι → Ω → ℝ} {s : Finset ι} (hs : s.Nonempty)
    {p : ℝ≥0∞} (hX : ∀ j∈s, MemLp (X j) p μ) :
    MemLp (fun ω => s.sup' hs fun j => |X j ω|) p μ := by
  classical
  rw [show (fun ω => s.sup' hs fun j => |X j ω|)=s.sup' hs (fun j => fun ω => |X j ω|) from
    funext fun ω => (Finset.sup'_apply hs (fun j ω => |X j ω|) ω).symm]
  refine Finset.sup'_induction hs _ (p := fun f => MemLp f p μ) ?_ ?_
  · intro f hf g hg
    exact hf.sup hg
  · intro j hj
    exact (hX j hj).norm

omit [IsProbabilityMeasure μ] in
theorem lpNorm_natCast_eq_integral_pow {Z : Ω→ℝ} {p : ℕ} (hp : 1≤p)
    (hZ : MemLp Z p μ) :
    (lpNorm Z p μ)^p=∫ ω, |Z ω|^p ∂μ := by
  have hp0 : 0<(p:ℝ) := by exact_mod_cast hp
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast (Nat.ne_of_gt hp)) (by simp) hZ.1]
  simp only [ENNReal.toReal_natCast,Real.rpow_natCast,Real.norm_eq_abs]
  rw [← Real.rpow_natCast,← Real.rpow_mul (integral_nonneg fun _ => by positivity),
    inv_mul_cancel₀ hp0.ne', Real.rpow_one]

theorem lpNorm_nat_mono {Z : Ω→ℝ} {k p : ℕ} (hkp : k≤p) (hZ : MemLp Z p μ) :
    lpNorm Z k μ≤lpNorm Z p μ := by
  rw [← toReal_eLpNorm hZ.1,← toReal_eLpNorm hZ.1]
  exact ENNReal.toReal_mono hZ.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hkp) hZ.1)

omit [IsProbabilityMeasure μ] in
/-- The high moment of a finite maximum is bounded uniformly when its order
exceeds the logarithm of the number of variables. Independence is not required. -/
theorem lpNorm_finset_sup_abs_le_of_log_le {X : ι → Ω → ℝ} {c : NNReal} (hc : 0<c)
    (s : Finset ι) (hs : s.Nonempty) (hX : ∀ j∈s, HasSubgaussianMGF (X j) c μ)
    {p : ℕ} (hp : 1≤p) (hlog : Real.log (2*s.card:ℝ)≤p) :
    lpNorm (fun ω => s.sup' hs fun j => |X j ω|) p μ≤
      Real.exp 2 * Real.sqrt ((c:ℝ)*p) := by
  let Z := fun ω => s.sup' hs fun j => |X j ω|
  have hZn (ω : Ω) : 0≤Z ω := by
    obtain ⟨j,hj⟩ := hs
    exact (abs_nonneg (X j ω)).trans (Finset.le_sup' (fun j => |X j ω|) hj)
  have hZ := memLp_finset_sup_abs hs (p := (p:ENNReal)) (fun j hj => by
    exact_mod_cast (hX j hj).memLp (p:NNReal))
  have hp0 : 0<(p:ℝ) := by exact_mod_cast hp
  have hc0 : 0<(c:ℝ) := by exact_mod_cast hc
  let t := Real.sqrt ((p:ℝ)/c)
  have ht : 0<t := Real.sqrt_pos.2 (div_pos hp0 hc0)
  have htsq : t^2=(p:ℝ)/c := Real.sq_sqrt (by positivity)
  have ht' : (p:ℝ)/t=Real.sqrt ((c:ℝ)*p) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [div_pow,htsq,Real.sq_sqrt (by positivity)]
    field_simp
  have hN0 : 0<(2*s.card:ℝ) := by
    have := hs.card_pos
    positivity
  have hN : (2*s.card:ℝ)≤Real.exp p := by
    rw [← Real.exp_log hN0]
    exact Real.exp_le_exp.mpr hlog
  have hct : (c:ℝ)*t^2/2≤p := by rw [htsq]; field_simp; linarith
  have hfac : (p ! :ℝ)≤(p:ℝ)^p := by exact_mod_cast Nat.factorial_le_pow p
  apply (pow_le_pow_iff_left₀ (lpNorm_nonneg) (by positivity) (Nat.ne_of_gt hp)).mp
  rw [lpNorm_natCast_eq_integral_pow hp hZ]
  change (∫ ω, |Z ω|^p ∂μ)≤_
  have hZabs (ω : Ω) : |Z ω|=Z ω := abs_of_nonneg (hZn ω)
  simp_rw [hZabs]
  dsimp only [Z]
  calc
    _ ≤ (p ! :ℝ)/t^p*(2*s.card*Real.exp ((c:ℝ)*t^2/2)) :=
      integral_sup_abs_pow_le s hs hX p ht
    _ ≤ (p:ℝ)^p/t^p*(Real.exp p*Real.exp p) := by
      gcongr
    _ = (Real.exp 2*Real.sqrt ((c:ℝ)*p))^p := by
      rw [← div_pow,ht',← Real.exp_add,mul_pow,← Real.exp_nat_mul]
      rw [show (p:ℝ)+p=(p:ℝ)*2 by ring]
      ring


/-- The maximum bound in the form used for line-variable restriction. -/
theorem lpNorm_finset_sup_abs_le_log {X : ι → Ω → ℝ} {c : NNReal} (hc : 0<c)
    (s : Finset ι) (hs : s.Nonempty) (hX : ∀ j∈s, HasSubgaussianMGF (X j) c μ)
    {k : ℕ} (hk : 1≤k) :
    lpNorm (fun ω => s.sup' hs fun j => |X j ω|) k μ≤
      Real.exp 2*Real.sqrt ((c:ℝ)*(k+Real.log (2*s.card:ℝ)+1)) := by
  let p := k+⌈Real.log (2*s.card:ℝ)⌉₊
  have hcard : 1≤s.card := hs.card_pos
  have hCard0 : (1:ℝ)≤s.card := by exact_mod_cast hcard
  have hCard : 1≤(2*s.card:ℝ) := by linarith
  have hlog := Real.log_nonneg hCard
  have hkp : k≤p := Nat.le_add_right _ _
  have hp : 1≤p := hk.trans hkp
  have hPc : (⌈Real.log (2*s.card:ℝ)⌉₊ : ℕ)≤p := Nat.le_add_left _ _
  have hp' : Real.log (2*s.card:ℝ)≤p := (Nat.le_ceil _).trans (by exact_mod_cast hPc)
  have hP : (p:ℝ)≤k+Real.log (2*s.card:ℝ)+1 := by
    dsimp only [p]
    push_cast
    linarith [Nat.ceil_lt_add_one hlog]
  have hZ := memLp_finset_sup_abs hs (p := (p:ENNReal)) (fun j hj => by
    exact_mod_cast (hX j hj).memLp (p:NNReal))
  exact (lpNorm_nat_mono hkp hZ).trans ((lpNorm_finset_sup_abs_le_of_log_le hc s hs hX hp hp').trans
    (by gcongr))

end OrientedLines
