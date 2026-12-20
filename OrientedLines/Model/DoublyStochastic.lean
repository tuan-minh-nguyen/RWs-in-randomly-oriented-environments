module

public import OrientedLines.Model.AdjointGenerator
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Bounded doubly stochastic rates

The real L² generator and adjoint satisfy the identities in Section 2.1.
-/

@[expose] public section
open MeasureTheory Finset Filter
open scoped ENNReal
namespace OrientedLines

/-- The rates and their measure-preserving translations in Section 2.1.
The moves form a finite set closed under reversal. -/
structure DoublyStochasticRates (K Ω : Type*) [Fintype K] [MeasurableSpace Ω] (μ : Measure Ω) where
  reverse : K ≃ K
  reverse_reverse : ∀ k, reverse (reverse k)=k
  shift : K → Ω ≃ᵐ Ω
  shift_reverse : ∀ k, shift (reverse k)=(shift k).symm
  preserving : ∀ k, MeasurePreserving (shift k) μ μ
  p : K → Ω → ℝ
  measurable_p : ∀ k, Measurable (p k)
  bound : ℝ
  rate_bound : ∀ k, ∀ᵐ ω ∂μ, 0≤p k ω ∧ p k ω≤bound
  doubly_stochastic : ∀ᵐ ω ∂μ, ∑ k,p k ω = ∑ k,p (reverse k) (shift k ω)

namespace DoublyStochasticRates
variable {K Ω : Type*} [Fintype K] [MeasurableSpace Ω] {μ : Measure Ω}
variable (P : DoublyStochasticRates K Ω μ)

def reverseRate (k : K) (ω : Ω) : ℝ := P.p (P.reverse k) (P.shift k ω)
noncomputable def symmetricRate (k : K) (ω : Ω) : ℝ := (P.p k ω+P.reverseRate k ω)/2
noncomputable def antisymmetricRate (k : K) (ω : Ω) : ℝ := (P.p k ω-P.reverseRate k ω)/2
noncomputable def generator (f : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k,P.p k ω*(f (P.shift k ω)-f ω)
noncomputable def adjGenerator (f : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k,P.reverseRate k ω*(f (P.shift k ω)-f ω)

theorem reverseRate_reverse (k : K) (ω : Ω) :
    P.reverseRate (P.reverse k) (P.shift k ω)=P.p k ω := by
  simp [reverseRate,P.reverse_reverse,P.shift_reverse]

theorem symmetricRate_reverse (k : K) (ω : Ω) :
    P.symmetricRate (P.reverse k) (P.shift k ω)=P.symmetricRate k ω := by
  rw [symmetricRate,P.reverseRate_reverse,symmetricRate]
  unfold reverseRate
  ring

theorem antisymmetricRate_reverse (k : K) (ω : Ω) :
    P.antisymmetricRate (P.reverse k) (P.shift k ω)= -P.antisymmetricRate k ω := by
  rw [antisymmetricRate,P.reverseRate_reverse,antisymmetricRate]
  unfold reverseRate
  ring

theorem ae_sum_antisymmetricRate :
    ∀ᵐ ω ∂μ, ∑ k,P.antisymmetricRate k ω=0 := by
  filter_upwards [P.doubly_stochastic] with ω h
  simp only [antisymmetricRate,reverseRate]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,h,sub_self,zero_div]

theorem measurable_reverseRate (k : K) : Measurable (P.reverseRate k) :=
  (P.measurable_p (P.reverse k)).comp (P.shift k).measurable

theorem ae_reverseRate_bound (k : K) :
    ∀ᵐ ω ∂μ, 0≤P.reverseRate k ω ∧ P.reverseRate k ω≤P.bound :=
  (P.preserving k).quasiMeasurePreserving.tendsto_ae (P.rate_bound (P.reverse k))

theorem memLp_mul_rate {f : Ω → ℝ} {r : Ω → ℝ} {C : ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ)
    (hr : Measurable r) (hC : ∀ᵐ ω ∂μ, 0≤r ω ∧ r ω≤C) :
    MemLp (fun ω => r ω*f ω) p μ := by
  refine hf.of_le_mul (c:=C) (hr.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hC] with ω hω
  rw [norm_mul,Real.norm_eq_abs (r ω),abs_of_nonneg hω.1]
  exact mul_le_mul_of_nonneg_right hω.2 (norm_nonneg _)

theorem memLp_generator {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    MemLp (P.generator f) 2 μ := by
  classical
  have ht k : MemLp (fun ω => P.p k ω*(f (P.shift k ω)-f ω)) 2 μ :=
    memLp_mul_rate ((hf.comp_measurePreserving (P.preserving k)).sub hf) (P.measurable_p k) (P.rate_bound k)
  exact memLp_finsetSum Finset.univ (fun k _ => ht k)

/-- Boundedness on L² with constant twice the number of moves times the rate bound. -/
theorem eLpNorm_generator_le {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm (P.generator f) 2 μ ≤
      (Fintype.card K : ℝ≥0∞)*2*ENNReal.ofReal P.bound*eLpNorm f 2 μ := by
  classical
  let d (k : K) (ω : Ω) := f (P.shift k ω)-f ω
  let g (k : K) (ω : Ω) := P.p k ω*d k ω
  have hd (k : K) : MemLp (d k) 2 μ := (hf.comp_measurePreserving (P.preserving k)).sub hf
  have hg (k : K) : MemLp (g k) 2 μ := memLp_mul_rate (hd k) (P.measurable_p k) (P.rate_bound k)
  have hb (k : K) : eLpNorm (d k) 2 μ ≤ 2*eLpNorm f 2 μ := by
    have h := eLpNorm_sub_le (hf.comp_measurePreserving (P.preserving k)).aestronglyMeasurable
      hf.aestronglyMeasurable (by norm_num : (1:ℝ≥0∞)≤2)
    change eLpNorm (d k) 2 μ ≤ _
    calc
      _ ≤ eLpNorm (f ∘ P.shift k) 2 μ+eLpNorm f 2 μ := h
      _ = _ := by rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (P.preserving k),two_mul]
  have hgb (k : K) : eLpNorm (g k) 2 μ ≤ ENNReal.ofReal P.bound*(2*eLpNorm f 2 μ) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f:=g k) (g:=d k) (c:=P.bound) ?_ 2).trans
      (mul_le_mul_of_nonneg_left (hb k) (by positivity))
    filter_upwards [P.rate_bound k] with ω h
    dsimp [g]
    rw [abs_mul,abs_of_nonneg h.1]
    exact mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)
  rw [show P.generator f = ∑ k,g k from by funext ω; simp [generator,g,d]]
  calc
    _ ≤ ∑ k,eLpNorm (g k) 2 μ := eLpNorm_sum_le (fun k _ => (hg k).aestronglyMeasurable) (by norm_num)
    _ ≤ ∑ _k : K, ENNReal.ofReal P.bound*(2*eLpNorm f 2 μ) := Finset.sum_le_sum fun k _ => hgb k
    _ = _ := by simp [nsmul_eq_mul]; ac_rfl

theorem memLp_adjGenerator {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    MemLp (P.adjGenerator f) 2 μ := by
  classical
  have ht k : MemLp (fun ω => P.reverseRate k ω*(f (P.shift k ω)-f ω)) 2 μ :=
    memLp_mul_rate ((hf.comp_measurePreserving (P.preserving k)).sub hf)
      (P.measurable_reverseRate k) (P.ae_reverseRate_bound k)
  exact memLp_finsetSum Finset.univ (fun k _ => ht k)

theorem integral_shift_term (f g : Ω → ℝ) (k : K) :
    (∫ ω,f ω*P.p k ω*g (P.shift k ω) ∂μ) =
      ∫ ω,f (P.shift (P.reverse k) ω)*P.reverseRate (P.reverse k) ω*g ω ∂μ := by
  rw [← (P.preserving (P.reverse k)).integral_comp' (fun ω => f ω*P.p k ω*g (P.shift k ω))]
  apply integral_congr_ae
  filter_upwards with ω
  have he : P.shift k (P.shift (P.reverse k) ω)=ω := by rw [P.shift_reverse]; simp
  rw [he,reverseRate,P.reverse_reverse]

private theorem integrable_mul_three {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {r : Ω → ℝ} {C : ℝ} (hr : Measurable r) (hC : ∀ᵐ ω ∂μ, 0≤r ω ∧ r ω≤C) :
    Integrable (fun ω => f ω*r ω*g ω) μ := by
  let : ENNReal.HolderTriple 2 2 1 := ⟨by
    rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have h := hf.integrable_mul (memLp_mul_rate hg hr hC)
  convert h using 1
  funext ω
  simp only [Pi.mul_apply]
  ring

/-- The full L² adjoint identity in (Ggen), for arbitrary doubly stochastic
bounded rates and measure-preserving shifts. -/
theorem integral_generator_adjoint {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ ω, f ω*P.generator g ω ∂μ) = ∫ ω, P.adjGenerator f ω*g ω ∂μ := by
  classical
  let A k := ∫ ω,f ω*P.p k ω*g (P.shift k ω) ∂μ
  let B k := ∫ ω,f (P.shift k ω)*P.reverseRate k ω*g ω ∂μ
  let C k := ∫ ω,f ω*P.p k ω*g ω ∂μ
  let D k := ∫ ω,f ω*P.reverseRate k ω*g ω ∂μ
  have hiA (k : K) : Integrable (fun ω => f ω*P.p k ω*g (P.shift k ω)) μ := integrable_mul_three hf (hg.comp_measurePreserving (P.preserving k)) (P.measurable_p k) (P.rate_bound k)
  have hiB (k : K) : Integrable (fun ω => f (P.shift k ω)*P.reverseRate k ω*g ω) μ := integrable_mul_three (hf.comp_measurePreserving (P.preserving k)) hg
    (P.measurable_reverseRate k) (P.ae_reverseRate_bound k)
  have hiC k := integrable_mul_three hf hg (P.measurable_p k) (P.rate_bound k)
  have hiD k := integrable_mul_three hf hg (P.measurable_reverseRate k) (P.ae_reverseRate_bound k)
  have h1 : (∫ ω,f ω*P.generator g ω ∂μ)=(∑ k,A k)-(∑ k,C k) := by
    have he : (fun ω => f ω*P.generator g ω) =
        fun ω => ∑ k, (f ω*P.p k ω*g (P.shift k ω)-f ω*P.p k ω*g ω) := by
      funext ω
      rw [generator,Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [he,integral_finsetSum Finset.univ (f:=fun k ω => f ω*P.p k ω*g (P.shift k ω)-f ω*P.p k ω*g ω) (fun k _ => (hiA k).sub (hiC k)),← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => integral_sub (hiA k) (hiC k)
  have h2 : (∫ ω,P.adjGenerator f ω*g ω ∂μ)=(∑ k,B k)-(∑ k,D k) := by
    have he : (fun ω => P.adjGenerator f ω*g ω) =
        fun ω => ∑ k, (f (P.shift k ω)*P.reverseRate k ω*g ω-f ω*P.reverseRate k ω*g ω) := by
      funext ω
      rw [adjGenerator,Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [he,integral_finsetSum Finset.univ (f:=fun k ω => f (P.shift k ω)*P.reverseRate k ω*g ω-f ω*P.reverseRate k ω*g ω) (fun k _ => (hiB k).sub (hiD k)),← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => integral_sub (hiB k) (hiD k)
  have hAB : ∑ k,A k=∑ k,B k := by
    calc
      _ = ∑ k,B (P.reverse k) := Finset.sum_congr rfl fun k _ => P.integral_shift_term f g k
      _ = _ := P.reverse.sum_comp B
  have hCD : ∑ k,C k=∑ k,D k := by
    rw [← integral_finsetSum _ (fun k _ => hiC k),← integral_finsetSum _ (fun k _ => hiD k)]
    apply integral_congr_ae
    filter_upwards [P.doubly_stochastic] with ω hω
    rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum]
    exact congrArg (fun r => f ω*r*g ω) hω
  rw [h1,h2,hAB,hCD]


theorem measurable_symmetricRate (k : K) : Measurable (P.symmetricRate k) :=
  ((P.measurable_p k).add (P.measurable_reverseRate k)).div_const 2

theorem ae_symmetricRate_bound (k : K) :
    ∀ᵐ ω ∂μ, 0≤P.symmetricRate k ω ∧ P.symmetricRate k ω≤P.bound := by
  filter_upwards [P.rate_bound k,P.ae_reverseRate_bound k] with ω h1 h2
  unfold symmetricRate
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

theorem generator_add_adjGenerator (f : Ω → ℝ) (ω : Ω) :
    P.generator f ω+P.adjGenerator f ω =
      2*∑ k,P.symmetricRate k ω*(f (P.shift k ω)-f ω) := by
  unfold generator adjGenerator symmetricRate
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The full L² Dirichlet-form identity (dirform). -/
theorem integral_dirichletForm {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    -(∫ ω,f ω*P.generator f ω ∂μ) =
      (∑ k, ∫ ω,P.symmetricRate k ω*(f (P.shift k ω)-f ω)^2 ∂μ)/2 := by
  classical
  let d (k : K) (ω : Ω) := f (P.shift k ω)-f ω
  let A k := ∫ ω,f ω*P.symmetricRate k ω*d k ω ∂μ
  let B k := ∫ ω,f (P.shift k ω)*P.symmetricRate k ω*d k ω ∂μ
  let C k := ∫ ω,P.symmetricRate k ω*(d k ω)^2 ∂μ
  have hd (k : K) : MemLp (d k) 2 μ := (hf.comp_measurePreserving (P.preserving k)).sub hf
  have hAi (k : K) : Integrable (fun ω => f ω*P.symmetricRate k ω*d k ω) μ :=
    integrable_mul_three hf (hd k) (P.measurable_symmetricRate k) (P.ae_symmetricRate_bound k)
  have hBi (k : K) : Integrable (fun ω => f (P.shift k ω)*P.symmetricRate k ω*d k ω) μ :=
    integrable_mul_three (hf.comp_measurePreserving (P.preserving k)) (hd k)
      (P.measurable_symmetricRate k) (P.ae_symmetricRate_bound k)
  have hC (k : K) : C k=B k-A k := by
    dsimp [A,B,C]
    rw [← integral_sub (hBi k) (hAi k)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by dsimp [d]; ring)
  have hAB (k : K) : A k= -B (P.reverse k) := by
    dsimp [A,B]
    rw [← (P.preserving (P.reverse k)).integral_comp' (fun ω => f ω*P.symmetricRate k ω*d k ω),
      ← integral_neg]
    apply integral_congr_ae
    filter_upwards with ω
    have he : P.shift k (P.shift (P.reverse k) ω)=ω := by rw [P.shift_reverse]; simp
    have hs : P.symmetricRate k (P.shift (P.reverse k) ω)=P.symmetricRate (P.reverse k) ω := by
      have hh := P.symmetricRate_reverse (P.reverse k) ω
      rwa [P.reverse_reverse] at hh
    dsimp [d]
    rw [hs,he]
    ring
  have hsumAB : ∑ k,A k= -(∑ k,B k) := by
    calc
      _ = ∑ k,-B (P.reverse k) := Finset.sum_congr rfl fun k _ => hAB k
      _ = _ := by rw [Finset.sum_neg_distrib,P.reverse.sum_comp B]
  have hsumC : ∑ k,C k=(∑ k,B k)-(∑ k,A k) := by simp_rw [hC]; rw [Finset.sum_sub_distrib]
  let I := ∫ ω,f ω*P.generator f ω ∂μ
  have hAdj : I = ∫ ω,f ω*P.adjGenerator f ω ∂μ := by
    rw [show I = ∫ ω, f ω*P.generator f ω ∂μ from rfl,P.integral_generator_adjoint hf hf]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
  let : ENNReal.HolderTriple 2 2 1 := ⟨by
    rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hG : Integrable (fun ω => f ω*P.generator f ω) μ := hf.integrable_mul (P.memLp_generator hf)
  have hG' : Integrable (fun ω => f ω*P.adjGenerator f ω) μ := hf.integrable_mul (P.memLp_adjGenerator hf)
  have hI : I+I=2*(∑ k,A k) := by
    suffices hh : I+(∫ ω,f ω*P.adjGenerator f ω ∂μ)=2*(∑ k,A k) by
      exact (congrArg (fun x => I+x) hAdj).trans hh

    dsimp only [I]
    rw [← integral_add hG hG']
    have he : (fun ω => f ω*P.generator f ω+f ω*P.adjGenerator f ω)=
        fun ω => 2*(∑ k,f ω*P.symmetricRate k ω*d k ω) := by
      funext ω
      rw [← mul_add,P.generator_add_adjGenerator,mul_left_comm,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      dsimp [d]
      ring
    rw [he,integral_const_mul,integral_finsetSum Finset.univ (fun k _ => hAi k)]
  change -I=(∑ k,C k)/2
  linarith

theorem integral_antisymmetricRate [IsFiniteMeasure μ] (k : K) :
    2*(∫ ω,P.antisymmetricRate k ω ∂μ) =
      (∫ ω,P.p k ω ∂μ)-(∫ ω,P.p (P.reverse k) ω ∂μ) := by
  have h (j : K) : Integrable (P.p j) μ := by
    have hh : MemLp (fun ω => P.p j ω * (1:ℝ)) 1 μ :=
      memLp_mul_rate (memLp_const 1) (P.measurable_p j) (P.rate_bound j)
    simpa using (memLp_one_iff_integrable.1 hh)
  have hr : Integrable (P.reverseRate k) μ :=
    (P.preserving k).integrable_comp_of_integrable (h (P.reverse k))
  simp only [antisymmetricRate,integral_div,integral_sub (h k) hr]
  rw [show (∫ ω,P.reverseRate k ω ∂μ) = ∫ ω,P.p (P.reverse k) ω ∂μ from
    (P.preserving k).integral_comp' (P.p (P.reverse k))]
  ring

theorem adjGenerator_const (a : ℝ) (ω : Ω) : P.adjGenerator (fun _ => a) ω = 0 := by
  simp [adjGenerator]

theorem integral_generator [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω,P.generator f ω ∂μ = 0 := by
  have h := P.integral_generator_adjoint (memLp_const (μ:=μ) (p:=2) (1:ℝ)) hf
  simpa [P.adjGenerator_const] using h

/-- Under uniform ellipticity, vanishing Dirichlet energy forces invariance along every move. -/
theorem ae_shift_eq_of_zero_energy {f : Ω → ℝ} (hf : MemLp f 2 μ)
    {s : ℝ} (hs : 0<s) (hel : ∀ k, ∀ᵐ ω ∂μ, s≤P.symmetricRate k ω)
    (hzero : (∫ ω,f ω*P.generator f ω ∂μ)=0) (k : K) :
    ∀ᵐ ω ∂μ, f (P.shift k ω)=f ω := by
  classical
  let d (j : K) (ω : Ω) := f (P.shift j ω)-f ω
  let C (j : K) (ω : Ω) := P.symmetricRate j ω*(d j ω)^2
  have hn (j : K) : 0 ≤ᵐ[μ] C j := by
    filter_upwards [P.ae_symmetricRate_bound j] with ω h
    exact mul_nonneg h.1 (sq_nonneg _)
  have hi (j : K) : Integrable (C j) μ := by
    have hd : MemLp (d j) 2 μ := (hf.comp_measurePreserving (P.preserving j)).sub hf
    have h := integrable_mul_three hd hd (P.measurable_symmetricRate j) (P.ae_symmetricRate_bound j)
    convert h using 1
    funext ω
    dsimp [C]
    ring
  have hz : ∑ j,∫ ω,C j ω ∂μ = 0 := by
    have h := P.integral_dirichletForm hf
    rw [hzero,neg_zero] at h
    change 0 = (∑ j,∫ ω,C j ω ∂μ)/2 at h
    linarith
  have hk : (∫ ω,C k ω ∂μ)=0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => integral_nonneg_of_ae (hn j))).1 hz k (Finset.mem_univ _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (hn k) (hi k)).1 hk,hel k] with ω hω hsω
  have hpos : 0<P.symmetricRate k ω := hs.trans_le hsω
  change P.symmetricRate k ω*(d k ω)^2=0 at hω
  have hh := (mul_eq_zero.1 hω).resolve_left (ne_of_gt hpos)
  dsimp [d] at hh
  nlinarith

end DoublyStochasticRates

/-- The translations of the line environment as measurable equivalences. -/
def translateMeasurableEquiv {dfix : ℕ} (x : Lattice) : Environment dfix ≃ᵐ Environment dfix where
  toFun := translate x
  invFun := translate (-x)
  left_inv := translate_neg_translate x
  right_inv ω := by simpa using translate_neg_translate (-x) ω
  measurable_toFun := measurable_translate x
  measurable_invFun := measurable_translate (-x)

/-- The rates of Theorem 1.1 are an instance of Section 2.1. -/
noncomputable def lineDoublyStochasticRates (dfix : ℕ) :
    DoublyStochasticRates Choice (Environment dfix) (environmentLaw dfix) where
  reverse := flipEquiv
  reverse_reverse := flipChoice_flipChoice
  shift k := translateMeasurableEquiv (spatialJump k)
  shift_reverse k := by
    apply MeasurableEquiv.ext
    funext ω
    change translate (spatialJump (flipChoice k)) ω=translate (-spatialJump k) ω
    rw [spatialJump_flipChoice]
  preserving k := measurePreserving_translate (spatialJump k)
  p k ω := jumpRate ω 0 k
  measurable_p k := measurable_jumpRate 0 k
  bound := 1
  rate_bound k := Filter.Eventually.of_forall fun ω => ⟨jumpRate_nonneg ω 0 k,jumpRate_le_one ω 0 k⟩
  doubly_stochastic := Filter.Eventually.of_forall fun ω => (sum_jumpRate_flip_translate ω).symm

@[simp] theorem lineDoublyStochasticRates_generator (dfix : ℕ) (f : Environment dfix → ℝ) :
    (lineDoublyStochasticRates dfix).generator f=envGenerator f := rfl

@[simp] theorem lineDoublyStochasticRates_adjGenerator (dfix : ℕ) (f : Environment dfix → ℝ) :
    (lineDoublyStochasticRates dfix).adjGenerator f=adjEnvGenerator f := rfl

end OrientedLines
