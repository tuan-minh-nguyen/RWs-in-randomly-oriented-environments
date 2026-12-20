module

public import OrientedLines.Analysis.SubgaussianMoments
public import Mathlib.Probability.Independence.Integration
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Even moments of centered weighted sums

We expand an even power, count the functions with no singleton fiber, and
apply the result over independent classes for Proposition 3.3. -/

@[expose] public section
namespace OrientedLines
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-- The number of maps with no singleton fiber is at most the number of maps
obtained by choosing at most half as many values and assigning the positions. -/
theorem card_no_singleton_fiber {J : Type*} [Fintype J] [DecidableEq J]
    (m : ℕ) (hm : 0 < m) :
    (Finset.univ.filter (fun f : Fin (2*m) → J =>
      ∀ j, (Finset.univ.filter (fun i => f i = j)).card ≠ 1)).card ≤
        (Fintype.card J)^m * m^(2*m) := by
  classical
  let S := Finset.univ.filter (fun f : Fin (2*m) → J =>
      ∀ j, (Finset.univ.filter (fun i => f i = j)).card ≠ 1)
  change S.card ≤ _
  let A (f : S) := Finset.univ.image f.val
  have hA (f : S) : (A f).card ≤ m := by
    have hf := (Finset.mem_filter.mp f.property).2
    have hsum : ∑ j ∈ A f, (Finset.univ.filter (fun i => f.val i = j)).card = 2*m := by
      rw [← Finset.card_eq_sum_card_image]
      simp
    have hle : ∑ j ∈ A f, (2 : ℕ) ≤ ∑ j ∈ A f, (Finset.univ.filter (fun i => f.val i = j)).card := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      have hpos : 0 < (Finset.univ.filter (fun a => f.val a = f.val i)).card :=
        Finset.card_pos.mpr ⟨i, by simp⟩
      have hne := hf (f.val i)
      omega
    rw [Finset.sum_const_nat (fun _ _ => rfl), hsum] at hle
    omega
  let e (f : S) : A f ↪ Fin m := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hA f))
  let (f : S) : Nonempty (A f) := ⟨⟨f.val ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
  let enc (f : S) : Fin (2*m) → Fin m := fun i => e f ⟨f.val i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let dec (f : S) : Fin m → J := fun j => (Function.invFun (e f) j).val
  have hdec (f : S) (i : Fin (2*m)) : dec f (enc f i) = f.val i := by
    dsimp [dec, enc]
    rw [Function.leftInverse_invFun (e f).injective]
  have hinj : Function.Injective (fun f : S => (dec f, enc f)) := by
    intro f g h
    apply Subtype.ext
    funext i
    rw [← hdec f i, ← hdec g i]
    have hd : dec f = dec g := congrArg Prod.fst h
    have he : enc f = enc g := congrArg Prod.snd h
    rw [hd, he]
  have h := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_prod, Fintype.card_fun] using h


variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- The integral of a product of n factors is bounded by their common
L^n bound raised to the nth power. No independence is needed. -/
theorem abs_integral_prod_fin_le {n : ℕ} (hn : 0 < n) {F : Fin n → Ω → ℝ}
    (hLp : ∀ i, MemLp (F i) (↑n : ℝ≥0∞) μ)
    {B : ℝ} (_hB : 0≤B) (hbound : ∀ i, lpNorm (F i) (↑n : ℝ≥0∞) μ ≤ B) :
    |∫ ω, ∏ i, F i ω ∂μ| ≤ B^n := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hw : ∑ i : Fin n, (n:ℝ)⁻¹ = 1 := by simp [hnR.ne']
  have hpoint (ω : Ω) : |∏ i, F i ω| ≤ (n:ℝ)⁻¹ * ∑ i, |F i ω|^n := by
    have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin n))
      (fun _ => (n:ℝ)⁻¹) (fun i => |F i ω|^n) (fun _ _ => by positivity) hw (fun _ _ => by positivity)
    simp only [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hnR.ne',
      Real.rpow_one, ← Finset.mul_sum] at h
    simpa only [Finset.abs_prod, Real.rpow_natCast] using h
  have hi : Integrable (fun ω => (n:ℝ)⁻¹ * ∑ i, |F i ω|^n) μ :=
    (integrable_finsetSum _ (fun i _ => by simpa [Real.norm_eq_abs] using (hLp i).integrable_norm_pow hn.ne')).const_mul _
  calc
    |∫ ω, ∏ i, F i ω ∂μ| ≤ ∫ ω, |∏ i, F i ω| ∂μ := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (f := fun ω => ∏ i, F i ω) (μ:=μ))
    _ ≤ ∫ ω, (n:ℝ)⁻¹ * ∑ i, |F i ω|^n ∂μ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hi
      exact Filter.Eventually.of_forall hpoint
    _ = (n:ℝ)⁻¹ * ∑ i, (lpNorm (F i) (↑n : ℝ≥0∞) μ)^n := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => by
        simpa [Real.norm_eq_abs] using (hLp i).integrable_norm_pow hn.ne')]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (lpNorm_natCast_eq_integral_pow (by omega) (hLp i)).symm
    _ ≤ (n:ℝ)⁻¹ * ∑ i : Fin n, B^n := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ lpNorm_nonneg (hbound i) _) (by positivity)
    _ = B^n := by simp [hnR.ne']

omit [IsProbabilityMeasure μ] in
/-- A polynomial-in-order bound for sums whose mixed moments with singleton fibers vanish.
We count terms with no singleton in the expansion of the even power. -/
theorem lpNorm_sum_even_of_singleton_cancellation {X : J → Ω → ℝ}
    (m : ℕ) (hm : 0 < m)
    (B : ℝ) (hB : 0 ≤ B) (hLp : ∀ j, MemLp (X j) (↑(2*m) : ℝ≥0∞) μ)
    (hbound : ∀ j, lpNorm (X j) (↑(2*m) : ℝ≥0∞) μ ≤ B)
    [DecidableEq J] (hcancel : ∀ f : Fin (2*m) → J, (∃ j, (Finset.univ.filter (fun i => f i = j)).card = 1) →
      ∫ ω, ∏ i, X (f i) ω ∂μ = 0) :
    lpNorm (fun ω => ∑ j, X j ω) (↑(2*m) : ℝ≥0∞) μ ≤
      (m : ℝ) * Real.sqrt (Fintype.card J : ℝ) * B := by
  classical
  let n := 2*m
  have hn : 0 < n := by dsimp [n]; omega
  let a (f : Fin n → J) (j : J) := (Finset.univ.filter (fun i => f i = j)).card
  have hintegrable (f : Fin n → J) : Integrable (fun ω => ∏ i, X (f i) ω) μ := by
    have h := MemLp.prod' (s := (Finset.univ : Finset (Fin n)))
      (p := fun _ => (n : ℝ≥0∞)) (f := fun i => X (f i)) (fun i _ => hLp (f i))
    have hexp : (∑ i : Fin n, (n : ℝ≥0∞)⁻¹)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.mul_inv_cancel]
      · simp
      · exact_mod_cast hn.ne'
      · simp
    rw [hexp, memLp_one_iff_integrable] at h
    exact h
  have hterm (f : Fin n → J) :
      |∫ ω, ∏ i, X (f i) ω ∂μ| ≤ B^n :=
    abs_integral_prod_fin_le hn (fun i => hLp (f i)) hB (fun i => hbound (f i))
  let S := Finset.univ.filter (fun f : Fin n → J => ∀ j, a f j ≠ 1)
  have hzero (f : Fin n → J) (hf : f ∉ S) : ∫ ω, ∏ i, X (f i) ω ∂μ = 0 := by
    have hnot : ¬ ∀ j, a f j ≠ 1 := by simpa [S] using hf
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    exact hcancel f ⟨j, hj⟩
  have hLsum : MemLp (fun ω => ∑ j, X j ω) (↑n : ℝ≥0∞) μ :=
    by simpa only [Finset.sum_apply] using (memLp_finsetSum (s := (Finset.univ : Finset J)) (fun j _ => hLp j))
  have hpow :
      (lpNorm (fun ω => ∑ j, X j ω) (↑n : ℝ≥0∞) μ)^n =
        ∫ ω, (∑ j, X j ω)^n ∂μ := by
    rw [lpNorm_natCast_eq_integral_pow (by omega) hLsum]
    congr 1
    funext ω
    rw [pow_mul, pow_mul, sq_abs]
  have hcount : S.card ≤ (Fintype.card J)^m * m^n := card_no_singleton_fiber m hm
  have hest :
      (lpNorm (fun ω => ∑ j, X j ω) (↑n : ℝ≥0∞) μ)^n ≤
        ((Fintype.card J : ℝ)^m * (m : ℝ)^n) * B^n := by
    rw [hpow]
    simp_rw [Fintype.sum_pow]
    rw [integral_finsetSum _ (fun f _ => hintegrable f)]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun f _ hf => hzero f hf)]
    calc
      ∑ f ∈ S, ∫ ω, ∏ i, X (f i) ω ∂μ ≤ ∑ f ∈ S, B^n := by
        exact Finset.sum_le_sum fun f _ => (le_abs_self _).trans (hterm f)
      _ = (S.card : ℝ) * B^n := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (pow_nonneg hB _)
  apply (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) hn.ne').mp
  change (lpNorm (fun ω => ∑ j, X j ω) (↑n : ℝ≥0∞) μ)^n ≤ _
  convert hest using 1
  dsimp [n]
  rw [mul_pow, mul_pow, show (Real.sqrt (Fintype.card J : ℝ))^(2*m) = (Fintype.card J : ℝ)^m by rw [pow_mul, Real.sq_sqrt (by positivity)]]
  ring


omit [IsProbabilityMeasure μ] in
/-- Independence and centering eliminate every mixed moment with a singleton fiber. -/
theorem integral_independent_prod_eq_zero {X : J → Ω → ℝ} [DecidableEq J]
    (hX : iIndepFun X μ) (hM : ∀ j, Measurable (X j))
    (h0 : ∀ j, ∫ ω, X j ω ∂μ = 0) {n : ℕ} (f : Fin n → J)
    (hs : ∃ j, (Finset.univ.filter (fun i => f i = j)).card = 1) :
    ∫ ω, ∏ i, X (f i) ω ∂μ = 0 := by
  classical
  let a (j : J) := (Finset.univ.filter (fun i => f i = j)).card
  have hfactor (ω : Ω) : ∏ i, X (f i) ω = ∏ j, (X j ω)^(a j) := by
    rw [Finset.prod_comp (fun j => X j ω) f]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : (Finset.univ.filter (fun i => f i = j)).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    simp [hz]
  simp_rw [hfactor]
  rw [hX.integral_fun_prod_comp (f := fun j (x : ℝ) => x^a j) (fun j => (hM j).aemeasurable)
      (fun j => (measurable_id.pow_const (a j)).aestronglyMeasurable)]
  obtain ⟨j,hj⟩ := hs
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  have ha : a j = 1 := hj
  simp [ha, h0 j]

/-- The product of functions on independent probability spaces has the product
of their probability norms, at positive integer orders. -/
theorem memLp_lpNorm_mul_prod {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {n : ℕ} (hn : 0<n) {X : Ω → ℝ} {Y : Ξ → ℝ}
    (hX : MemLp X (↑n : ℝ≥0∞) μ) (hY : MemLp Y (↑n : ℝ≥0∞) ν) :
    MemLp (fun z : Ω×Ξ => X z.1 * Y z.2) (↑n : ℝ≥0∞) (μ.prod ν) ∧
      lpNorm (fun z : Ω×Ξ => X z.1 * Y z.2) (↑n : ℝ≥0∞) (μ.prod ν) =
        lpNorm X (↑n : ℝ≥0∞) μ * lpNorm Y (↑n : ℝ≥0∞) ν := by
  have hm : AEStronglyMeasurable (fun z : Ω×Ξ => X z.1 * Y z.2) (μ.prod ν) :=
    hX.1.comp_fst.mul hY.1.comp_snd
  have hI := (hX.integrable_norm_pow hn.ne').mul_prod (hY.integrable_norm_pow hn.ne')
  have he : MemLp (fun z : Ω×Ξ => X z.1 * Y z.2) (↑n : ℝ≥0∞) (μ.prod ν) := by
    rw [← integrable_norm_rpow_iff hm (by exact_mod_cast hn.ne') (by simp)]
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, norm_mul, mul_pow] using hI
  refine ⟨he,?_⟩
  apply (pow_left_inj₀ lpNorm_nonneg (mul_nonneg lpNorm_nonneg lpNorm_nonneg) hn.ne').mp
  rw [lpNorm_natCast_eq_integral_pow (by omega) he, mul_pow,
    lpNorm_natCast_eq_integral_pow (by omega) hX, lpNorm_natCast_eq_integral_pow (by omega) hY]
  simp_rw [abs_mul, mul_pow]
  exact integral_prod_mul (μ:=μ) (ν:=ν) (fun x => |X x|^n) (fun y => |Y y|^n)

/-- Independent centered variables, multiplied by arbitrary jointly distributed weights
on an independent probability space, obey the even-moment sum estimate. -/
theorem lpNorm_independent_weighted_sum_even {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {X : J → Ω → ℝ} {Y : J → Ξ → ℝ}
    (hX : iIndepFun X μ) (hM : ∀ j, Measurable (X j))
    (h0 : ∀ j, ∫ ω, X j ω ∂μ = 0) (m : ℕ) (hm : 0 < m)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hLpX : ∀ j, MemLp (X j) (↑(2*m) : ℝ≥0∞) μ)
    (hLpY : ∀ j, MemLp (Y j) (↑(2*m) : ℝ≥0∞) ν)
    (hboundX : ∀ j, lpNorm (X j) (↑(2*m) : ℝ≥0∞) μ ≤ B)
    (hboundY : ∀ j, lpNorm (Y j) (↑(2*m) : ℝ≥0∞) ν ≤ C) :
    lpNorm (fun z : Ω×Ξ => ∑ j, X j z.1 * Y j z.2) (↑(2*m) : ℝ≥0∞) (μ.prod ν) ≤
      (m : ℝ) * Real.sqrt (Fintype.card J : ℝ) * (B*C) := by
  classical
  have hn : 0<2*m := by omega
  refine lpNorm_sum_even_of_singleton_cancellation m hm (B*C) (mul_nonneg hB hC)
    (fun j => (memLp_lpNorm_mul_prod hn (hLpX j) (hLpY j)).1)
    (fun j => ?_) (fun f hf => ?_)
  · rw [(memLp_lpNorm_mul_prod hn (hLpX j) (hLpY j)).2]
    exact mul_le_mul (hboundX j) (hboundY j) lpNorm_nonneg hB
  · simp_rw [Finset.prod_mul_distrib]
    rw [integral_prod_mul (μ:=μ) (ν:=ν) (fun x => ∏ i, X (f i) x) (fun y => ∏ i, Y (f i) y),
      integral_independent_prod_eq_zero hX hM h0 f hf, zero_mul]


/-- Summing over independent color classes bounds the normalized weighted sum
by the square root of the number of classes divided by the number of variables. -/
theorem lpNorm_colored_weighted_average_even {K Ξ : Type*} [Fintype K]
    [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    [DecidableEq K] {X : J → Ω → ℝ} {Y : J → Ξ → ℝ}
    (color : J → K)
    (hInd : ∀ c : K, iIndepFun (fun j : {j // color j = c} => X j.val) μ)
    (hM : ∀ j, Measurable (X j))
    (h0 : ∀ j, ∫ ω, X j ω ∂μ = 0) (m : ℕ) (hm : 0 < m)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hLpX : ∀ j, MemLp (X j) (↑(2*m) : ℝ≥0∞) μ)
    (hLpY : ∀ j, MemLp (Y j) (↑(2*m) : ℝ≥0∞) ν)
    (hboundX : ∀ j, lpNorm (X j) (↑(2*m) : ℝ≥0∞) μ ≤ B)
    (hboundY : ∀ j, lpNorm (Y j) (↑(2*m) : ℝ≥0∞) ν ≤ C)
    (hJ : 0<Fintype.card J) :
    lpNorm (fun z : Ω×Ξ => (Fintype.card J : ℝ)⁻¹ * ∑ j, X j z.1 * Y j z.2)
      (↑(2*m) : ℝ≥0∞) (μ.prod ν) ≤
      (m : ℝ) * Real.sqrt ((Fintype.card K : ℝ)/(Fintype.card J : ℝ)) * (B*C) := by
  classical
  let Jc (c : K) := {j : J // color j = c}
  let V (c : K) (z : Ω×Ξ) := ∑ j : Jc c, X j.val z.1 * Y j.val z.2
  have hn : 0<2*m := by omega
  have hmem (c : K) : MemLp (V c) (↑(2*m) : ℝ≥0∞) (μ.prod ν) :=
    memLp_finsetSum _ (fun j _ => (memLp_lpNorm_mul_prod hn (hLpX j.val) (hLpY j.val)).1)
  have hV (c : K) : lpNorm (V c) (↑(2*m) : ℝ≥0∞) (μ.prod ν) ≤
      (m:ℝ) * Real.sqrt (Fintype.card (Jc c):ℝ) * (B*C) :=
    lpNorm_independent_weighted_sum_even (hInd c) (fun j => hM j.val) (fun j => h0 j.val)
      m hm hB hC (fun j => hLpX j.val) (fun j => hLpY j.val)
      (fun j => hboundX j.val) (fun j => hboundY j.val)
  have hsum (z : Ω×Ξ) : ∑ c, V c z = ∑ j, X j z.1 * Y j z.2 := by
    exact Fintype.sum_fiberwise color (fun j => X j z.1 * Y j z.2)
  have hcard : ∑ c, Fintype.card (Jc c) = Fintype.card J := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv color)
  have hsqrt : ∑ c, Real.sqrt (Fintype.card (Jc c):ℝ) ≤
      Real.sqrt (Fintype.card K:ℝ) * Real.sqrt (Fintype.card J:ℝ) := by
    have h := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset K)
      (f:=fun _ => (1:ℝ)) (g:=fun c => (Fintype.card (Jc c):ℝ))
      (fun _ => by positivity) (fun _ => by positivity)
    simp only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    exact h.trans_eq (by congr 2; exact_mod_cast hcard)
  have hJr : 0<(Fintype.card J:ℝ) := by exact_mod_cast hJ
  simp_rw [← hsum]
  rw [show (fun z : Ω×Ξ => (Fintype.card J:ℝ)⁻¹ * ∑ c, V c z) =
    (Fintype.card J:ℝ)⁻¹ • (∑ c, V c) by funext z; simp [Finset.sum_apply, smul_eq_mul],
    lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (Fintype.card J:ℝ)⁻¹ * ∑ c, lpNorm (V c) (↑(2*m) : ℝ≥0∞) (μ.prod ν) :=
      mul_le_mul_of_nonneg_left (lpNorm_sum_le (fun c _ => hmem c) (by exact_mod_cast (show 1≤2*m by omega))) (by positivity)
    _ ≤ (Fintype.card J:ℝ)⁻¹ * ∑ c, (m:ℝ) * Real.sqrt (Fintype.card (Jc c):ℝ) * (B*C) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hV c) (by positivity)
    _ = (Fintype.card J:ℝ)⁻¹ * ((m:ℝ) * (∑ c, Real.sqrt (Fintype.card (Jc c):ℝ)) * (B*C)) := by
      congr 1
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (Fintype.card J:ℝ)⁻¹ * ((m:ℝ) * (Real.sqrt (Fintype.card K:ℝ)*Real.sqrt (Fintype.card J:ℝ)) * (B*C)) := by gcongr
    _ = _ := by
      rw [Real.sqrt_div (by positivity)]
      have hs : 0 < Real.sqrt (Fintype.card J:ℝ) := Real.sqrt_pos.2 hJr
      have he := Real.sq_sqrt hJr.le
      field_simp
      rw [he]
      ring

end OrientedLines
