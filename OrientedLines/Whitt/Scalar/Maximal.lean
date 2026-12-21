-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/Scalar/Maximal.lean.
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Doob's square-integrable maximal estimate on deterministic grids

We first prove the estimate on a finite set by adding the observation
times in increasing order. Using Fatou's lemma, we then construct one
integrable bound for the squared values on a countable family of grids.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace OrientedLines.Whitt.Scalar

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {M : ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

private lemma integral_mul_norm_le (hM : Martingale M F P) (h2 : ∀ s, MemLp (M s) 2 P)
    {a : ℝ≥0} (ha : a ≤ T) {D : Ω → ℝ} (hd : StronglyMeasurable[F a] D)
    (hd2 : MemLp D 2 P) (h0 : 0 ≤ D) :
    (∫ ω, D ω * ‖M a ω‖ ∂P) ≤ ∫ ω, D ω * ‖M T ω‖ ∂P := by
  have hmul := hd2.integrable_mul (h2 T).norm
  change _ ≤ ∫ ω, (D * (fun z => ‖M T z‖)) ω ∂P
  rw [← integral_condExp (F.le a) (f := D * (fun ω => ‖M T ω‖))]
  refine integral_mono_ae (hd2.integrable_mul (h2 a).norm) integrable_condExp ?_
  filter_upwards [norm_condExp_le (μ := P) (m := F a) (M T), hM.condExp_ae_eq ha,
      condExp_mul_of_stronglyMeasurable_left hd hmul ((hM.integrable T).norm)] with ω hn he hm
  rw [hm, Pi.mul_apply]
  rw [he] at hn
  exact mul_le_mul_of_nonneg_left hn (h0 ω)

private lemma finite_grid_maximal (hM : Martingale M F P) (h2 : ∀ s, MemLp (M s) 2 P)
    (s : Finset ℝ≥0) (hs : ∀ t ∈ s, t ≤ T) :
    ∃ Y : Ω → ℝ, MemLp Y 2 P ∧ (∀ u, (∀ t ∈ s, t ≤ u) → StronglyMeasurable[F u] Y) ∧
      (∀ t ∈ s, ∀ ω, ‖M t ω‖ ≤ Y ω) ∧
      (∫ ω, Y ω ^ 2 ∂P) ≤ 2 * ∫ ω, Y ω * ‖M T ω‖ ∂P := by
  induction s using Finset.induction_on_max with
  | empty =>
    refine ⟨0, MemLp.zero, fun _ _ => stronglyMeasurable_zero, ?_, ?_⟩ <;> simp
  | insert a s ha ih =>
    have haT := hs a (Finset.mem_insert_self _ _)
    obtain ⟨Y, hy, hmeas, hle, hbound⟩ := ih (fun t ht => hs t (Finset.mem_insert_of_mem ht))
    let Z := Y ⊔ (fun ω => ‖M a ω‖)
    have hz : MemLp Z 2 P := hy.sup (h2 a).norm
    have hZ (u) (hu : ∀ t ∈ insert a s, t ≤ u) : StronglyMeasurable[F u] Z := by
      let _ := F u
      have hm : StronglyMeasurable[F a] (fun ω => ‖M a ω‖) := by
        let _ := F a
        exact (hM.stronglyMeasurable a).norm
      exact (hmeas u (fun t ht => hu t (Finset.mem_insert_of_mem ht))).sup
        (hm.mono (F.mono (hu a (Finset.mem_insert_self _ _))))
    refine ⟨Z, hz, hZ, ?_, ?_⟩
    · intro t ht ω
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact le_max_right _ _
      · exact (hle t ht ω).trans (le_max_left _ _)
    let D := Z - Y
    have hd2 : MemLp D 2 P := hz.sub hy
    have hD : StronglyMeasurable[F a] D := by
      let _ := F a
      have hY := hmeas a fun t ht => (ha t ht).le
      exact (hY.sup (hM.stronglyMeasurable a).norm).sub hY
    have h0 : 0 ≤ D := fun ω => sub_nonneg.mpr (le_max_left _ _)
    have hstep := integral_mul_norm_le hM h2 haT hD hd2 h0
    have hsum : (∫ ω, Z ω * ‖M T ω‖ ∂P) = (∫ ω, D ω * ‖M T ω‖ ∂P) +
        ∫ ω, Y ω * ‖M T ω‖ ∂P := by
      have hi : Integrable (fun ω => D ω * ‖M T ω‖) P := hd2.integrable_mul (h2 T).norm
      have hj : Integrable (fun ω => Y ω * ‖M T ω‖) P := hy.integrable_mul (h2 T).norm
      rw [← integral_add hi hj]
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by simp [D, sub_mul]
    calc
      _ ≤ ∫ ω, Y ω ^ 2 + 2 * (D ω * ‖M a ω‖) ∂P := by
        apply integral_mono hz.integrable_sq
          (hy.integrable_sq.add ((hd2.integrable_mul (h2 a).norm).const_mul 2))
        intro ω
        change (max (Y ω) ‖M a ω‖) ^ 2 ≤ Y ω ^ 2 +
          2 * ((max (Y ω) ‖M a ω‖ - Y ω) * ‖M a ω‖)
        rcases le_total (Y ω) ‖M a ω‖ with h | h
        · rw [max_eq_right h]
          nlinarith only [sq_nonneg (‖M a ω‖ - Y ω)]
        · rw [max_eq_left h, sub_self, zero_mul, mul_zero, add_zero]
      _ ≤ _ := by
        have hi : Integrable (fun ω => D ω * ‖M a ω‖) P := hd2.integrable_mul (h2 a).norm
        rw [integral_add hy.integrable_sq (hi.const_mul 2), integral_const_mul, hsum]
        linarith only [hbound, hstep]

/-- On any countable family of finite grids in `[0,T]`, the squared values
of a square-integrable martingale have a common integrable upper bound. -/
theorem exists_integrable_grid_bound_le (hM : Martingale M F P) (h2 : ∀ s, MemLp (M s) 2 P)
    (t : ℕ → ℕ → ℝ≥0) (ht : ∀ k, Monotone (t k)) (hT : ∀ k, t k k ≤ T) :
    ∃ S : Ω → ℝ, Integrable S P ∧ (∫ ω,S ω ∂P) ≤ 4 * ∫ ω,M T ω ^ 2 ∂P ∧
      ∀ᵐ ω ∂P, ∀ k i, i ≤ k → M (t k i) ω ^ 2 ≤ S ω := by
  let s (n : ℕ) := (Finset.range (n + 1)).biUnion
    (fun k => (Finset.range (k + 1)).image (t k))
  have hs (n : ℕ) (u : ℝ≥0) (hu : u ∈ s n) : u ≤ T := by
    obtain ⟨k, _, h⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact (ht k (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans (hT k)
  choose Y hY2 hYm hYle hYi using fun n => finite_grid_maximal hM h2 (s n) (hs n)
  have hmax (n : ℕ) : (∫ ω, Y n ω ^ 2 ∂P) ≤ 4 * ∫ ω, M T ω ^ 2 ∂P := by
    have hi : Integrable (fun ω => Y n ω * ‖M T ω‖) P :=
      (hY2 n).integrable_mul (h2 T).norm
    have h : (∫ ω, 4 * (Y n ω * ‖M T ω‖) ∂P) ≤
        ∫ ω, Y n ω ^ 2 + 4 * M T ω ^ 2 ∂P := by
      apply integral_mono (hi.const_mul 4)
        ((hY2 n).integrable_sq.add ((h2 T).integrable_sq.const_mul 4))
      intro ω
      simp only [Pi.add_apply]
      have he : ‖M T ω‖ ^ 2 = M T ω ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      nlinarith only [sq_nonneg (Y n ω - 2 * ‖M T ω‖), he]
    rw [integral_add (hY2 n).integrable_sq ((h2 T).integrable_sq.const_mul 4),
      integral_const_mul, integral_const_mul] at h
    linarith only [h, hYi n]
  let Z (n : ℕ) (ω : Ω) := ENNReal.ofReal (Y n ω ^ 2)
  let U (ω : Ω) := liminf (fun n => Z n ω) atTop
  have hZ (n) : Measurable (Z n) :=
    (((hYm n T (hs n)).mono (F.le T)).measurable.pow_const _).ennreal_ofReal
  have hU : Measurable U := Measurable.liminf hZ
  have hbound : (∫⁻ ω, U ω ∂P) ≤ ENNReal.ofReal (4 * ∫ ω, M T ω ^ 2 ∂P) := by
    refine (lintegral_liminf_le (u := atTop) hZ).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    unfold Z
    rw [← ofReal_integral_eq_lintegral_ofReal (hY2 n).integrable_sq
      (ae_of_all _ fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hmax n)
  have hfin : (∫⁻ ω,U ω ∂P) ≠ ⊤ := (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨fun ω => (U ω).toReal, integrable_toReal_of_lintegral_ne_top hU.aemeasurable hfin, ?_, ?_⟩
  · rw [integral_toReal hU.aemeasurable (ae_lt_top hU hfin)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)))
  · filter_upwards [ae_lt_top hU hfin] with ω hω
    intro k i hi
    rw [← ENNReal.toReal_ofReal (sq_nonneg (M (t k i) ω))]
    apply ENNReal.toReal_mono hω.ne
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have hmem : t k i ∈ s n := Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hn),
        Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩⟩
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs (M (t k i) ω), ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (hYle n _ hmem ω) 2

/-- On any countable family of finite grids in `[0,T]`, the squared values
of a square-integrable martingale have a common integrable upper bound. -/
theorem exists_integrable_grid_bound (hM : Martingale M F P) (h2 : ∀ s, MemLp (M s) 2 P)
    (t : ℕ → ℕ → ℝ≥0) (ht : ∀ k, Monotone (t k)) (hT : ∀ k, t k k ≤ T) :
    ∃ S : Ω → ℝ, Integrable S P ∧ ∀ᵐ ω ∂P, ∀ k i, i ≤ k → M (t k i) ω ^ 2 ≤ S ω := by
  obtain ⟨S,hS,_,h⟩ := exists_integrable_grid_bound_le hM h2 t ht hT
  exact ⟨S,hS,h⟩


/-- The eighth-power maximal estimate, obtained by conditional Jensen and the
square-integrable maximal inequality for the fourth-power terminal value. -/
theorem exists_integrable_grid_bound_pow_eight (hM : Martingale M F P) (h8 : MemLp (M T) 8 P)
    (t : ℕ→ℕ→ℝ≥0) (ht : ∀ k,Monotone (t k)) (hT : ∀ k,t k k≤T) :
    ∃ S : Ω→ℝ, Integrable S P ∧ (∫ ω,S ω ∂P)≤4*∫ ω,(M T ω)^8 ∂P ∧
      ∀ᵐ ω ∂P,∀ k i,i≤k→(M (t k i) ω)^8≤S ω := by
  let f : Ω→ℝ := fun ω=>(M T ω)^4
  have hf : MemLp f 2 P := by
    apply (memLp_two_iff_integrable_sq (((hM.stronglyMeasurable T).mono (F.le T)).pow 4).aestronglyMeasurable).2
    have hi := h8.integrable_norm_pow (by decide : (8:ℕ)≠0)
    convert hi using 1
    funext ω
    simp [Real.norm_eq_abs,show |M T ω|^8=(M T ω)^8 by rw [show (8:ℕ)=2*4 by norm_num,pow_mul,pow_mul,sq_abs]]
    ring
  let N := fun s : ℝ≥0=>P[f|F s]
  have hN : Martingale N F P := martingale_condExp f F P
  obtain ⟨S,hSi,hS,hbound⟩ := exists_integrable_grid_bound_le hN (fun s=>hf.condExp (by norm_num)) t ht hT
  have he : N T=ᵐ[P] f := Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (F.le T) ((hM.stronglyMeasurable T).pow _) (hf.integrable (by norm_num)))
  have hint : (∫ ω,N T ω^2 ∂P)=∫ ω,(M T ω)^8 ∂P := by
    apply integral_congr_ae
    filter_upwards [he] with ω hω
    rw [hω]; simp [f,←pow_mul]
  rw [hint] at hS
  refine ⟨S,hSi,hS,?_⟩
  have hj (k i : ℕ) (hi : i≤k) : ∀ᵐ ω ∂P,(M (t k i) ω)^8≤(N (t k i) ω)^2 := by
    have htT := (ht k hi).trans (hT k)
    have hf4 : Integrable (fun ω=>‖M T ω‖^(4:ℝ)) P := by
      simpa only [Real.rpow_natCast,Real.norm_eq_abs,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,
        show ∀ x : ℝ, |x|^4=x^4 by intro x; rw [show (4:ℕ)=2*2 by norm_num,pow_mul,pow_mul,sq_abs]]
        using hf.integrable (by norm_num)
    have hJ := Integrable.norm_condExp_rpow_le (m:=F (t k i)) (by norm_num : (1:ℝ)≤4) hf4
    filter_upwards [hJ,hM.condExp_ae_eq htT] with ω h1 h2
    rw [h2] at h1
    have habs (x : ℝ) : ‖x‖^4=x^4 := by rw [Real.norm_eq_abs,show (4:ℕ)=2*2 by norm_num,pow_mul,pow_mul,sq_abs]
    have h1' : (M (t k i) ω)^4≤N (t k i) ω := by
      change _≤P[f|F (t k i)] ω
      simpa only [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,habs,f] using h1
    calc
      _ = ((M (t k i) ω)^4)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1' 2
  have hja : ∀ᵐ ω ∂P, ∀ k i, i≤k→(M (t k i) ω)^8≤(N (t k i) ω)^2 := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro i
    by_cases hi : i≤k
    · exact (hj k i hi).mono fun _ h _=>h
    · exact Eventually.of_forall fun _ h=>False.elim (hi h)
  filter_upwards [hja,hbound] with ω h₁ h₂
  exact fun k i hi=>(h₁ k i hi).trans (h₂ k i hi)

end OrientedLines.Whitt.Scalar
