module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import OrientedLines.Analysis.DyadicSums

/-!
# A dyadic maximal bound from eighth moments of increments

The thresholds decay through the levels of the dyadic tree. On the
intersection of the block bounds, every prefix is small. A union bound
then sums a geometric series.
-/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal
namespace OrientedLines.Analysis

private def dyadicBlockGood (S : ℕ → ℝ) (a d : ℕ) (ε : ℝ) : Prop :=
  ∀ j ≤ d, ∀ i < 2^j,
    |S (a + (i+1) * 2^(d-j)) - S (a + i * 2^(d-j))| <
      ε / 8 * (7 / 8 : ℝ)^j

private theorem dyadicBlockGood_prefix (S : ℕ → ℝ) (a d : ℕ) {ε : ℝ}
    (hε : 0 < ε) (h : dyadicBlockGood S a d ε) (k : ℕ) (hk : k ≤ 2^d) :
    |S (a+k) - S a| < ε := by
  induction d generalizing a ε k with
  | zero =>
    simp only [pow_zero] at hk
    have h' := h 0 (by omega) 0 (by norm_num)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simpa using hε
    · norm_num at h'
      exact h'.trans (by linarith)
  | succ d ih =>
    let b : ℕ := 2^d
    let δ : ℝ := ε * (7 / 8)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hdist (j : ℕ) (hj : j ≤ d) :
        2^(j+1) = 2^j * 2 ∧ 2^(d+1-(j+1)) = 2^(d-j) ∧
        2^j * 2^(d-j) = b := by
      refine ⟨pow_succ _ _, by congr 1; omega, ?_⟩
      rw [← pow_add, Nat.add_sub_of_le hj]
    have hδj (j : ℕ) : δ / 8 * (7 / 8 : ℝ)^j = ε / 8 * (7 / 8 : ℝ)^(j+1) := by
      rw [pow_succ]
      dsimp [δ]
      ring
    have hL : dyadicBlockGood S a d δ := by
      intro j hj i hi
      obtain ⟨ht, hu, _⟩ := hdist j hj
      have hi' : i < 2^(j+1) := by rw [ht]; omega
      have h' := h (j+1) (by omega : j+1 ≤ d+1) i hi'
      have hh := h'
      rw [hu] at hh
      change _ < δ / 8 * (7 / 8 : ℝ)^j
      rw [hδj]
      exact hh
    have hR : dyadicBlockGood S (a+b) d δ := by
      intro j hj i hi
      obtain ⟨ht, hu, hb⟩ := hdist j hj
      have hi' : i + 2^j < 2^(j+1) := by rw [ht]; omega
      have h' := h (j+1) (by omega : j+1 ≤ d+1) (i+2^j) hi'
      rw [hu] at h'
      have h₁ : a + (i + 2^j + 1) * 2^(d-j) = a+b+(i+1)*2^(d-j) := by
        rw [← hb]
        ring
      have h₂ : a + (i + 2^j) * 2^(d-j) = a+b+i*2^(d-j) := by
        rw [← hb]
        ring
      rw [h₁, h₂] at h'
      change _ < δ / 8 * (7 / 8 : ℝ)^j
      rw [hδj]
      exact h'
    by_cases hkb : k ≤ b
    · exact (ih a hδ hL k hkb).trans (by dsimp [δ]; linarith)
    · have hb' : b < k := lt_of_not_ge hkb
      have hk' : k-b ≤ b := by rw [pow_succ] at hk; dsimp [b] at *; omega
      have h₁ := ih (a+b) hδ hR (k-b) hk'
      have he : a+b+(k-b) = a+k := by omega
      rw [he] at h₁
      have h₂ := h 1 (by omega : 1 ≤ d+1) 0 (by norm_num)
      have hb'' : 2^(d+1-1) = b := rfl
      simp only [hb'', zero_add, one_mul, zero_mul, add_zero, pow_one] at h₂
      exact (abs_sub_le (S (a+k)) (S (a+b)) (S a)).trans_lt (by
        dsimp [δ] at h₁
        linarith only [h₁, h₂, hε])

/-- A maximal inequality at an eighth-moment exponent. The same sharp dyadic
order is retained when passing from fixed-length blocks to arbitrary prefixes. -/
theorem measure_max_dyadic_eight_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : ℕ → Ω → ℝ) (d : ℕ) {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε)
    (hi : ∀ j ≤ d, ∀ i < 2^j,
      Integrable (fun ω => (S ((i+1) * 2^(d-j)) ω - S (i * 2^(d-j)) ω)^8) μ)
    (hM : ∀ j ≤ d, ∀ i < 2^j,
      (∫ ω, (S ((i+1)*2^(d-j)) ω - S (i*2^(d-j)) ω)^8 ∂μ) ≤
        A * ((2 : ℝ)^(d-j))^4) :
    μ {ω | ∃ n ≤ 2^d, ε ≤ |S n ω - S 0 ω|} ≤
      ENNReal.ofReal (2 * 8^8 * A * ((2 : ℝ)^d)^4 / ε^8) := by
  let E (j i : ℕ) : Set Ω :=
    {ω | ε / 8 * (7 / 8 : ℝ)^j ≤ |S ((i+1)*2^(d-j)) ω - S (i*2^(d-j)) ω|}
  have hsubset : {ω | ∃ n ≤ 2^d, ε ≤ |S n ω - S 0 ω|} ⊆
      ⋃ j ∈ Finset.range (d+1), ⋃ i ∈ Finset.range (2^j), E j i := by
    intro ω h
    obtain ⟨n, hn, hω⟩ := h
    by_contra hbad
    have good : dyadicBlockGood (fun k => S k ω) 0 d ε := by
      intro j hj i hii
      apply lt_of_not_ge
      intro hh
      exact hbad (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨Finset.mem_range.2 (by omega),
        Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨Finset.mem_range.2 hii, by simpa only [E, mem_ofPred_eq, zero_add] using hh⟩⟩⟩⟩)
    have hP := dyadicBlockGood_prefix (fun k => S k ω) 0 d hε good n hn
    exact (not_lt_of_ge hω) (by simpa only [zero_add] using hP)
  let B : ℝ := 8^8 * A * ((2 : ℝ)^d)^4 / ε^8
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpow : (1 / 4 : ℝ) ≤ (7 / 8 : ℝ)^8 := by norm_num
  have hterm (j : ℕ) (hj : j ≤ d) (i : ℕ) (hii : i < 2^j) :
      μ (E j i) ≤ ENNReal.ofReal (B / (4 : ℝ)^j) := by
    let X ω := S ((i+1)*2^(d-j)) ω - S (i*2^(d-j)) ω
    let δ := ε / 8 * (7 / 8 : ℝ)^j
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hi' : Integrable (fun ω => X ω ^ 8 / δ^8) μ := (hi j hj i hii).div_const _
    have hμ : μ (E j i) ≤ ENNReal.ofReal ((∫ ω, X ω ^ 8 ∂μ) / δ^8) := by
      rw [← integral_div]
      apply hi'.measure_le_integral (Eventually.of_forall fun ω => by positivity)
      intro ω hω
      change δ ≤ |X ω| at hω
      rw [le_div_iff₀ (pow_pos hδ _), one_mul,
        ← show |X ω|^8 = X ω ^ 8 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
      exact pow_le_pow_left₀ hδ.le hω _
    refine hμ.trans (ENNReal.ofReal_le_ofReal ?_)
    refine (div_le_div_of_nonneg_right (hM j hj i hii) (pow_nonneg hδ.le _)).trans ?_
    have hden : (ε / 8)^8 * (1 / 4 : ℝ)^j ≤ δ^8 := by
      dsimp only [δ]
      rw [mul_pow, ← pow_mul, mul_comm j 8, pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hpow _) (by positivity)
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq ?_
    have h₂ : (2 : ℝ) ^ (d-j) * 2^j = 2^d := by rw [← pow_add, Nat.sub_add_cancel hj]
    have h₄ : (4 : ℝ)^j = ((2 : ℝ)^j)^2 := by rw [show (4 : ℝ) = 2^2 by norm_num,
      ← pow_mul, mul_comm, pow_mul]
    dsimp only [B]
    rw [h₄, div_pow, one_div, inv_pow]
    field_simp [hε.ne']
    rw [← h₂, h₄]
    ring
  have hsum (j : ℕ) (hj : j ∈ Finset.range (d+1)) :
      μ (⋃ i ∈ Finset.range (2^j), E j i) ≤ ENNReal.ofReal (B * (1 / 2 : ℝ)^j) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range (2^j), ENNReal.ofReal (B / (4 : ℝ)^j) :=
        Finset.sum_le_sum fun i hii => hterm j (by have := Finset.mem_range.1 hj; omega) i (Finset.mem_range.1 hii)
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        congr 1
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [div_pow, one_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        field_simp
  refine (measure_mono hsubset).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hsum).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  have hsum' : (∑ j ∈ Finset.range (d+1), (1/2 : ℝ)^j) ≤ 2 := by
    exact (sum_geometric_le (x := (1/2 : ℝ)) (by norm_num) (by norm_num) (d+1)).trans_eq (by norm_num)
  have h := mul_le_mul_of_nonneg_left hsum' hB
  exact h.trans_eq (by dsimp only [B]; ring)

end OrientedLines.Analysis
