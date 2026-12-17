-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/Polygon.lean.
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

Adapted from facebookresearch/atlas-lean, commit
5faf17acdf1a0302c05c508b386ff2b86804bebd,
MathlibExt/Probability/Donsker.lean and
MathlibExt/Probability/Martingale/MartingaleTightness.lean.
See THIRD_PARTY_NOTICES.md for the upstream notice and licence.
-/
module

public import OrientedLines.Whitt.ContinuousTightness
public import OrientedLines.Whitt.Aldous

/-! # Tightness of interpolated martingale arrays
For each row of length `r n`, we linearly interpolate the partial sums
at times `k / r n`. We allow arbitrary deterministic lengths tending
to infinity. See Jacod and Shiryaev (2003), Theorems VI.4.5 and VI.4.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal
namespace OrientedLines.Whitt
noncomputable section
variable {Ω : Type*}

/-- **Clamping to the unit interval.** For a real number $x$, its clamp to $[0,1]$ is
$\min(\max(x, 0), 1)$. -/
noncomputable def donskerClamp (x : ℝ) : ℝ :=
  min (max x 0) 1

/-- **Polygonal interpolation weight.** For natural numbers $n$ and $i$ and $t \in [0,1]$, the
weight is $w_{n,i}(t) = \min(\max(nt - i, 0), 1)$, the clamp of $nt - i$ to $[0,1]$. -/
noncomputable def donskerWeight (n i : ℕ) (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  donskerClamp ((n : ℝ) * t.val - (i : ℝ))

/-- **Polygonal interpolation weight as a continuous function.** For natural numbers $n$ and $i$,
this is the function $t \mapsto \min(\max(nt - i, 0), 1)$ on $[0,1]$, regarded as an element of
the space $C([0,1], \mathbb{R})$ of continuous real functions on $[0,1]$. -/
noncomputable def donskerWeightCM (n i : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun := donskerWeight n i
  continuous_toFun := by
    unfold donskerWeight donskerClamp
    have h_val : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (t.val : ℝ)) :=
      continuous_subtype_val
    have h_lin : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (n : ℝ) * t.val - (i : ℝ)) := by
      fun_prop
    have h_clamp : Continuous (fun x : ℝ => min (max x 0) 1) := by
      fun_prop
    exact h_clamp.comp h_lin

private lemma donskerWeight_eq_one_of_lt_floor (n i : ℕ) (t : Set.Icc (0 : ℝ) 1)
    (hi : i < Nat.floor ((n : ℝ) * t.1)) : donskerWeight n i t = 1 := by
  have ha0 : 0 ≤ (n : ℝ) * t.1 := mul_nonneg (Nat.cast_nonneg n) t.2.1
  have hi' : (i : ℝ) + 1 ≤ (n : ℝ) * t.1 := by
    calc
      (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) := by norm_num
      _ ≤ (Nat.floor ((n : ℝ) * t.1) : ℝ) := by exact_mod_cast hi
      _ ≤ (n : ℝ) * t.1 := Nat.floor_le ha0
  have hweight : 1 ≤ (n : ℝ) * t.1 - (i : ℝ) := by linarith
  simp [donskerWeight, donskerClamp, max_eq_left (le_trans zero_le_one hweight),
    min_eq_right hweight]

private lemma donskerWeight_floor (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    donskerWeight n (Nat.floor ((n : ℝ) * t.1)) t =
      (n : ℝ) * t.1 - Nat.floor ((n : ℝ) * t.1) := by
  have ha0 : 0 ≤ (n : ℝ) * t.1 := mul_nonneg (Nat.cast_nonneg n) t.2.1
  have hfrac0 := Nat.zero_le_self_sub_floor ha0
  have hfrac1 := (Nat.self_sub_floor_lt_one ((n : ℝ) * t.1)).le
  simp [donskerWeight, donskerClamp, max_eq_left hfrac0, min_eq_left hfrac1]

private lemma donskerWeight_eq_zero_of_floor_lt (n i : ℕ) (t : Set.Icc (0 : ℝ) 1)
    (hi : Nat.floor ((n : ℝ) * t.1) < i) : donskerWeight n i t = 0 := by
  have ha0 : 0 ≤ (n : ℝ) * t.1 := mul_nonneg (Nat.cast_nonneg n) t.2.1
  have hi' : (n : ℝ) * t.1 < (i : ℝ) := (Nat.floor_lt ha0).mp hi
  have hweight : (n : ℝ) * t.1 - (i : ℝ) ≤ 0 := by linarith
  simp [donskerWeight, donskerClamp, max_eq_right hweight]

private lemma donsker_weighted_sum_eq {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω)
    (t : Set.Icc (0 : ℝ) 1) :
    (∑ i ∈ Finset.range n, X i ω * donskerWeight n i t) =
      (∑ i ∈ Finset.range (Nat.floor ((n : ℝ) * t.1)), X i ω) +
        if Nat.floor ((n : ℝ) * t.1) < n then
          X (Nat.floor ((n : ℝ) * t.1)) ω *
            ((n : ℝ) * t.1 - Nat.floor ((n : ℝ) * t.1))
        else 0 := by
  let m := Nat.floor ((n : ℝ) * t.1)
  have ha_le : (n : ℝ) * t.1 ≤ (n : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n)
  have hm_le : m ≤ n := Nat.floor_le_of_le ha_le
  have hprefix : (∑ i ∈ Finset.range m, X i ω * donskerWeight n i t) =
      ∑ i ∈ Finset.range m, X i ω := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [donskerWeight_eq_one_of_lt_floor n i t (Finset.mem_range.mp hi)]
    simp
  by_cases hm_lt : m < n
  · have htail : (∑ i ∈ Finset.Ico (m + 1) n, X i ω * donskerWeight n i t) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [donskerWeight_eq_zero_of_floor_lt n i t]
      · simp
      · exact (Nat.succ_le_iff.mp (Finset.mem_Ico.mp hi).1)
    rw [← Finset.sum_range_add_sum_Ico (fun i => X i ω * donskerWeight n i t) hm_le,
      Finset.sum_eq_sum_Ico_succ_bot hm_lt, hprefix, donskerWeight_floor, htail]
    simp [m, hm_lt]
  · have hm_eq : m = n := le_antisymm hm_le (not_lt.mp hm_lt)
    change (∑ i ∈ Finset.range n, X i ω * donskerWeight n i t) =
      (∑ i ∈ Finset.range m, X i ω) +
        if m < n then X m ω * ((n : ℝ) * t.1 - m) else 0
    simp only [hm_lt, ↓reduceIte, add_zero]
    simpa [hm_eq] using hprefix

/-- Linear interpolation of the successive partial sums of one row. -/
def arrayPolygon (n : ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ∑ i ∈ Finset.range n, (ξ i ω) • donskerWeightCM n i

theorem arrayPolygon_apply (n : ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) (t : Set.Icc (0 : ℝ) 1) :
    arrayPolygon n ξ ω t = (∑ i ∈ Finset.range ⌊(n : ℝ) * t.1⌋₊, ξ i ω) +
      if ⌊(n : ℝ) * t.1⌋₊ < n then
        ξ ⌊(n : ℝ) * t.1⌋₊ ω * ((n : ℝ) * t.1 - ⌊(n : ℝ) * t.1⌋₊) else 0 := by
  rw [arrayPolygon, ContinuousMap.sum_apply]
  exact donsker_weighted_sum_eq n ξ ω t

/-- The polygon is a measurable `C([0,1])`-valued random variable. -/
theorem measurable_arrayPolygon [MeasurableSpace Ω] (n : ℕ) (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ i, Measurable (ξ i)) : Measurable (arrayPolygon n ξ) := by
  unfold arrayPolygon
  exact Finset.measurable_sum _ fun i _ => (hξ i).smul measurable_const

/-- The polygon starts at `0`. -/
theorem arrayPolygon_zero (n : ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    arrayPolygon n ξ ω ⟨0, le_rfl, zero_le_one⟩ = 0 := by
  rw [arrayPolygon_apply]
  simp

/-- The polygon and the step path differ by at most the largest increment of the row. -/
theorem abs_sum_sub_arrayPolygon_le (n : ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω)
    {c : ℝ} (hc : 0 ≤ c) (hξ : ∀ i < n, |ξ i ω| ≤ c) (t : Set.Icc (0 : ℝ) 1) :
    |(∑ i ∈ Finset.range ⌊(n : ℝ) * t.1⌋₊, ξ i ω) - arrayPolygon n ξ ω t| ≤ c := by
  rw [arrayPolygon_apply]
  split_ifs with h
  · have ha0 : 0 ≤ (n : ℝ) * t.1 := mul_nonneg (Nat.cast_nonneg n) t.2.1
    have hf0 := Nat.zero_le_self_sub_floor ha0
    have hf1 := (Nat.self_sub_floor_lt_one ((n : ℝ) * t.1)).le
    rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg hf0]
    calc |ξ _ ω| * _ ≤ c * 1 := mul_le_mul (hξ _ h) hf1 hf0 hc
      _ = c := mul_one c
  · simpa using hc

/-! ### Oscillation times of a discrete path -/

open scoped Classical in
/-- First index `j ∈ (a, n]` at which the path `s` is more than `ε` away from `s a`, or `n` if
there is none. -/
private def exitIndex (s : ℕ → ℝ) (n : ℕ) (ε : ℝ) (a : ℕ) : ℕ :=
  if h : ∃ j, a < j ∧ j ≤ n ∧ ε < |s j - s a| then Nat.find h else n

/-- The successive `ε`-oscillation times `0 = τ 0 ≤ τ 1 ≤ ⋯ ≤ n` of the path `s`. -/
private def oscTime (s : ℕ → ℝ) (n : ℕ) (ε : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => exitIndex s n ε (oscTime s n ε k)

private lemma exitIndex_le (s : ℕ → ℝ) (n : ℕ) (ε : ℝ) (a : ℕ) : exitIndex s n ε a ≤ n := by
  unfold exitIndex
  split_ifs with h
  · exact (Nat.find_spec h).2.1
  · exact le_rfl

private lemma lt_exitIndex (s : ℕ → ℝ) (n : ℕ) (ε : ℝ) {a : ℕ} (ha : a < n) :
    a < exitIndex s n ε a := by
  unfold exitIndex
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact ha

private lemma le_exitIndex (s : ℕ → ℝ) (n : ℕ) (ε : ℝ) {a : ℕ} (ha : a ≤ n) :
    a ≤ exitIndex s n ε a := by
  rcases ha.lt_or_eq with ha | rfl
  · exact (lt_exitIndex s n ε ha).le
  · unfold exitIndex
    split_ifs with h
    · exact (Nat.find_spec h).1.le
    · exact le_rfl

private lemma abs_sub_le_of_lt_exitIndex (s : ℕ → ℝ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {a j : ℕ}
    (haj : a ≤ j) (hj : j < exitIndex s n ε a) : |s j - s a| ≤ ε := by
  rcases haj.lt_or_eq with haj | rfl
  · by_contra hcon
    push Not at hcon
    unfold exitIndex at hj
    split_ifs at hj with h
    · exact absurd hj (not_lt.2 (Nat.find_min' h ⟨haj, hj.le.trans (Nat.find_spec h).2.1, hcon⟩))
    · exact h ⟨j, haj, hj.le, hcon⟩
  · simpa using hε

private lemma lt_abs_sub_of_exitIndex_lt (s : ℕ → ℝ) (n : ℕ) (ε : ℝ) (a : ℕ)
    (h : exitIndex s n ε a < n) : ε < |s (exitIndex s n ε a) - s a| := by
  unfold exitIndex at h ⊢
  split_ifs at h ⊢ with hex
  · exact (Nat.find_spec hex).2.2
  · exact absurd h (lt_irrefl n)

private lemma exitIndex_le_iff (s : ℕ → ℝ) (n : ℕ) (ε : ℝ) (a i : ℕ) :
    exitIndex s n ε a ≤ i ↔ n ≤ i ∨ ∃ j, a < j ∧ j ≤ i ∧ j ≤ n ∧ ε < |s j - s a| := by
  constructor
  · intro hle
    unfold exitIndex at hle
    split_ifs at hle with h
    · exact Or.inr ⟨Nat.find h, (Nat.find_spec h).1, hle, (Nat.find_spec h).2⟩
    · exact Or.inl hle
  · rintro (hn | ⟨j, haj, hji, hjn, hj⟩)
    · exact (exitIndex_le s n ε a).trans hn
    · unfold exitIndex
      split_ifs with h
      · exact (Nat.find_min' h ⟨haj, hjn, hj⟩).trans hji
      · exact absurd ⟨j, haj, hjn, hj⟩ h

/-- Within one oscillation block, including its right end, the path moves at most `2ε` when
all single steps are at most `ε`. -/
private lemma abs_sub_le_of_le_exitIndex (s : ℕ → ℝ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hjump : ∀ j < n, |s (j + 1) - s j| ≤ ε) {a j : ℕ} (haj : a ≤ j)
    (hj : j ≤ exitIndex s n ε a) : |s j - s a| ≤ 2 * ε := by
  rcases hj.lt_or_eq with hj | hj
  · linarith [abs_sub_le_of_lt_exitIndex s n hε haj hj]
  · rcases haj.lt_or_eq with haj' | rfl
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hj'n : j' < n := by have := exitIndex_le s n ε a; omega
      have h1 := hjump j' hj'n
      have h2 := abs_sub_le_of_lt_exitIndex s n hε (show a ≤ j' by omega) (by omega)
      calc |s (j' + 1) - s a| = |(s (j' + 1) - s j') + (s j' - s a)| := by ring_nf
        _ ≤ |s (j' + 1) - s j'| + |s j' - s a| := abs_add_le _ _
        _ ≤ 2 * ε := by linarith
    · simp; linarith

private lemma oscTime_le (s : ℕ → ℝ) (n : ℕ) (ε : ℝ) (k : ℕ) : oscTime s n ε k ≤ n := by
  cases k with
  | zero => exact Nat.zero_le n
  | succ k => exact exitIndex_le s n ε _

private lemma oscTime_succ (s : ℕ → ℝ) (n : ℕ) (ε : ℝ) (k : ℕ) :
    oscTime s n ε (k + 1) = exitIndex s n ε (oscTime s n ε k) := rfl

private lemma oscTime_le_succ (s : ℕ → ℝ) (n : ℕ) (ε : ℝ) (k : ℕ) :
    oscTime s n ε k ≤ oscTime s n ε (k + 1) :=
  le_exitIndex s n ε (oscTime_le s n ε k)

private lemma oscTime_mono (s : ℕ → ℝ) (n : ℕ) (ε : ℝ) : Monotone (oscTime s n ε) :=
  monotone_nat_of_le_succ (oscTime_le_succ s n ε)

/-- **Deterministic core of Aldous's criterion.** If the single steps of `s` are at most `ε`,
the first `q` oscillation times exhaust `[0, n]`, and every genuine oscillation block (one
ending before `n`) is longer than `L`, then `s` moves at most `5ε` over any index window of
length `L`. -/
private lemma abs_sub_le_of_oscTime (s : ℕ → ℝ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (L q : ℕ)
    (hjump : ∀ j < n, |s (j + 1) - s j| ≤ ε)
    (hgap : ∀ k < q, oscTime s n ε (k + 1) < n →
      oscTime s n ε k + L < oscTime s n ε (k + 1))
    (hq : oscTime s n ε q = n) {j j' : ℕ} (hjj' : j ≤ j') (hj'L : j' ≤ j + L) (hj'n : j' ≤ n) :
    |s j' - s j| ≤ 5 * ε := by
  set τ := oscTime s n ε with hτ
  rcases (show j ≤ n by omega).lt_or_eq with hjn | rfl
  swap
  · have : j' = j := by omega
    subst this; simp; linarith
  have hex : ∃ k, j < τ k := ⟨q, by omega⟩
  set k0 := Nat.find hex with hk0
  have hk0spec : j < τ k0 := Nat.find_spec hex
  have hk0pos : k0 ≠ 0 := by
    intro h
    rw [h] at hk0spec
    simp [τ, oscTime] at hk0spec
  obtain ⟨k, hk⟩ : ∃ k, k0 = k + 1 := ⟨k0 - 1, by omega⟩
  have hkj : τ k ≤ j := by
    by_contra h
    exact Nat.find_min hex (show k < k0 by omega) (not_le.1 h)
  have hjk1 : j < τ (k + 1) := hk ▸ hk0spec
  have hτkn : τ k ≤ n := oscTime_le s n ε k
  have h1 : |s j - s (τ k)| ≤ ε :=
    abs_sub_le_of_lt_exitIndex s n hε hkj (by rw [← oscTime_succ]; exact hjk1)
  by_cases hj'k : j' ≤ τ (k + 1)
  · have h2 := abs_sub_le_of_le_exitIndex s n hε hjump (hkj.trans hjj')
      (by rw [← oscTime_succ]; exact hj'k)
    calc |s j' - s j| = |(s j' - s (τ k)) - (s j - s (τ k))| := by ring_nf
      _ ≤ |s j' - s (τ k)| + |s j - s (τ k)| := abs_sub _ _
      _ ≤ 5 * ε := by linarith
  · push Not at hj'k
    have hk1n : τ (k + 1) < n := by omega
    have hk1q : k + 1 < q := by
      by_contra h
      have := oscTime_mono s n ε (show q ≤ k + 1 by omega)
      rw [← hτ, hq] at this
      omega
    have hj'k2 : j' ≤ τ (k + 1 + 1) := by
      rcases (oscTime_le s n ε (k + 1 + 1)).lt_or_eq with h | h
      · have := hgap (k + 1) hk1q h
        omega
      · rw [hτ, h]; exact hj'n
    have h2 := abs_sub_le_of_le_exitIndex s n hε hjump hj'k.le
      (by rw [← oscTime_succ]; exact hj'k2)
    have h3 := abs_sub_le_of_le_exitIndex s n hε hjump (oscTime_le_succ s n ε k) le_rfl
    calc |s j' - s j| = |(s j' - s (τ (k + 1))) + (s (τ (k + 1)) - s (τ k)) -
          (s j - s (τ k))| := by ring_nf
      _ ≤ |s j' - s (τ (k + 1))| + |s (τ (k + 1)) - s (τ k)| + |s j - s (τ k)| :=
          (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ 5 * ε := by linarith

/-- **Counting short blocks.** If the `q`-th oscillation time is still before `n` and
`2n ≤ q (L + 1)`, then at least half of the first `q` blocks have length at most `L`: the
blocks longer than `L` have total length below `n`. -/
private lemma le_two_mul_card_short (s : ℕ → ℝ) (n : ℕ) (ε : ℝ) (L q : ℕ)
    (hq : oscTime s n ε q < n) (hqL : 2 * n ≤ q * (L + 1)) :
    q ≤ 2 * ((Finset.range q).filter
      fun k => oscTime s n ε (k + 1) ≤ oscTime s n ε k + L).card := by
  set τ := oscTime s n ε
  set A := (Finset.range q).filter fun k => τ (k + 1) ≤ τ k + L
  set B := (Finset.range q).filter fun k => τ k + L < τ (k + 1)
  have hcard : A.card + B.card = q := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range q)
      (p := fun k => τ (k + 1) ≤ τ k + L)
    simp only [Finset.card_range, not_le] at this
    exact this
  have hsum : ∑ k ∈ Finset.range q, (τ (k + 1) - τ k) = τ q := by
    rw [Finset.sum_range_tsub (oscTime_mono s n ε)]
    simp [τ, oscTime]
  have hB : B.card * (L + 1) ≤ τ q := by
    rw [← hsum]
    calc B.card * (L + 1) = ∑ _k ∈ B, (L + 1) := by simp
      _ ≤ ∑ k ∈ B, (τ (k + 1) - τ k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have := (Finset.mem_filter.1 hk).2
          omega
      _ ≤ ∑ k ∈ Finset.range q, (τ (k + 1) - τ k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            Nat.zero_le _
  have h1 : 2 * (B.card * (L + 1)) < q * (L + 1) := by omega
  have h2 : 2 * B.card < q := by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul_right (L + 1) h
    rw [mul_assoc] at this
    omega
  omega

/-! ### Discrete stopping times -/

private lemma measurableSet_eq_of_natCast {m : MeasurableSpace Ω} {f : Filtration ℕ m}
    {σ : Ω → ℕ} (hσ : IsStoppingTime f (fun ω => (σ ω : WithTop ℕ))) (i : ℕ) :
    MeasurableSet[f i] {ω | σ ω = i} := by
  have := hσ.measurableSet_eq i
  simpa only [Nat.cast_withTop, WithTop.coe_eq_coe] using this

private lemma measurable_of_natCast {m : MeasurableSpace Ω} {f : Filtration ℕ m}
    {σ : Ω → ℕ} (hσ : IsStoppingTime f (fun ω => (σ ω : WithTop ℕ))) : Measurable[m] σ :=
  measurable_to_countable' fun i => f.le i _ (measurableSet_eq_of_natCast hσ i)

private lemma isStoppingTime_natCast_min {m : MeasurableSpace Ω} {f : Filtration ℕ m}
    {σ ρ : Ω → ℕ} (hσ : IsStoppingTime f (fun ω => (σ ω : WithTop ℕ)))
    (hρ : IsStoppingTime f (fun ω => (ρ ω : WithTop ℕ))) :
    IsStoppingTime f (fun ω => ((min (σ ω) (ρ ω) : ℕ) : WithTop ℕ)) := by
  rw [isStoppingTime_natCast_iff] at *
  intro i
  have : {ω | min (σ ω) (ρ ω) ≤ i} = {ω | σ ω ≤ i} ∪ {ω | ρ ω ≤ i} := by
    ext ω; simp
  rw [this]
  exact (hσ i).union (hρ i)

private lemma isStoppingTime_natCast_add_const {m : MeasurableSpace Ω} {f : Filtration ℕ m}
    {σ : Ω → ℕ} (hσ : IsStoppingTime f (fun ω => (σ ω : WithTop ℕ))) (L : ℕ) :
    IsStoppingTime f (fun ω => ((σ ω + L : ℕ) : WithTop ℕ)) := by
  rw [isStoppingTime_natCast_iff] at *
  intro i
  by_cases hL : L ≤ i
  · have : {ω | σ ω + L ≤ i} = {ω | σ ω ≤ i - L} := by ext ω; simp; omega
    rw [this]
    exact f.mono (Nat.sub_le i L) _ (hσ (i - L))
  · have : {ω | σ ω + L ≤ i} = ∅ := by ext ω; simp; omega
    rw [this]
    exact @MeasurableSet.empty _ (f i)

private lemma measurable_partialSum {m : MeasurableSpace Ω} {f : Filtration ℕ m}
    {x : ℕ → Ω → ℝ} (hx : ∀ i, Measurable[f (i + 1)] (x i)) {k i : ℕ} (hki : k ≤ i) :
    Measurable[f i] (fun ω => ∑ l ∈ Finset.range k, x l ω) := by
  refine Finset.measurable_sum _ fun l hl => ?_
  exact (hx l).mono (f.mono (by simp at hl; omega)) le_rfl

/-- The oscillation times of the partial-sum path of an adapted row are stopping times. -/
private lemma isStoppingTime_oscTime {m : MeasurableSpace Ω} {f : Filtration ℕ m}
    {x : ℕ → Ω → ℝ} (hx : ∀ i, Measurable[f (i + 1)] (x i)) (n : ℕ) (ε : ℝ) (k : ℕ) :
    IsStoppingTime f
      (fun ω => (oscTime (fun j => ∑ l ∈ Finset.range j, x l ω) n ε k : WithTop ℕ)) := by
  induction k with
  | zero =>
    rw [isStoppingTime_natCast_iff]
    intro i
    simp only [oscTime, Nat.zero_le, Set.ofPred_true]
    exact @MeasurableSet.univ _ (f i)
  | succ k ih =>
    rw [isStoppingTime_natCast_iff]
    intro i
    set S : ℕ → Ω → ℝ := fun j ω => ∑ l ∈ Finset.range j, x l ω with hS
    have hset : {ω | oscTime (fun j => S j ω) n ε (k + 1) ≤ i} =
        {_ω | n ≤ i} ∪ ⋃ a ∈ Finset.range (i + 1), ⋃ j ∈ Finset.range (i + 1),
          ({ω | oscTime (fun j => S j ω) n ε k = a} ∩ ({_ω | a < j ∧ j ≤ n} ∩
            (fun ω => |S j ω - S a ω|) ⁻¹' Set.Ioi ε)) := by
      ext ω
      simp only [oscTime_succ, exitIndex_le_iff, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi,
        exists_prop]
      constructor
      · rintro (h | ⟨j, haj, hji, hjn, hj⟩)
        · exact Or.inl h
        · exact Or.inr ⟨_, by omega, j, by omega, rfl, ⟨haj, hjn⟩, hj⟩
      · rintro (h | ⟨a, _, j, _, rfl, ⟨haj, hjn⟩, hj⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, haj, by omega, hjn, hj⟩
    rw [hset]
    refine (MeasurableSet.const _).union ?_
    refine Finset.measurableSet_biUnion _ fun a ha => Finset.measurableSet_biUnion _ fun j hj => ?_
    simp only [Finset.mem_range] at ha hj
    refine MeasurableSet.inter ?_ ((MeasurableSet.const _).inter ?_)
    · exact f.mono (show a ≤ i by omega) _ (measurableSet_eq_of_natCast ih a)
    · have hmeas : Measurable[f i] (fun ω => |S j ω - S a ω|) :=
        continuous_abs.measurable.comp ((measurable_partialSum hx (show j ≤ i by omega)).sub
          (measurable_partialSum hx (show a ≤ i by omega)))
      exact hmeas measurableSet_Ioi

/-- One short genuine oscillation block is an increment over a stopping-time window of length
`L`, so its probability is controlled by the row's Aldous bound. -/
private lemma measure_shortBlock_le {m : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Filtration ℕ m} {x : ℕ → Ω → ℝ} (hx : ∀ i, Measurable[f (i + 1)] (x i))
    (n : ℕ) (ε : ℝ) (L : ℕ) (η : ℝ≥0∞)
    (hA : ∀ σ ρ : Ω → ℕ, IsStoppingTime f (fun ω => (σ ω : WithTop ℕ)) →
      IsStoppingTime f (fun ω => (ρ ω : WithTop ℕ)) →
      (∀ ω, σ ω ≤ ρ ω ∧ ρ ω ≤ σ ω + L ∧ ρ ω ≤ n) →
      μ {ω | ε ≤ |∑ i ∈ Finset.range (ρ ω), x i ω - ∑ i ∈ Finset.range (σ ω), x i ω|} ≤ η)
    (k : ℕ) :
    μ {ω | oscTime (fun j => ∑ l ∈ Finset.range j, x l ω) n ε (k + 1) < n ∧
      oscTime (fun j => ∑ l ∈ Finset.range j, x l ω) n ε (k + 1) ≤
        oscTime (fun j => ∑ l ∈ Finset.range j, x l ω) n ε k + L} ≤ η := by
  set τ : ℕ → Ω → ℕ := fun k ω => oscTime (fun j => ∑ l ∈ Finset.range j, x l ω) n ε k
    with hτ
  have hst := isStoppingTime_oscTime hx n ε
  refine le_trans (measure_mono ?_) (hA (τ k) (fun ω => min (τ (k + 1) ω) (τ k ω + L))
    (hst k) (isStoppingTime_natCast_min (hst (k + 1)) (isStoppingTime_natCast_add_const
      (hst k) L)) fun ω => ⟨le_min (oscTime_le_succ _ n ε k) (Nat.le_add_right _ _),
        min_le_right _ _, (min_le_left _ _).trans (oscTime_le _ n ε _)⟩)
  intro ω ⟨hlt, hle⟩
  simp only [Set.mem_ofPred_eq]
  rw [min_eq_left hle]
  exact (lt_abs_sub_of_exitIndex_lt _ n ε _ hlt).le

/-- **The number of oscillations is controlled.** If `2n ≤ q (L + 1)` and every short genuine
block has probability at most `η`, the `q`-th oscillation time falls before `n` with
probability at most `2η` (Markov's inequality on the number of short blocks). -/
private lemma measure_oscTime_lt_le {m : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Filtration ℕ m} {x : ℕ → Ω → ℝ} (hx : ∀ i, Measurable[f (i + 1)] (x i))
    (n : ℕ) (ε : ℝ) (L q : ℕ) (hq : 0 < q) (hqL : 2 * n ≤ q * (L + 1)) (η : ℝ≥0∞)
    (hB : ∀ k, μ {ω | oscTime (fun j => ∑ l ∈ Finset.range j, x l ω) n ε (k + 1) < n ∧
      oscTime (fun j => ∑ l ∈ Finset.range j, x l ω) n ε (k + 1) ≤
        oscTime (fun j => ∑ l ∈ Finset.range j, x l ω) n ε k + L} ≤ η) :
    μ {ω | oscTime (fun j => ∑ l ∈ Finset.range j, x l ω) n ε q < n} ≤ 2 * η := by
  set τ : ℕ → Ω → ℕ := fun k ω => oscTime (fun j => ∑ l ∈ Finset.range j, x l ω) n ε k
    with hτ
  have hmeas : ∀ k, Measurable (τ k) := fun k =>
    measurable_of_natCast (isStoppingTime_oscTime hx n ε k)
  set B : ℕ → Set Ω := fun k => {ω | τ (k + 1) ω < n ∧ τ (k + 1) ω ≤ τ k ω + L} with hB_def
  have hBmeas : ∀ k, MeasurableSet (B k) := fun k =>
    (measurableSet_lt (hmeas (k + 1)) measurable_const).inter
      (measurableSet_le (hmeas (k + 1)) ((hmeas k).add_const L))
  set F : Ω → ℝ≥0∞ := fun ω => ∑ k ∈ Finset.range q, (B k).indicator 1 ω with hF
  have hFmeas : Measurable F :=
    Finset.measurable_sum _ fun k _ => measurable_const.indicator (hBmeas k)
  have hsub : {ω | τ q ω < n} ⊆ {ω | (q : ℝ≥0∞) ≤ 2 * F ω} := by
    intro ω hω
    have h := le_two_mul_card_short (fun j => ∑ l ∈ Finset.range j, x l ω) n ε L q hω hqL
    have hcard : (((Finset.range q).filter fun k => τ (k + 1) ω ≤ τ k ω + L).card : ℝ≥0∞) =
        F ω := by
      simp only [hF, Set.indicator_apply, Pi.one_apply]
      rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : τ (k + 1) ω < n := lt_of_le_of_lt
        (oscTime_mono _ n ε (show k + 1 ≤ q by simp at hk; omega)) hω
      simp only [hB_def, Set.mem_ofPred_eq, hk1, true_and]
    simp only [Set.mem_ofPred_eq]
    rw [← hcard]
    exact_mod_cast h
  calc μ {ω | τ q ω < n} ≤ μ {ω | (q : ℝ≥0∞) ≤ 2 * F ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, 2 * F ω ∂μ) / q :=
        meas_ge_le_lintegral_div (hFmeas.const_mul 2).aemeasurable
          (by exact_mod_cast hq.ne') (ENNReal.natCast_ne_top q)
    _ ≤ 2 * η := by
        refine ENNReal.div_le_of_le_mul ?_
        have hint : ∫⁻ ω, F ω ∂μ = ∑ k ∈ Finset.range q, μ (B k) := by
          rw [hF, lintegral_finsetSum (f := fun k ω => (B k).indicator 1 ω) _ fun k _ =>
            measurable_const.indicator (hBmeas k)]
          exact Finset.sum_congr rfl fun k _ => lintegral_indicator_one (hBmeas k)
        rw [lintegral_const_mul _ hFmeas, hint]
        calc 2 * ∑ k ∈ Finset.range q, μ (B k) ≤ 2 * ∑ _k ∈ Finset.range q, η := by
              gcongr with k; exact hB k
          _ = 2 * η * q := by simp; ring

/-- On a good path (few oscillations, long genuine blocks, small steps) the polygon has small
continuous-time oscillation. -/
private lemma dist_arrayPolygon_le (n : ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) {ε δ δ' : ℝ}
    (hε : 0 ≤ ε) (q : ℕ) (hδ : (n : ℝ) * δ + 1 ≤ n * δ')
    (hjump : ∀ i < n, |ξ i ω| ≤ ε)
    (hgap : ∀ k < q, oscTime (fun j => ∑ l ∈ Finset.range j, ξ l ω) n ε (k + 1) < n →
      oscTime (fun j => ∑ l ∈ Finset.range j, ξ l ω) n ε k + ⌊(n : ℝ) * δ'⌋₊ <
        oscTime (fun j => ∑ l ∈ Finset.range j, ξ l ω) n ε (k + 1))
    (hq : oscTime (fun j => ∑ l ∈ Finset.range j, ξ l ω) n ε q = n)
    (s t : Set.Icc (0 : ℝ) 1) (hst : dist s t ≤ δ) :
    dist (arrayPolygon n ξ ω s) (arrayPolygon n ξ ω t) ≤ 7 * ε := by
  set S : ℕ → ℝ := fun j => ∑ l ∈ Finset.range j, ξ l ω with hS
  have hstep : ∀ j < n, |S (j + 1) - S j| ≤ ε := by
    intro j hj
    simp only [hS, Finset.sum_range_succ, add_sub_cancel_left]
    exact hjump j hj
  have hpoly : ∀ u : Set.Icc (0 : ℝ) 1, |arrayPolygon n ξ ω u - S ⌊(n : ℝ) * u.1⌋₊| ≤ ε := by
    intro u
    have := abs_sum_sub_arrayPolygon_le n ξ ω hε hjump u
    rw [abs_sub_comm] at this
    exact this
  have hfloor_le : ∀ u : Set.Icc (0 : ℝ) 1, ⌊(n : ℝ) * u.1⌋₊ ≤ n := fun u =>
    Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_left u.2.2 (Nat.cast_nonneg n))
  have key : ∀ u v : Set.Icc (0 : ℝ) 1, dist u v ≤ δ →
      ⌊(n : ℝ) * u.1⌋₊ ≤ ⌊(n : ℝ) * v.1⌋₊ →
      |S ⌊(n : ℝ) * v.1⌋₊ - S ⌊(n : ℝ) * u.1⌋₊| ≤ 5 * ε := by
    intro u v huv hle
    refine abs_sub_le_of_oscTime S n hε _ q hstep hgap hq hle ?_ (hfloor_le v)
    have hu0 : 0 ≤ (n : ℝ) * u.1 := mul_nonneg (Nat.cast_nonneg n) u.2.1
    have hv0 : 0 ≤ (n : ℝ) * v.1 := mul_nonneg (Nat.cast_nonneg n) v.2.1
    have h1 : ((⌊(n : ℝ) * v.1⌋₊ : ℕ) : ℝ) ≤ n * v.1 := Nat.floor_le hv0
    have h2 : (n : ℝ) * u.1 < ⌊(n : ℝ) * u.1⌋₊ + 1 := Nat.lt_floor_add_one _
    have h3 : v.1 - u.1 ≤ δ := by
      rw [Subtype.dist_eq, Real.dist_eq] at huv
      exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact huv)
    have h4 : (n : ℝ) * (v.1 - u.1) ≤ n * δ := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
    have h5 : ((⌊(n : ℝ) * v.1⌋₊ - ⌊(n : ℝ) * u.1⌋₊ : ℕ) : ℝ) ≤ n * δ' := by
      rw [Nat.cast_sub hle]
      nlinarith
    have h6 := Nat.le_floor h5
    omega
  rw [Real.dist_eq]
  rcases le_total ⌊(n : ℝ) * s.1⌋₊ ⌊(n : ℝ) * t.1⌋₊ with h | h
  · have hk := key s t hst h
    have hs := hpoly s
    have ht := hpoly t
    calc |arrayPolygon n ξ ω s - arrayPolygon n ξ ω t|
        = |(arrayPolygon n ξ ω s - S ⌊(n : ℝ) * s.1⌋₊) -
            (S ⌊(n : ℝ) * t.1⌋₊ - S ⌊(n : ℝ) * s.1⌋₊) -
            (arrayPolygon n ξ ω t - S ⌊(n : ℝ) * t.1⌋₊)| := by ring_nf
      _ ≤ |arrayPolygon n ξ ω s - S ⌊(n : ℝ) * s.1⌋₊| +
            |S ⌊(n : ℝ) * t.1⌋₊ - S ⌊(n : ℝ) * s.1⌋₊| +
            |arrayPolygon n ξ ω t - S ⌊(n : ℝ) * t.1⌋₊| :=
          (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
      _ ≤ 7 * ε := by linarith
  · have hk := key t s (by rw [dist_comm]; exact hst) h
    have hs := hpoly s
    have ht := hpoly t
    calc |arrayPolygon n ξ ω s - arrayPolygon n ξ ω t|
        = |(arrayPolygon n ξ ω s - S ⌊(n : ℝ) * s.1⌋₊) +
            (S ⌊(n : ℝ) * s.1⌋₊ - S ⌊(n : ℝ) * t.1⌋₊) -
            (arrayPolygon n ξ ω t - S ⌊(n : ℝ) * t.1⌋₊)| := by ring_nf
      _ ≤ |arrayPolygon n ξ ω s - S ⌊(n : ℝ) * s.1⌋₊| +
            |S ⌊(n : ℝ) * s.1⌋₊ - S ⌊(n : ℝ) * t.1⌋₊| +
            |arrayPolygon n ξ ω t - S ⌊(n : ℝ) * t.1⌋₊| :=
          (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ 7 * ε := by linarith

/-- **Aldous's tightness criterion** (continuous-limit form, for triangular arrays).

Let row `n` of the array `ξ` be adapted to the filtration `𝓕 n` (`ξ n i` is
`𝓕 n (i + 1)`-measurable). If the largest increment of row `n` tends to `0` in probability and
the partial sums satisfy Aldous's condition (`AldousCondition`), then the laws of the polygonal
processes `arrayPolygon n ξ` on `C([0,1])` are tight.

Source: Jacod–Shiryaev (2003), Theorem VI.4.5 (Aldous's criterion for tightness in `D`) together
with Proposition VI.3.26 (tightness in `D` plus vanishing jumps is `C`-tightness); Aldous (1978).
The paths start at `0`, so the compact-containment condition (i) of VI.4.5 is not needed.
The proof follows Jacod–Shiryaev's: the successive `ε`-oscillation times are stopping times;
Aldous's condition makes each short oscillation block unlikely, Markov's inequality on the number
of short blocks bounds the number of oscillations, and a path with few oscillations, long blocks
and small steps has a small modulus of continuity (`isTightMeasureSet_of_modulus`). -/
theorem isTightMeasureSet_arrayPolygon_of_aldousCondition {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝓕 : ℕ → Filtration ℕ m} {ξ : ℕ → ℕ → Ω → ℝ}
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (hξ : ∀ n i, Measurable[𝓕 n (i + 1)] (ξ n i))
    (hjump : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ∃ i < r n, ε < |ξ n i ω|}) atTop (𝓝 0))
    (hA : AldousCondition r 𝓕 ξ μ) :
    IsTightMeasureSet (Set.range fun n => μ.map (arrayPolygon (r n) (ξ n))) := by
  have hξm : ∀ n i, Measurable (ξ n i) := fun n i => (hξ n i).mono ((𝓕 n).le _) le_rfl
  refine isTightMeasureSet_of_modulus _ (fun n => measurable_arrayPolygon (r n) (ξ n) (hξm n))
    (fun n ω => arrayPolygon_zero (r n) (ξ n) ω) ?_
  intro ε hε b hb
  set ε' := ε / 8 with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨θ, hθ, N1, hN1⟩ := hA ε' hε'0 (b / 8) (by positivity)
  set q : ℕ := ⌈2 / θ⌉₊ + 1 with hq
  have hqpos : 0 < q := Nat.succ_pos _
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  obtain ⟨δ', hδ', N2, hN2⟩ := hA ε' hε'0 (b / (8 * q)) (by positivity)
  have hJ := (tendsto_order.1 (hjump ε' hε'0)).2 (ENNReal.ofReal (b / 8))
    (ENNReal.ofReal_pos.2 (by positivity))
  refine ⟨δ' / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2, hJ,
    hr.eventually (eventually_ge_atTop ⌈2 / δ'⌉₊)] with n hn1 hn2 hn3 hn4
  set τ : ℕ → Ω → ℕ := fun k ω => oscTime (fun j => ∑ l ∈ Finset.range j, ξ n l ω) (r n) ε' k
    with hτ
  set L := ⌊((r n) : ℝ) * θ⌋₊ with hL
  set L' := ⌊((r n) : ℝ) * δ'⌋₊ with hL'
  have hqL : 2 * (r n) ≤ q * (L + 1) := by
    have h1 : (2 / θ : ℝ) ≤ q := by
      rw [hq]; push_cast; linarith [Nat.le_ceil (2 / θ)]
    have h2 : ((r n) : ℝ) * θ < L + 1 := Nat.lt_floor_add_one _
    have : ((2 * (r n) : ℕ) : ℝ) ≤ ((q * (L + 1) : ℕ) : ℝ) := by
      push_cast
      calc 2 * ((r n) : ℝ) = (2 / θ) * ((r n) * θ) := by field_simp
        _ ≤ q * (L + 1) := mul_le_mul h1 h2.le (by positivity) (by positivity)
    exact_mod_cast this
  -- the three bad events
  set E1 : Set Ω := {ω | τ q ω < (r n)} with hE1
  set E2 : Set Ω := ⋃ k ∈ Finset.range q, {ω | τ (k + 1) ω < (r n) ∧ τ (k + 1) ω ≤ τ k ω + L'}
    with hE2
  set E3 : Set Ω := {ω | ∃ i < (r n), ε' < |ξ n i ω|} with hE3
  have hE1le : μ E1 ≤ 2 * ENNReal.ofReal (b / 8) :=
    measure_oscTime_lt_le (fun i => hξ n i) (r n) ε' L q hqpos hqL _
      (measure_shortBlock_le (fun i => hξ n i) (r n) ε' L _ (hN1 n hn1))
  have hE2le : μ E2 ≤ ENNReal.ofReal (b / 8) := by
    calc μ E2 ≤ ∑ k ∈ Finset.range q,
          μ {ω | τ (k + 1) ω < (r n) ∧ τ (k + 1) ω ≤ τ k ω + L'} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range q, ENNReal.ofReal (b / (8 * q)) := Finset.sum_le_sum fun k _ =>
          measure_shortBlock_le (fun i => hξ n i) (r n) ε' L' _ (hN2 n hn2) k
      _ = ENNReal.ofReal (b / 8) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg q)]
          congr 1
          field_simp
  have hbad : μ (E1 ∪ E2 ∪ E3) ≤ ENNReal.ofReal (b / 2) := by
    calc μ (E1 ∪ E2 ∪ E3) ≤ μ E1 + μ E2 + μ E3 :=
          (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
      _ ≤ 2 * ENNReal.ofReal (b / 8) + ENNReal.ofReal (b / 8) + ENNReal.ofReal (b / 8) :=
          add_le_add (add_le_add hE1le hE2le) hn3.le
      _ = ENNReal.ofReal (b / 2) := by
          rw [two_mul, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
          · congr 1; ring
          all_goals positivity
  have hsub : {ω | ∃ s t : Set.Icc (0 : ℝ) 1, dist s t ≤ δ' / 2 ∧
      ε ≤ dist (arrayPolygon (r n) (ξ n) ω s) (arrayPolygon (r n) (ξ n) ω t)} ⊆ E1 ∪ E2 ∪ E3 := by
    intro ω ⟨s, t, hst, hbig⟩
    by_contra hω
    simp only [Set.mem_union, not_or, hE1, hE2, hE3, Set.mem_ofPred_eq, not_lt, Set.mem_iUnion,
      Finset.mem_range, not_exists, not_and, not_le] at hω
    obtain ⟨⟨hq1, hgap⟩, hjmp⟩ := hω
    have hδ : ((r n) : ℝ) * (δ' / 2) + 1 ≤ (r n) * δ' := by
      have : (2 / δ' : ℝ) ≤ (r n) := (Nat.le_ceil _).trans (by exact_mod_cast hn4)
      have : 2 ≤ ((r n) : ℝ) * δ' := by
        rw [div_le_iff₀ hδ'] at this; linarith
      linarith
    have := dist_arrayPolygon_le (r n) (ξ n) ω hε'0.le q hδ (fun i hi => hjmp i hi)
      (fun k hk h => hgap k hk h) (le_antisymm (oscTime_le _ (r n) ε' q) hq1) s t hst
    linarith
  calc μ.real {ω | ∃ s t : Set.Icc (0 : ℝ) 1, dist s t ≤ δ' / 2 ∧
        ε ≤ dist (arrayPolygon (r n) (ξ n) ω s) (arrayPolygon (r n) (ξ n) ω t)}
      ≤ μ.real (E1 ∪ E2 ∪ E3) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ b / 2 := ENNReal.toReal_le_of_le_ofReal (by positivity) hbad
    _ ≤ b := by linarith

/-- Tightness of the linear interpolations of the partial sums when the
predictable variances converge to time and the maximal step tends to zero
in probability. -/
theorem isTightMeasureSet_arrayPolygon_of_martingaleDifference {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝓕 : ℕ → Filtration ℕ m} {ξ : ℕ → ℕ → Ω → ℝ}
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (hξ : ∀ n i, StronglyMeasurable[𝓕 n (i + 1)] (ξ n i))
    (hmds : ∀ n i, μ[ξ n i | 𝓕 n i] =ᵐ[μ] 0) (hL2 : ∀ n i, MemLp (ξ n i) 2 μ)
    (hQV : ∀ t ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure μ
      (fun (n : ℕ) ω => ∑ j ∈ Finset.range ⌊(r n : ℝ) * t⌋₊, (μ[fun ω => ξ n j ω ^ 2 | 𝓕 n j]) ω)
      atTop (fun _ => t))
    (hjump : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ∃ i < r n, ε < |ξ n i ω|}) atTop (𝓝 0)) :
    IsTightMeasureSet (Set.range fun n => μ.map (arrayPolygon (r n) (ξ n))) :=
  isTightMeasureSet_arrayPolygon_of_aldousCondition r hr (fun n i => (hξ n i).measurable)
    hjump (aldousCondition_of_martingaleDifference hr hξ hmds hL2 hQV)

end
end OrientedLines.Whitt
