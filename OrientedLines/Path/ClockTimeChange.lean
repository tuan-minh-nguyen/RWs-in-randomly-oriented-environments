module

public import OrientedLines.Path.Skorokhod
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Matching jumps by an increasing change of time -/

@[expose] public section
open Filter Set
open scoped Topology NNReal ENNReal
namespace OrientedLines.JumpClock

theorem holdingStart_nonneg (c : JumpClock) (k : ℕ) : 0 ≤ c.holdingStart k := by
  cases k
  · rfl
  · exact (c.first_pos.trans_le (c.strictMono.monotone (Nat.zero_le _))).le

theorem holdingStart_lt_jumpTime (c : JumpClock) (k : ℕ) : c.holdingStart k < c.jumpTime k := by
  cases k
  · exact c.first_pos
  · exact c.strictMono (Nat.lt_succ_self _)

theorem holdingStart_count_le (c : JumpClock) {t : ℝ} (ht : 0 ≤ t) :
    c.holdingStart (c.count t) ≤ t := by
  cases hk : c.count t with
  | zero => exact ht
  | succ k => exact ((c.count_eq_succ_iff t k).1 hk).1

theorem count_eq_of_holdingStart (c : JumpClock) {t : ℝ} {k : ℕ}
    (h₀ : c.holdingStart k ≤ t) (h₁ : t < c.jumpTime k) : c.count t = k := by
  cases k
  · exact (c.count_eq_zero_iff t).2 h₁
  · exact (c.count_eq_succ_iff _ _).2 ⟨h₀,h₁⟩

noncomputable def clockFrac (c : JumpClock) (t : ℝ≥0) : ℝ :=
  ((t:ℝ)-c.holdingStart (c.count t)) / c.holdingTime (c.count t)

theorem clockFrac_nonneg (c : JumpClock) (t : ℝ≥0) : 0 ≤ c.clockFrac t := by
  unfold clockFrac holdingTime
  exact div_nonneg (sub_nonneg.2 (c.holdingStart_count_le (NNReal.coe_nonneg _)))
    (sub_nonneg.2 (c.holdingStart_lt_jumpTime _).le)

theorem clockFrac_lt_one (c : JumpClock) (t : ℝ≥0) : c.clockFrac t < 1 := by
  unfold clockFrac holdingTime
  exact (div_lt_one (sub_pos.2 (c.holdingStart_lt_jumpTime _))).2
    (sub_lt_sub_right (c.lt_jumpTime_count _) _)

noncomputable def clockAffine (c d : JumpClock) (t : ℝ≥0) : ℝ≥0 :=
  ⟨d.holdingStart (c.count t) + d.holdingTime (c.count t) * c.clockFrac t,
    add_nonneg (d.holdingStart_nonneg _) (mul_nonneg
      (sub_nonneg.2 (d.holdingStart_lt_jumpTime _).le) (c.clockFrac_nonneg t))⟩

private theorem clockAffine_count (c d : JumpClock) (t : ℝ≥0) :
    d.count (c.clockAffine d t) = c.count t := by
  apply d.count_eq_of_holdingStart
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 (d.holdingStart_lt_jumpTime _).le) (c.clockFrac_nonneg t))
  · change d.holdingStart (c.count t) + d.holdingTime (c.count t) * c.clockFrac t < d.jumpTime (c.count t)
    have hh := mul_lt_mul_of_pos_left (c.clockFrac_lt_one t) (sub_pos.2 (d.holdingStart_lt_jumpTime (c.count t)))
    unfold holdingTime at *
    linarith only [hh]

theorem clockAffine_inverse (c d : JumpClock) (t : ℝ≥0) :
    d.clockAffine c (c.clockAffine d t) = t := by
  apply NNReal.eq
  change c.holdingStart (d.count (c.clockAffine d t)) +
    c.holdingTime (d.count (c.clockAffine d t)) * d.clockFrac (c.clockAffine d t) = t
  unfold clockFrac
  rw [clockAffine_count]
  change c.holdingStart (c.count t) + c.holdingTime (c.count t) *
    ((d.holdingStart (c.count t) + d.holdingTime (c.count t) * c.clockFrac t -
      d.holdingStart (c.count t)) / d.holdingTime (c.count t)) = t
  unfold clockFrac holdingTime
  field_simp [(sub_pos.2 (c.holdingStart_lt_jumpTime (c.count t))).ne',
    (sub_pos.2 (d.holdingStart_lt_jumpTime (c.count t))).ne']
  ring

theorem clockAffine_strictMono (c d : JumpClock) : StrictMono (c.clockAffine d) := by
  intro s t hst
  have hs : (s:ℝ) < t := by exact_mod_cast hst
  have hcount := c.monotone_count hs.le
  by_cases he : c.count s = c.count t
  · change d.holdingStart (c.count s) + d.holdingTime (c.count s) * c.clockFrac s <
      d.holdingStart (c.count t) + d.holdingTime (c.count t) * c.clockFrac t
    unfold clockFrac
    rw [he]
    gcongr
    · exact sub_pos.2 (d.holdingStart_lt_jumpTime _)
    · exact sub_pos.2 (c.holdingStart_lt_jumpTime _)
  · have hlt : c.count s < c.count t := hcount.lt_of_ne he
    have h₁ := d.lt_jumpTime_count (c.clockAffine d s)
    have h₂ := d.jumpTime_le_of_lt_count (t := c.clockAffine d t) (n := c.count s)
    rw [clockAffine_count] at h₁ h₂
    exact_mod_cast h₁.trans_le (h₂ hlt)

/-- Match all jumps of two clocks by an affine map on each holding interval. -/
noncomputable def clockOrderIso (c d : JumpClock) : ℝ≥0 ≃o ℝ≥0 :=
  StrictMono.orderIsoOfSurjective _ (clockAffine_strictMono c d) fun t => ⟨d.clockAffine c t, clockAffine_inverse d c t⟩

theorem clockOrderIso_count (c d : JumpClock) (t : ℝ≥0) :
    d.count (c.clockOrderIso d t) = c.count t :=
  clockAffine_count c d t

theorem clockOrderIso_dist_le (c d : JumpClock) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ k, |d.jumpTime k-c.jumpTime k| ≤ δ) (t : ℝ≥0) :
    dist (c.clockOrderIso d t) t ≤ δ := by
  let k := c.count t
  let a := c.clockFrac t
  have ha := c.clockFrac_nonneg t
  have ha' := (c.clockFrac_lt_one t).le
  have hl : |d.holdingStart k-c.holdingStart k| ≤ δ := by
    cases k with
    | zero => simpa only [holdingStart, sub_self,abs_zero] using hδ
    | succ k => exact h k
  have hre : (t:ℝ) = (1-a)*c.holdingStart k + a*c.jumpTime k := by
    unfold a clockFrac holdingTime k
    field_simp [(sub_pos.2 (c.holdingStart_lt_jumpTime (c.count t))).ne']
    ring
  rw [NNReal.dist_eq]
  change |d.holdingStart k+d.holdingTime k*a-(t:ℝ)| ≤ δ
  rw [hre]
  have he : d.holdingStart k + d.holdingTime k*a -
      ((1-a)*c.holdingStart k+a*c.jumpTime k) =
        (1-a)*(d.holdingStart k-c.holdingStart k) + a*(d.jumpTime k-c.jumpTime k) := by
    unfold holdingTime
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.2 ha'),abs_of_nonneg ha]
  exact (add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.2 ha'))
    (mul_le_mul_of_nonneg_left (h k) ha)).trans_eq (by ring)

end OrientedLines.JumpClock
