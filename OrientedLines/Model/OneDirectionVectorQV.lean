module

public import OrientedLines.Model.OneDirectionAxialPolygon
import OrientedLines.Whitt.PartialSums

/-! # Joint predictable covariance for the three normalised skeleton coordinates -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Set OrientedLines.Analysis
open scoped Topology
namespace OrientedLines

local instance vectorQVPosPeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Row divisor of the free coordinates for a unit-variance polygon. -/
noncomputable def freeArrayScale (H n : ℕ) : ℝ :=
  Real.sqrt ((H:ℝ) * (2:ℝ)^n)

theorem freeArrayScale_pos {H : ℕ} (hH : 0 < H) (n : ℕ) : 0 < freeArrayScale H n := by
  unfold freeArrayScale
  positivity

/-- Coordinate-specific standardisation of the true quenched martingale. -/
noncomputable def vectorArrayScale (H : ℕ) (a : Axis) (n : ℕ) : ℝ :=
  if a = 0 then axialArrayScale H n else freeArrayScale H n

noncomputable def vectorMartingaleArray (ω : Environment 1) (H : ℕ) (a : Axis) :
    Whitt.Scalar.MartDiffArray (skeletonLaw ω 0) :=
  dyadicMartingaleArray ω a H (vectorArrayScale H a)

/-- Conditional mixed second moments of the normalised increments. -/
noncomputable def vectorCondCov (ω : Environment 1) (H : ℕ) (a b : Axis) (n k : ℕ) :
    Skeleton → ℝ :=
  (skeletonLaw ω 0)[fun p => (vectorMartingaleArray ω H a).d n k p *
    (vectorMartingaleArray ω H b).d n k p | skeletonFiltration k]

theorem vectorCondCov_diag (ω : Environment 1) (H : ℕ) (a : Axis) (n k : ℕ) :
    vectorCondCov ω H a a n k = (vectorMartingaleArray ω H a).condVar n k := by
  simp only [vectorCondCov, Whitt.Scalar.MartDiffArray.condVar, pow_two]
  rfl

theorem vectorCondCov_comm (ω : Environment 1) (H : ℕ) (a b : Axis) (n k : ℕ) :
    vectorCondCov ω H a b n k = vectorCondCov ω H b a n k := by
  unfold vectorCondCov
  simp only [mul_comm]

theorem vectorMartingaleArray_zero (ω : Environment 1) (H : ℕ) :
    vectorMartingaleArray ω H 0 = axialMartingaleArray ω H := by
  rfl

private theorem ae_raw_condCov :
    ∀ᵐ ω ∂environmentLaw 1, ∀ᵐ p ∂skeletonLaw ω 0, ∀ a b : Axis, ∀ n k : ℕ,
      ((skeletonLaw ω 0)[fun q => dyadicMartingaleIncrement ω a n k q *
        dyadicMartingaleIncrement ω b n k q | skeletonFiltration k]) p =
        correctedJumpRateProduct (axialCorrectorAt (axialDyadicRadius n) (axialDyadicRadius_ge_one n))
          (envAtSkeleton k (ω,p)) a b / 3 -
          if a = 0 ∧ b = 0 then
            (axialLowFreqAt (axialDyadicRadius n) (axialDyadicRadius_ge_one n) (envAtSkeleton k (ω,p)) / 3)^2
          else 0 := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  have h := ae_all_iff.2 fun n : ℕ =>
    ae_condExp_correctedSkeleton_cov i rfl (ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ 0} => by norm_num : ∀ _ : {j : Axis // j ≠ 0}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le (axialDyadicRadius_ge_one n))))
  filter_upwards [h] with ω hω
  have hh := ae_all_iff.2 (fun a : Axis => ae_all_iff.2 (fun b : Axis =>
    ae_all_iff.2 (fun n : ℕ => ae_all_iff.2 (fun k : ℕ => hω n a b k))))
  filter_upwards [hh] with p hp a b n k
  exact hp a b n k

private theorem ae_vectorCondCov_scale (ω : Environment 1) (H : ℕ) (a b : Axis) (n k : ℕ) :
    vectorCondCov ω H a b n k =ᵐ[skeletonLaw ω 0] fun p =>
      ((skeletonLaw ω 0)[fun q => dyadicMartingaleIncrement ω a n k q *
        dyadicMartingaleIncrement ω b n k q | skeletonFiltration k]) p /
        (vectorArrayScale H a n * vectorArrayScale H b n) := by
  unfold vectorCondCov vectorMartingaleArray dyadicMartingaleArray
  simp only
  simp_rw [show ∀ c d x y : ℝ, c⁻¹*x*(d⁻¹*y) = (c*d)⁻¹*(x*y) by
    intro c d x y; rw [mul_inv]; ring]
  exact (Whitt.Scalar.condExp_const_mul _ _).mono fun p h => by
    simpa only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using h

private theorem tendsto_mixed_scale {H : ℕ} (hH : 0 < H) :
    Tendsto (fun n : ℕ => (2:ℝ)^n / (3 * (axialArrayScale H n * freeArrayScale H n)))
      atTop (𝓝 0) := by
  have hS : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hroot := Real.tendsto_sqrt_atTop.comp hS
  have h := ((tendsto_const_nhds (x := (3 * (Real.sqrt (axialVarianceFactor H) *
      Real.sqrt (H:ℝ)))⁻¹)).mul (tendsto_inv_atTop_zero.comp hroot))
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  unfold freeArrayScale axialArrayScale axialDyadicScale
  rw [Real.sqrt_mul (show 0 ≤ (H:ℝ) by positivity) _, Real.sqrt_mul (show 0 ≤ (2:ℝ)^n by positivity) _]
  have hT : Real.sqrt ((2:ℝ)^n) ^ 2 = (2:ℝ)^n := Real.sq_sqrt (by positivity)
  change _ = _
  rw [← hT]
  have hT₀ : Real.sqrt ((2:ℝ)^n) ≠ 0 := by positivity
  have hH₀ : Real.sqrt (H:ℝ) ≠ 0 := by positivity
  have hV₀ := (Real.sqrt_pos.2 (axialVarianceFactor_pos hH)).ne'
  have hS₀ : Real.sqrt ((n:ℝ)+1) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  field_simp [hT₀, hH₀, hV₀, hS₀]
  exact Real.sq_sqrt (sq_nonneg _)

private theorem ae_vectorCondCov_rational {H : ℕ} (hH : 0 < H) (a b : Axis) (q : ℚ) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ᵐ p ∂skeletonLaw ω 0,
      0 < q → Tendsto (fun n => ∑ k ∈ Finset.range (axialArrayPrefix H n q),
        vectorCondCov ω H a b n k p) atTop (𝓝 (if a = b then (q:ℝ) else 0)) := by
  by_cases hq : 0 < q
  swap
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h => (hq h).elim
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  let N n := axialArrayPrefix H n q
  have hscale (ω : Environment 1) := ae_all_iff.2 (fun n : ℕ =>
    ae_all_iff.2 (fun k : ℕ => ae_vectorCondCov_scale ω H a b n k))
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      simpa only [vectorCondCov_diag, vectorMartingaleArray_zero, if_true] using
        ae_axial_condVar_rational hH q
    · have hm := ae_quenched_mixedRateSum_dyadic axialDyadicRadius axialDyadicRadius_ge_one
        ⟨b,hb⟩ N (M := 1 + 3*((H:ℝ)*(q:ℝ))) (by positivity)
        ((eventually_axialArrayPrefix hH hq').mono fun _ h => h.2)
        (eventually_axialDyadicRadius_sq_bounds.mono fun _ h => h.2)
      have hmixed := ae_all_iff.2 fun n : ℕ => ae_all_iff.2 fun x : Lattice =>
        (measurePreserving_translate (dfix := 1) x).quasiMeasurePreserving.ae
          (ae_centeredAxisDifference
            (axialCorrectorAt (axialDyadicRadius n) (axialDyadicRadius_ge_one n)) b)
      filter_upwards [hm, ae_raw_condCov, hmixed] with ω hω hraw hmix
      filter_upwards [hω,hraw,hscale ω] with p hp hr hs _
      simp only [eq_comm (a := (0:Axis)), hb, if_false]
      have hl := hp.mul (tendsto_mixed_scale hH)
      rw [zero_mul] at hl
      refine hl.congr fun n => ?_
      have he (k : ℕ) := hs n k
      simp only [vectorArrayScale, hb, if_true, if_false, hr 0 b n, and_false, sub_zero] at he
      have hEq (k : ℕ) :
          correctedJumpRateProduct (axialCorrectorAt (axialDyadicRadius n) (axialDyadicRadius_ge_one n))
            (envAtSkeleton k (ω,p)) 0 b =
          centeredAxisDifference (axialCorrectorAt (axialDyadicRadius n) (axialDyadicRadius_ge_one n))
            b (envAtSkeleton k (ω,p)) := by
        rw [correctedJumpRateProduct_mixed _ _ b hb]
        exact (hmix n (walkState 0 p k)).symm
      simp_rw [he, hEq]
      unfold mixedRateSum N
      rw [← Finset.sum_div, ← Finset.sum_div]
      have ht : (2:ℝ)^n ≠ 0 := by positivity
      have hf := (freeArrayScale_pos hH n).ne'
      have hv := (axialArrayScale_pos hH n).ne'
      field_simp [ht, hf, hv]
  · by_cases hb : b = 0
    · subst b
      have hrec := ae_vectorCondCov_rational hH 0 a q
      simpa only [vectorCondCov_comm _ _ 0 a, eq_comm (a := (0:Axis))] using hrec
    · filter_upwards [ae_raw_condCov] with ω hraw
      filter_upwards [hraw,hscale ω] with p hr hs _
      have he (n k : ℕ) := hs n k
      simp only [vectorArrayScale, ha, hb, if_false, hr a b, false_and, sub_zero,
        correctedJumpRateProduct_free _ _ a b ha hb] at he
      by_cases hab : a = b
      · simp only [hab, if_true] at he ⊢
        have hl := (tendsto_axialArrayPrefix (H := H) hq'.le).div_const (3 * (H:ℝ))
        rw [show 3 * ((H:ℝ)*(q:ℝ)) / (3*(H:ℝ)) = (q:ℝ) by
          field_simp [show (H:ℝ) ≠ 0 by positivity]] at hl
        refine hl.congr fun n => ?_
        simp_rw [he n]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← pow_two, freeArrayScale, Real.sq_sqrt (by positivity)]
        field_simp [show (H:ℝ) ≠ 0 by positivity, show (2:ℝ)^n ≠ 0 by positivity]
      · simp only [hab, if_false, zero_div] at he ⊢
        simpa only [he, Finset.sum_const_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
termination_by if a = 0 then 0 else 1
decreasing_by simp [ha]

private theorem compare_cov_increment (ω : Environment 1) (H : ℕ) (a b : Axis) (n k : ℕ) :
    0 ≤ᵐ[skeletonLaw ω 0] fun p =>
      vectorCondCov ω H a b n k p +
        vectorCondCov ω H a a n k p + vectorCondCov ω H b b n k p := by
  let A := vectorMartingaleArray ω H a
  let B := vectorMartingaleArray ω H b
  let u := A.d n k
  let v := B.d n k
  let P := skeletonLaw ω 0
  let F := skeletonFiltration k
  have hi : Integrable (fun p => u p * v p) P := (A.memLp n k).integrable_mul (B.memLp n k)
  have ha : Integrable (fun p => u p*u p) P := (A.memLp n k).integrable_mul (A.memLp n k)
  have hb : Integrable (fun p => v p*v p) P := (B.memLp n k).integrable_mul (B.memLp n k)
  have hp : (0 : Skeleton → ℝ) ≤ᵐ[P] P[fun p => (u p*v p + u p*u p) + v p*v p | F] :=
    condExp_nonneg (Eventually.of_forall fun p => by
      change 0 ≤ _
      nlinarith only [sq_nonneg (u p+v p), sq_nonneg (u p), sq_nonneg (v p)])
  filter_upwards [hp, condExp_add (hi.add ha) hb F, condExp_add hi ha F] with p hp h₁ h₂
  simp only [Pi.add_apply] at h₁ h₂
  change 0 ≤ (P[((fun p => u p*v p) + (fun p => u p*u p)) + (fun p => v p*v p) | F]) p at hp
  rw [h₁,h₂] at hp
  exact hp

private theorem tendsto_of_posRat_mono (F : ℕ → ℝ → ℝ) (hmono : ∀ n, Monotone (F n))
    (hzero : ∀ n, F n 0 = 0) {L : ℝ} (_hL : 0 ≤ L)
    (h : ∀ q : ℚ, 0 < q → Tendsto (fun n => F n q) atTop (𝓝 (L*(q:ℝ))))
    (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n => F n t) atTop (𝓝 (L*t)) := by
  by_cases hz : t = 0
  · subst t
    simpa only [mul_zero, hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have ht₀ := lt_of_le_of_ne ht (Ne.symm hz)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hc : ContinuousAt (fun s : ℝ => L*s) t := by fun_prop
    have hO : {s : ℝ | a < L*s} ∈ 𝓝 t := hc (Ioi_mem_nhds ha)
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.1 hO
    obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (max_lt (by linarith) ht₀ : max (t-r) 0 < t)
    have hq : 0 < q := by exact_mod_cast ((le_max_right (t-r) 0).trans_lt hq₁)
    have ha' : a < L*(q:ℝ) := hr' (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith only [((le_max_left (t-r) 0).trans_lt hq₁), hq₂, hr])
    filter_upwards [(tendsto_order.1 (h q hq)).1 a ha'] with n hn
    exact hn.trans_le (hmono n hq₂.le)
  · have hc : ContinuousAt (fun s : ℝ => L*s) t := by fun_prop
    have hO : {s : ℝ | L*s < b} ∈ 𝓝 t := hc (Iio_mem_nhds hb)
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.1 hO
    obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (show t < t+r by linarith)
    have hq : 0 < q := by exact_mod_cast (ht₀.trans hq₁)
    have hb' : L*(q:ℝ) < b := hr' (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith only [hq₁,hq₂,hr])
    filter_upwards [(tendsto_order.1 (h q hq)).2 b hb'] with n hn
    exact (hmono n hq₁.le).trans_lt hn

/-- All predictable entries converge jointly, at every real time, outside
one null set. For off-diagonal entries we use the increasing sum of the
cross entry plus the two diagonal entries, then subtract the diagonals. -/
theorem ae_quenched_vector_predictable_covariance {H : ℕ} (hH : 0 < H) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ a b : Axis, ∀ t ≥ (0:ℝ),
      TendstoInMeasure (skeletonLaw ω 0)
        (fun n p => ∑ k ∈ Finset.range (axialArrayPrefix H n t), vectorCondCov ω H a b n k p)
        atTop (fun _ => if a = b then t else 0) := by
  have hR := ae_all_iff.2 (fun a : Axis => ae_all_iff.2 (fun b : Axis =>
    ae_all_iff.2 (ae_vectorCondCov_rational hH a b)))
  filter_upwards [hR] with ω hω a b t ht
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    apply Finset.aestronglyMeasurable_fun_sum
    intro k hk
    exact (stronglyMeasurable_condExp.mono (skeletonFiltration.le k)).aestronglyMeasurable
  have hp := ae_all_iff.2 (fun a : Axis => ae_all_iff.2 (fun b : Axis => ae_all_iff.2 (hω a b)))
  have hpos := ae_all_iff.2 (fun a : Axis => ae_all_iff.2 (fun n : ℕ =>
    ae_all_iff.2 ((vectorMartingaleArray ω H a).condVar_nonneg n)))
  have hcmp := ae_all_iff.2 (fun n : ℕ => ae_all_iff.2 (compare_cov_increment ω H a b n))
  filter_upwards [hp,hpos,hcmp] with p hrat hnonneg hcompare
  let F (a b : Axis) (n : ℕ) (s : ℝ) :=
    ∑ k ∈ Finset.range (axialArrayPrefix H n s), vectorCondCov ω H a b n k p
  have hdiag (a : Axis) : Tendsto (fun n => F a a n t) atTop (𝓝 t) := by
    have hm (n : ℕ) : Monotone (F a a n) := by
      intro x y hxy
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (by positivity))))
      intro k _ _
      rw [vectorCondCov_diag]
      exact hnonneg a n k
    have hz (n : ℕ) : F a a n 0 = 0 := by simp [F, axialArrayPrefix]
    have hr := tendsto_of_posRat_mono _ hm hz zero_le_one
      (fun q hq => by simpa only [if_true, one_mul] using hrat a a q hq) t ht
    simpa only [one_mul] using hr
  by_cases he : a = b
  · subst b
    simpa only [if_true] using hdiag a
  · simp only [he, if_false]
    let G (n : ℕ) (s : ℝ) := F a b n s + F a a n s + F b b n s
    have hG (n : ℕ) : Monotone (G n) := by
      intro x y hxy
      simp only [G, F, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (by positivity))))
        (fun k _ _ => hcompare n k)
    have hz (n : ℕ) : G n 0 = 0 := by simp [G,F,axialArrayPrefix]
    have hr (q : ℚ) (hq : 0 < q) : Tendsto (fun n => G n q) atTop (𝓝 (2*(q:ℝ))) := by
      have h := ((hrat a b q hq).add (hrat a a q hq)).add (hrat b b q hq)
      simpa only [he, if_false, if_true, zero_add, two_mul] using h
    have h := ((tendsto_of_posRat_mono G hG hz (by norm_num) hr t ht).sub (hdiag a)).sub (hdiag b)
    rw [show 2*t - t - t = 0 by ring] at h
    refine h.congr fun n => ?_
    dsimp only [G]
    ring

end OrientedLines
