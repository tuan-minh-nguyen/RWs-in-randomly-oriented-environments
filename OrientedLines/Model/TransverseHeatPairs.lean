module

public import OrientedLines.Model.TransverseOccupationMoments

/-!
# Moments of the smoothed transverse self-intersection count

The pair count is bounded by twice the sum, over starting times, of
one-sided heat-potential occupation sums. A fourth moment follows
from the uniform Kac bound.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set Filter OrientedLines.Analysis
open scoped ENNReal NNReal Topology
namespace OrientedLines

local instance heatPairPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem transverseMarkMass_neg (q : ℕ) (x : TorusIndex 0) :
    transverseMarkMass q (-x) = transverseMarkMass q x := by
  apply Complex.ofReal_injective
  have hh := congrArg (starRingEnd ℂ) (transverseMarkMass_fourier q x)
  simp only [Complex.conj_ofReal] at hh
  rw [transverseMarkMass_fourier, hh, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  dsimp only
  rw [map_mul, map_pow, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_ofReal,
    ← torusChar_neg, neg_neg]

/-- Smoothed pair count in the transverse skeleton. -/
noncomputable def markHeatPair (q N : ℕ) (m : ℕ → TransverseMark) : ℝ :=
  ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
    transverseMarkMass q (markPlaneState m l - markPlaneState m k)

theorem markHeatPair_bounds (q N : ℕ) (m : ℕ → TransverseMark) :
    0 ≤ markHeatPair q N m ∧ markHeatPair q N m ≤ (N : ℝ)^2 := by
  unfold markHeatPair
  constructor
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => transverseMarkMass_nonneg _ _
  · calc
      _ ≤ ∑ _k ∈ Finset.range N, ∑ _l ∈ Finset.range N, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => transverseMarkMass_le_one _ _
      _ = _ := by simp [nsmul_eq_mul, pow_two]

private noncomputable def oneSidedHeatSum (q N : ℕ) (m : ℕ → TransverseMark) (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.Ico k N, transverseMarkMass q (markPlaneState m k - markPlaneState m l)

private theorem heatPair_le_oneSided (q N : ℕ) (m : ℕ → TransverseMark) :
    markHeatPair q N m ≤ 2 * ∑ k ∈ Finset.range N, oneSidedHeatSum q N m k := by
  classical
  let a (k l : ℕ) := transverseMarkMass q (markPlaneState m k - markPlaneState m l)
  have hsym (k l : ℕ) : a k l = a l k := by
    change transverseMarkMass q (markPlaneState m k - markPlaneState m l) = _
    symm
    simpa only [a, neg_sub] using
      transverseMarkMass_neg q (markPlaneState m k - markPlaneState m l)
  have hterm (k l : ℕ) :
      a l k ≤ (if k ≤ l then a k l else 0) + (if l ≤ k then a l k else 0) := by
    rcases le_total k l with hh | hh
    · rw [if_pos hh, hsym k l]
      exact le_add_of_nonneg_right (by split_ifs <;> first | exact transverseMarkMass_nonneg _ _ | simp)
    · rw [if_pos hh]
      exact le_add_of_nonneg_left (by split_ifs <;> first | exact transverseMarkMass_nonneg _ _ | simp)
  have hsubset (k : ℕ) :
      (∑ l ∈ Finset.range N, if k ≤ l then a k l else 0) = oneSidedHeatSum q N m k := by
    rw [← Finset.sum_filter]
    have hs : (Finset.range N).filter (fun l => k ≤ l) = Finset.Ico k N := by
      ext l
      simp [and_comm]
    rw [hs]
    rfl
  change (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, a l k) ≤ _
  refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm k l).trans_eq ?_
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l => if l ≤ k then a l k else 0)]
  simp_rw [hsubset, two_mul]

private theorem oneSidedHeatSum_eq (q N : ℕ) (m : ℕ → TransverseMark) (k : ℕ) :
    oneSidedHeatSum q N m k =
      markOccupation (transverseMarkMass q) 0 (N-k) (fun j => m (k+j)) := by
  rw [oneSidedHeatSum, Finset.sum_Ico_eq_sum_range]
  unfold markOccupation
  apply Finset.sum_congr rfl
  intro l _
  rw [markPlaneState_add m k l, sub_add_eq_sub_sub, sub_self]

/-- The fourth moment of the heat-smoothed pair count from (N) marks. -/
theorem integral_markHeatPair_four_le {q : ℕ} (hq : 0 < q) (N : ℕ) :
    (∫ m, markHeatPair q N m ^ 4 ∂markLaw) ≤
      384 * (N : ℝ)^4 *
        ((3 * Real.pi / 8 + 1) * ((q : ℝ)⁻¹ + Real.log (1 + (N : ℝ) / q)))^4 := by
  let C : ℝ := (3 * Real.pi / 8 + 1) * ((q : ℝ)⁻¹ + Real.log (1 + (N : ℝ) / q))
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log (1 + (N : ℝ) / q) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let L (k : ℕ) (m : ℕ → TransverseMark) := oneSidedHeatSum q N m k
  have hL (k : ℕ) (m : ℕ → TransverseMark) : 0 ≤ L k m :=
    Finset.sum_nonneg fun l _ => transverseMarkMass_nonneg _ _
  have hpoint (m : ℕ → TransverseMark) :
      markHeatPair q N m ^ 4 ≤ 16 * ((N : ℝ)^3 * ∑ k ∈ Finset.range N, L k m ^ 4) := by
    have h₁ := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ => (1 : ℝ)) (fun k => L k m)
    have h₂ := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ => (1 : ℝ)) (fun k => L k m ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, ← pow_mul, show (2 : ℕ)*2=4 by decide] at h₁ h₂
    have hSum : (∑ k ∈ Finset.range N, L k m) ^ 4 ≤ (N : ℝ)^3 * ∑ k ∈ Finset.range N, L k m ^ 4 := by
      have hh := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
      rw [← pow_mul, mul_pow] at hh
      have h₂' := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (N : ℝ))
      exact hh.trans (h₂'.trans_eq (by ring))
    have hp := pow_le_pow_left₀ (markHeatPair_bounds q N m).1 (heatPair_le_oneSided q N m) 4
    rw [mul_pow] at hp
    exact hp.trans ((mul_le_mul_of_nonneg_left hSum (by norm_num)).trans_eq (by ring))
  have hI (k : ℕ) : Integrable (fun m => L k m ^ 4) markLaw := by
    have hm : Measurable (L k) :=
      Finset.measurable_sum _ fun l _ => (measurable_of_countable (transverseMarkMass q)).comp
        ((measurable_markPlaneState k).sub (measurable_markPlaneState l))
    refine Integrable.of_bound (hm.pow_const _).aestronglyMeasurable ((N : ℝ)^4)
      (Eventually.of_forall fun m => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hL k m) _)]
    apply pow_le_pow_left₀ (hL k m)
    change (∑ l ∈ Finset.Ico k N, _) ≤ _
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun l _ => transverseMarkMass_le_one _ _).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
    exact_mod_cast Nat.sub_le N k
  have hi : Integrable (fun m => markHeatPair q N m ^ 4) markLaw := by
    have hm : Measurable (markHeatPair q N) :=
      Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ =>
        (measurable_of_countable (transverseMarkMass q)).comp
          ((measurable_markPlaneState l).sub (measurable_markPlaneState k))
    refine Integrable.of_bound (hm.pow_const _).aestronglyMeasurable (((N : ℝ)^2)^4)
      (Eventually.of_forall fun m => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (markHeatPair_bounds q N m).1 _)]
    exact pow_le_pow_left₀ (markHeatPair_bounds q N m).1 (markHeatPair_bounds q N m).2 _
  have hLn (k : ℕ) : (∫ m, L k m ^ 4 ∂markLaw) ≤ 24 * C^4 := by
    let V := transverseMarkMass q
    let G (m : ℕ → TransverseMark) := markOccupation V 0 (N-k) m ^ 4
    have hm : Measurable G := (measurable_markOccupation V 0 (N-k)).pow_const _
    have ht : Measurable (fun m : ℕ → TransverseMark => fun j => m (k+j)) :=
      measurable_pi_lambda _ fun j => measurable_pi_apply (k+j)
    change (∫ m, oneSidedHeatSum q N m k ^ 4 ∂markLaw) ≤ _
    simp_rw [oneSidedHeatSum_eq]
    change (∫ m, G (fun j => m (k+j)) ∂markLaw) ≤ _
    rw [← integral_map ht.aemeasurable hm.aestronglyMeasurable, map_mark_shift]
    have hMean (x : TorusIndex 0) : (∫ m, markOccupation V x (N-k) m ∂markLaw) ≤ C := by
      refine (transverse_heat_potential_mean_le hq (N-k) x).trans ?_
      dsimp only [C]
      gcongr
      exact_mod_cast Nat.sub_le N k
    have h := markOccupation_pow_le_of_uniform_mean V (transverseMarkMass_nonneg q)
      (transverseMarkMass_le_one q) hC (N-k) hMean 3 0
    norm_num [G] at h ⊢
    exact h
  have hp := integral_mono hi
    (((integrable_finsetSum _ fun k _ => hI k).const_mul ((N : ℝ)^3)).const_mul 16) hpoint
  refine hp.trans ?_
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun k _ => hI k]
  have h := Finset.sum_le_sum (s := Finset.range N) fun k _ => hLn k
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  calc
    _ ≤ 16 * ((N : ℝ)^3 * ((N : ℝ) * (24 * C^4))) := by gcongr
    _ = _ := by dsimp only [C]; ring

end OrientedLines
