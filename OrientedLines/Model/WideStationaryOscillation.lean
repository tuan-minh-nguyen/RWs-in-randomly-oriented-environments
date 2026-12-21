module

public import OrientedLines.Model.ReferenceStationaryIncrements

/-! # Cell oscillations of the two stationary fields in Step 4 of Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (p q : Axis → ℝ)
  (hd : d = 2 ∨ d = 3) (hS : ν ≤ S) (hp : ∑ j, p j^2 ≤ 1) (hq : ∑ j, q j^2 ≤ 1)

theorem memLp_stationary_flux (x : Lattice) (i : Axis) :
    MemLp (fun ω => (dyadicReferencePair d l (l+n) hs hν p q ω).2 x i) 2 (environmentLaw d) := by
  simp only [dyadicReferencePair,referencePair]
  refine MemLp.add ?_ (isLineForm_referenceFlux d hs hν p _ _ x i).memLp_two
  exact memLp_const _

include hd hS hp hq in
theorem wide_stationary_oscillation (Q : Box 3) (hQ : ∀ j, Q.size j = 2^l) :
    let F := cellFluctuation (normalizedStationaryGradient d hs hν l n p q) Q
    let G := cellFluctuation (fun ω => (dyadicReferencePair d l (l+n) hs hν p q ω).2) Q
    let t := meanStepT d S ν
    (∫ ω, Q.edgeInner (F ω) (F ω) ∂environmentLaw d) ≤ 36 * ν * t / S ∧
    (∫ ω, Q.edgeInner (G ω) (G ω) ∂environmentLaw d) / ν ≤ 1800 * t := by
  intro F G t
  have hV := Q.volume_pos_iff.mpr fun i => by rw [hQ]; positivity
  constructor
  · refine (Q.integral_wide_variance_le hV _
      (memLp_normalizedStationaryGradient d hs hν l n p q)
      (fun _ => 24 * ν * t / S) (fun j x hx y hy =>
        stationary_gradient_increment_le d hs hν l n p q hd hS Q hQ
          (Q.mem_edgeSet_iff.mp hx).1 (Q.mem_edgeSet_iff.mp hy).1 hq j)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  · rw [div_le_iff₀ hν]
    refine (Q.integral_wide_variance_le hV _
      (memLp_stationary_flux d hs hν l n p q)
      (fun _ => 1200 * t * ν) (fun j x hx y hy =>
        stationary_flux_increment_le d hs hν l n p q hd hS Q hQ
          (Q.mem_edgeSet_iff.mp hx).1 (Q.mem_edgeSet_iff.mp hy).1 hp j)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring

variable {U : Box 3}

include hd hS hp hq in
theorem wide_stationary_oscillation_sum (P : Partition U) (hU : 0 < U.volume)
    (hQ : ∀ k j, (P.cell k).size j = 2^l) :
    let F := normalizedStationaryGradient d hs hν l n p q
    let G := fun ω => (dyadicReferencePair d l (l+n) hs hν p q ω).2
    let t := meanStepT d S ν
    cellSecondMoment P (cellFluctuation F) ≤ 36 * ν * t / S ∧
    cellSecondMoment P (cellFluctuation G) / ν ≤ 1800 * t := by
  intro F G t
  have h k := wide_stationary_oscillation d hs hν l n p q hd hS hp hq (P.cell k) (hQ k)
  constructor
  · refine (Finset.sum_le_sum (s:=univ) fun k _ => mul_le_mul_of_nonneg_left
      (h k).1 (by positivity : 0 ≤ ((P.cell k).volume:ℝ)/U.volume)).trans_eq ?_
    rw [← Finset.sum_mul,partition_volume_ratios P hU,one_mul]
  · unfold cellSecondMoment
    rw [Finset.sum_div]
    simp_rw [mul_div_assoc]
    refine (Finset.sum_le_sum (s:=univ) fun k _ => mul_le_mul_of_nonneg_left
      (h k).2 (by positivity : 0 ≤ ((P.cell k).volume:ℝ)/U.volume)).trans_eq ?_
    rw [← Finset.sum_mul,partition_volume_ratios P hU,one_mul]

end OrientedLines
