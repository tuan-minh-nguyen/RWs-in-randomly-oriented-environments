module

public import OrientedLines.Model.ReferenceEnergy
public import OrientedLines.Model.DyadicReference

/-! # The stationary reference energy estimate (referr) of Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

theorem referenceMatrix_expansion (d : ℕ) {b : ℝ} (hb : 0 ≤ b) (p q : Axis → ℝ) :
    let P := ∑ i : OrientedAxis d, (p i.1)^2
    let Q := ∑ i : OrientedAxis d, (q i.1)^2
    Sum.elim p q ⬝ᵥ (referenceMatrix d b *ᵥ Sum.elim p q) =
      (∑ j, p j^2) + (∑ j, q j^2) + b*P - b*Q + b^2/(1+b)*Q := by
  let w := lineWeights d (1+b) 1
  have hd (j : Axis) : w j * (p j)^2 = p j^2 + b * (if j.val < d then p j^2 else 0) := by
    unfold w lineWeights
    split <;> ring
  have hi (j : Axis) : (w j)⁻¹ * (q j)^2 =
      q j^2 - b * (if j.val < d then q j^2 else 0) +
      b^2/(1+b) * (if j.val < d then q j^2 else 0) := by
    unfold w lineWeights
    split
    · field_simp
      ring
    · ring
  have he (u : Axis → ℝ) : (∑ i : OrientedAxis d, (u i.1)^2) =
      ∑ j, if j.val < d then u j^2 else 0 := by
    rw [← Finset.sum_subtype (univ.filter fun j : Axis => j.val < d)
      (by simp) (fun j => u j^2),Finset.sum_filter]
  dsimp only
  rw [dot_referenceMatrix,he p,he q]
  dsimp only [w] at hd hi
  simp only [hd,hi,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

private theorem stationary_energy_error_bound {b e P Q x y W : ℝ}
    (hb : 0 ≤ b) (he : 0 ≤ e) (he' : e ≤ 1) (hQ : 0 ≤ Q) (hQ' : Q ≤ 1)
    (hx : 0 ≤ x-b*P ∧ x-b*P ≤ e) (hy : 0 ≤ y-b*Q ∧ y-b*Q ≤ e)
    (hW : 0 ≤ W ∧ W ≤ 27*(Real.pi^2*b)*y) :
    |x-y+W-(b*P-b*Q+b^2/(1+b)*Q)| ≤ 900*(b^2+e) := by
  have h₁ : b^2/(1+b)*Q ≤ b^2 := by
    refine (mul_le_of_le_one_right (by positivity : 0 ≤ b^2/(1+b)) hQ').trans ?_
    exact div_le_self (sq_nonneg _) (by linarith)
  have h₂ : 0 ≤ b^2/(1+b)*Q := by positivity
  have hy' : y ≤ b+e := by linarith [hy.2,mul_le_of_le_one_right hb hQ']
  have hy₀ : 0 ≤ y := by linarith [hy.1,mul_nonneg hb hQ]
  have h₃ : W ≤ 27*((4:ℝ)^2*b)*(b+e) := by
    refine hW.2.trans ?_
    gcongr
    exact Real.pi_lt_four.le
  have h₄ : b*e ≤ b^2+e := by
    nlinarith [sq_nonneg (b-e),mul_le_of_le_one_right he he']
  apply abs_le.mpr
  constructor
  · linarith [hW.1,hx.1,hy.2,sq_nonneg b]
  · linarith [hx.2,hy.1,sq_nonneg b]

/-- Equation (referr). The bound is uniform in the gap n between the
two dyadic lengths, including n = 0. -/
theorem reference_energy_error (d : ℕ) (hd : d = 2 ∨ d = 3)
    (hs : 0 < S) (hν : 0 < ν) (hv : 3 ≤ ν) (hS : ν ≤ S)
    (l n : ℕ) (p q : Axis → ℝ) (hp : (∑ j, p j^2) ≤ 1) (hq : (∑ j, q j^2) ≤ 1) :
    let b := meanStepB d S ν n
    let c := Sum.elim p q
    |stationaryReferenceEnergy d hs hν l n p q - c ⬝ᵥ (referenceMatrix d b *ᵥ c)| ≤
      900 * (b^2 + ((2:ℝ)^l)⁻¹^2) := by
  intro b c
  have hb := meanStepB_nonneg d n hv hS
  have he : ((2:ℝ)^l)⁻¹^2 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have h := stationary_energy_error_bound hb (sq_nonneg _) he (by positivity)
    ((oriented_sum_sq_le d q).trans hq)
    (referenceGradEnergy_error d hs hν l n p hd hv hS hp)
    (referenceGradEnergy_error d hs hν l n q hd hv hS hq)
    (referenceStreamEnergy_bounds d hs hν l n q hd)
  unfold b c
  rw [stationaryReferenceEnergy_eq d hs hν l n p q hd,referenceMatrix_expansion d hb]
  convert h using 2
  ring

end OrientedLines
