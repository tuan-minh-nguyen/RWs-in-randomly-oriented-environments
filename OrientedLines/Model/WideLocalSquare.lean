module

public import OrientedLines.Model.WideLocalData

/-! # Uniform second moments of the local data for Step 5 of Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

theorem referenceMatrix_unit_bounds (d : ℕ) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (p q : Axis → ℝ) (hc : (∑ j, p j^2) + (∑ j, q j^2) ≤ 1) :
    let c := Sum.elim p q
    0 ≤ c ⬝ᵥ (referenceMatrix d b *ᵥ c) ∧ c ⬝ᵥ (referenceMatrix d b *ᵥ c) ≤ 2 := by
  let w := lineWeights d (1+b) 1
  have hw (i : Axis) : 1 ≤ w i ∧ w i ≤ 2 := by
    unfold w lineWeights
    split <;> constructor <;> linarith
  dsimp only
  rw [dot_referenceMatrix]
  constructor
  · have hw₀ (i : Axis) : 0 ≤ w i := le_trans zero_le_one (hw i).1
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (sq_nonneg _))
      (Finset.sum_nonneg fun i _ => mul_nonneg (inv_nonneg.mpr (hw₀ i)) (sq_nonneg _))
  · have h := mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)
    rw [mul_add,Finset.mul_sum,Finset.mul_sum,mul_one] at h
    refine le_trans (add_le_add (Finset.sum_le_sum fun i _ => ?_)
      (Finset.sum_le_sum fun i _ => ?_)) h
    · exact mul_le_mul_of_nonneg_right (hw i).2 (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right
        ((inv_le_one_of_one_le₀ (hw i).1).trans (by norm_num)) (sq_nonneg _)

private theorem square_local_bound {z r t b K X : ℝ} (hz : 0 ≤ z ∧ z ≤ 2)
    (hr : 0 ≤ r) (hr' : r ≤ t) (ht : t ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (hk : 0 < K)
    (h : Real.sqrt X ≤ Real.sqrt (z + 900 * (b^2+r^2)) + K*Real.sqrt t) :
    X ≤ z + (900+86*K+K^2) * (b^2+Real.sqrt t) ∧
    z + (900+86*K+K^2) * (b^2+Real.sqrt t) ≤ 2 + 2*(900+86*K+K^2) := by
  have ht₀ := hr.trans hr'
  have ht' := Real.sqrt_le_one.mpr ht
  have hs : t ≤ Real.sqrt t := by
    nlinarith only [Real.sq_sqrt ht₀,mul_le_of_le_one_right (Real.sqrt_nonneg t) ht']
  have hr₂ : r^2 ≤ Real.sqrt t := (pow_le_of_le_one hr (hr'.trans ht) (by decide : 2 ≠ 0)).trans
    (hr'.trans hs)
  have hb₂ : b^2 ≤ 1 := pow_le_one₀ hb hb'
  let A := z+900*(b^2+r^2)
  have ha₀ : 0 ≤ A := add_nonneg hz.1 (by positivity)
  have ha : Real.sqrt A ≤ 43 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by
    unfold A
    linarith only [hz.2,hb₂,hr₂,ht']⟩
  constructor
  · have hh : X ≤ (Real.sqrt A + K*Real.sqrt t)^2 := (Real.sqrt_le_iff.mp h).2
    rw [add_sq,Real.sq_sqrt ha₀,mul_pow,Real.sq_sqrt ht₀] at hh
    have h₁ := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ K*Real.sqrt t)
    have h₂ := mul_le_mul_of_nonneg_left hs (sq_nonneg K)
    unfold A at hh h₁
    linarith only [hh,h₁,h₂,hr₂,show 0 ≤ K*b^2 by positivity,show 0 ≤ K^2*b^2 by positivity]
  · rw [mul_comm 2 (900+86*K+K^2)]
    exact add_le_add hz.2 (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- The squared estimate in Step 5 holds also for the sum of the two local
field energies before applying Jensen's inequality. -/
theorem wide_local_square (d : ℕ) (hd : d = 2 ∨ d = 3) (c₀ C₀ : ℝ) (hc : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Box 3) (P : Partition U) (l n : ℕ),
      (∀ i, U.size i = 2^(l+n)) → (∀ k i, (P.cell k).size i = 2^l) →
      ∀ {S ν : ℝ} (hs : 0 < S) (hν : 0 < ν), 3 ≤ ν → ν ≤ S →
      max ((2/c₀)^2) (16^4) ≤ S → dyadicRange d c₀ C₀ S ν l →
      (n:ℝ)*Real.log 2 ≤ wideGap d S → ∀ p q : Axis → ℝ,
      (∑ j, p j^2) + (∑ j, q j^2) ≤ 1 →
      let b := meanStepB d S ν n
      let c := Sum.elim p q
      let F := referenceLocalGradient d hs hν l n U p q
      let G := referenceLocalResidual d hs hν l n U p q
      let M := c ⬝ᵥ (referenceMatrix d b *ᵥ c) + C*(b^2 + Real.sqrt (meanStepT d S ν))
      cellDatumMoment P F G ≤ M ∧ cellSecondMoment P F + cellSecondMoment P G ≤ M ∧ M ≤ 2 + 2*C := by
  obtain ⟨K,hK,h⟩ := wide_local_data d hd c₀ C₀ hc
  refine ⟨900+86*K+K^2,by positivity,?_⟩
  intro U P l n hn hQ s v hs hv hv₃ hS hlarge hR hh p q hpq b c F G M
  have hp := le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg (q j))) hpq
  have hq := le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg (p j))) hpq
  have ht := (meanStepT_bounds hv₃ hS d).2.2
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hlarge
  have hr := inv_dyadic_le_meanStepT d hc hv₃ hS h₁ hR
  have hb := meanStepB_nonneg d n hv₃ hS
  have hb' := meanStepB_le_one_of_wide d hv₃ hS h₂ hh
  have hz := referenceMatrix_unit_bounds d hb hb' p q hpq
  obtain ⟨hj,he⟩ := h U P l n hn hQ hs hv hv₃ hS hlarge hR hh p q hp hq
  exact ⟨(square_local_bound hz (by positivity) hr ht hb hb' hK (hj.trans he)).1,
    square_local_bound hz (by positivity) hr ht hb hb' hK he⟩

end OrientedLines
