module

public import OrientedLines.Model.GeneralOscillation

/-! # The estimate (wide.oscillation) in Step 4 of Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

variable (d : ℕ) (U : Box 3) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (p q : Axis → ℝ)

theorem trial_gradient_affine (x : Lattice) (j : Axis) :
    IsLineForm (fun ω => (referenceTrialPair d U l (l+n) hs hν p q ω).1 x j -
      referenceGradientData d S ν p j) := by
  simp only [referenceTrialPair,referenceBoundaryPair,Pi.add_apply,constField,
    Finset.sum_apply,add_sub_cancel_left]
  exact IsLineForm.finset_sum _ _ (fun k _ =>
    isLineForm_referenceCutGradient d hs hν q U k x j)

theorem memLp_trial_flux (x : Lattice) (j : Axis) :
    MemLp (fun ω => (referenceTrialPair d U l (l+n) hs hν p q ω).2 x j) 2 (environmentLaw d) := by
  have h := (memLp_referenceDeltaFlux d hs hν l n U p q x j).add
    (memLp_stationary_flux d hs hν l n p q x j)
  simpa only [Pi.add_def,referenceDeltaFlux,Pi.sub_apply,sub_add_cancel] using h

private theorem sum_three_cell_bounds {ι : Type*} [Fintype ι] (w E X Y Z : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {A B t C D H : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 ≤ t)
    (h : ∀ i, E i ≤ A*(S/ν*X i) + 4*(Y i/ν) + B*(t*Z i))
    (hx : S/ν*(∑ i, w i*X i) ≤ C*t) (hy : (∑ i, w i*Y i)/ν ≤ D*t)
    (hz : (∑ i, w i*Z i) ≤ H) :
    (∑ i, w i*E i) ≤ (A*C+4*D+B*H)*t := by
  refine (Finset.sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)).trans ?_
  simp only [mul_add,Finset.sum_add_distrib]
  have he : ∀ i, w i * (A*(S/ν*X i)) = A*(S/ν*(w i*X i)) := by intro i; ring
  have hf : ∀ i, w i * (4*(Y i/ν)) = 4*((w i*Y i)/ν) := by intro i; ring
  have hg : ∀ i, w i * (B*(t*Z i)) = B*(t*(w i*Z i)) := by intro i; ring
  simp_rw [he,hf,hg,← Finset.mul_sum,← Finset.sum_div]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy (by norm_num))) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hz ht) hb)).trans_eq ?_
  ring

/-- The sum of E|E_Q|² over the partition is O(t) in the large-gap
range of Lemma 4.6. All fields are those of the admissible trial pair. -/
theorem wide_oscillation (d : ℕ) (hd : d = 2 ∨ d = 3) (c₀ C₀ : ℝ)
    (hc : 0 < c₀) (hC : 0 < C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : Box 3) (P : Partition Q) (l n : ℕ),
      (∀ i, Q.size i = 2^(l+n)) → (∀ k i, (P.cell k).size i = 2^l) →
      ∀ {s v : ℝ} (hs : 0 < s) (hv : 0 < v), 3 ≤ v → v ≤ s →
      max ((2/c₀)^2) (16^4) ≤ s → dyadicRange d c₀ C₀ s v l →
      Real.log s ≤ (n:ℝ)*Real.log 2 → (n:ℝ)*Real.log 2 ≤ wideGap d s →
      ∀ p q : Axis → ℝ, (∑ j, p j^2) + (∑ j, q j^2) ≤ 1 →
      let z := referenceTrialPair d Q l (l+n) hs hv p q
      let m₀ := dyadicMultipliers d hs hv l
      let m := referenceStream d hs hv l n
      (∑ k : P.Index, ((P.cell k).volume:ℝ)/Q.volume *
        ∫ ω, trialErrorSquare (P.cell k) v (multiplierPlaquette m₀ ω)
          (multiplierPlaquette m ω) (z ω).1 (z ω).2 ∂environmentLaw d) ≤ K*meanStepT d s v := by
  obtain ⟨C,h₁,hx⟩ := wide_trial_gradient_oscillation d
  obtain ⟨D,h₂,hy⟩ := wide_trial_flux_oscillation d
  obtain ⟨H,h₃,hz⟩ := wide_local_square d hd c₀ C₀ hc
  let A := 1+8*864*Real.pi^2+2*864*(10*Real.pi*C₀)
  let B := 8*864*12*2*Real.pi*Real.log 2
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  refine ⟨A*C+4*D+B*(2+2*H),by positivity,?_⟩
  intro Q P l n hn hQ s v hs hv hv₃ hS hlarge hR hgap hh p q hpq z m₀ m
  let F := fun ω => (z ω).1
  let G := fun ω => (z ω).2
  let W := weightedGradient (lineWeights d s v) F
  have hp := le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg (q j))) hpq
  have hq := le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg (p j))) hpq
  have ht : 0 < meanStepT d s v := by unfold meanStepT; split <;> positivity
  have hB := meanStepB_le_one_of_wide d hv₃ hS (max_le_iff.mp hlarge).2 hh
  have hi := hz Q P l n hn hQ hs hv hv₃ hS hlarge hR hh p q hpq
  have hZ : cellSecondMoment P (fun _ => W) ≤ 2+2*H :=
    (le_add_of_nonneg_right (cellSecondMoment_nonneg P _)).trans (hi.2.1.trans hi.2.2)
  refine sum_three_cell_bounds (fun k => ((P.cell k).volume:ℝ)/Q.volume) _
    (fun k => expectedEdgeSquare (P.cell k) (cellFluctuation W (P.cell k)))
    (fun k => expectedEdgeSquare (P.cell k) (cellFluctuation G (P.cell k)))
    (fun k => expectedEdgeSquare (P.cell k) W) (fun _ => by positivity)
    ha.le hb.le ht.le ?_ (hx Q P l n hn hQ hs hv hv₃ hS hd hgap p q hp hq)
    (hy Q P l n hn hQ hs hv hS hd p q hp hq) hZ
  intro k
  exact osc_general d hd hs hv hv₃ hS hC l n hR hB (P.cell k) (hQ k) F G _
    (trial_gradient_affine d Q hs hv l n p q) (memLp_trial_flux d Q hs hv l n p q)

end OrientedLines
