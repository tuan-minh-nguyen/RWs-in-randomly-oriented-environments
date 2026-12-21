module

public import OrientedLines.Model.WideCellForms

/-! # Polynomial representation of the reference datum in Step 5 of Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

namespace LocalQuadratic

variable (Q : Box 3)

/-- The total weight remains bounded as the number of faces grows. -/
theorem weight_sum_le (hQ : 0 < Q.volume) : ∑ f, |weight Q f| ≤ 72 := by
  have hv : 0 < (Q.volume:ℝ) := by exact_mod_cast hQ
  have hw (x : Lattice) (i j : Axis) : |Q.plaquetteWeight x i j| ≤ 1 := by
    unfold Box.plaquetteWeight
    rw [abs_of_nonneg (Finset.prod_nonneg fun k _ => (Q.faceWeight_pos x k).le)]
    refine Finset.prod_le_one (fun k _ => (Q.faceWeight_pos x k).le) ?_
    intro k _
    unfold Box.faceWeight
    split <;> norm_num
  calc
    _ ≤ ∑ _ : ↥Q.plaquettes, 1 / (Q.volume:ℝ) := by
      apply Finset.sum_le_sum
      intro f _
      rw [weight,abs_div,abs_of_pos hv]
      exact div_le_div_of_nonneg_right (hw _ _ _) hv.le
    _ ≤ 72 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
        ← mul_div_assoc,mul_one,div_le_iff₀ hv]
      exact_mod_cast card_plaquettes_le_volume Q (Q.volume_pos_iff.mp hQ)

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (U : Box 3) (p q : Axis → ℝ)

/-- We normalize each linear form by its standard deviation. -/
noncomputable def referenceScale (k : Index (↥Q.plaquettes)) : ℝ :=
  Real.sqrt (∫ ω, (referenceForms Q d hs hν l n U p q k ω)^2 ∂environmentLaw d)

end LocalQuadratic

open LocalQuadratic MvPolynomial

/-- All entries of c_Q are polynomials of degree at most two in one finite
family of linear forms. The coefficient bound retains the variances of
the individual forms and the normalized plaquette weights. -/
theorem wide_local_polynomial (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ)
    (U : Box 3) (p q : Axis → ℝ) (Q : Box 3) (hQ : 0 < Q.volume) :
    let b := Sum.elim p q
    let a := referenceFace Q d (S:=S) (ν:=ν) p
    let r := referenceScale Q d hs hν l n U p q
    let P := polynomial b (weight Q) a r
    (∀ i, (P i).totalDegree ≤ 2) ∧
    (∀ i, coeffAbsSum (P i) ≤ coefficientBound b (weight Q) a r i) ∧
    ∃ v : LocalQuadratic.Index (↥Q.plaquettes) → lp (fun _ : LineIndex d => ℝ) 2,
      (∀ k, ‖v k‖^2 ≤ 1) ∧
      (∀ k, (r k = 0 → v k = 0) ∧ ∀ᵐ ω ∂environmentLaw d,
        referenceForms Q d hs hν l n U p q k ω = r k * lineField d (v k) ω) ∧
      ∀ᵐ ω ∂environmentLaw d,
        cellDatum (referenceLocalGradient d hs hν l n U p q)
          (referenceLocalResidual d hs hν l n U p q) Q ω =
            fun i => eval (fun k => lineField d (v k) ω) (P i) := by
  intro b a r P
  refine ⟨LocalQuadratic.degree _ _ _ _, coeff_le _ _ _ _ (fun k => Real.sqrt_nonneg _),?_⟩
  obtain ⟨v,hv,ht,he⟩ := realize b (weight Q) a r _ (referenceForms_linear Q d hs hν l n U p q hQ)
    (fun k => le_rfl)
  refine ⟨v,hv,ht,?_⟩
  filter_upwards [he] with ω hω
  funext i
  exact (reference_expansion Q d hs hν l n U p q ω i).trans (hω i).symm

end OrientedLines
