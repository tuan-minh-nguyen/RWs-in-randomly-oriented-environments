module

public import OrientedLines.Model.WideCellScale

/-! # A volume-weighted coefficient bound for Step 5 of Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

open MvPolynomial

namespace LocalQuadratic

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (U : Box 3) (p q : Axis → ℝ)

/-- We retain the identities for the normalized forms, including those of
zero variance, so that their frequency support can be checked separately. -/
def HasScaledPolynomial (Q : Box 3) (m : ℝ) : Prop :=
  let r := referenceScale Q d hs hν l n U p q
  let X := cellDatum (referenceLocalGradient d hs hν l n U p q)
    (referenceLocalResidual d hs hν l n U p q) Q
  0 < m ∧ ∃ (v : Index (↥Q.plaquettes) → lp (fun _ : LineIndex d => ℝ) 2)
      (P : (Axis ⊕ Axis) → MvPolynomial (Index (↥Q.plaquettes)) ℝ),
    (∀ k, ‖v k‖^2 ≤ 1) ∧
    (∀ k, (r k = 0 → v k = 0) ∧ ∀ᵐ ω ∂environmentLaw d,
      referenceForms Q d hs hν l n U p q k ω = r k * lineField d (v k) ω) ∧
    (∀ i, (P i).totalDegree ≤ 2) ∧ (∀ i, coeffAbsSum (P i) ≤ S^3) ∧
    ∀ᵐ ω ∂environmentLaw d, ∀ i, X ω i = m * eval (fun k => lineField d (v k) ω) (P i)

theorem scaled_polynomial (hd : d = 2 ∨ d = 3) (hv : 3 ≤ ν) (hS : ν ≤ S)
    (hb : meanStepB d S ν n ≤ 1) (hp : ∑ j, p j^2 ≤ 1) (hq : ∑ j, q j^2 ≤ 1)
    {B A : ℝ} (hB : 0 ≤ B) (hA : 0 < A)
    (hg : ∀ x j, lpNorm (fun ω => (referenceTrialPair d U l (l+n) hs hν p q ω).1 x j -
      referenceGradientData d S ν p j) 2 (environmentLaw d) ≤ B)
    (hBA : 1+72*(Real.pi*S)*(4+2*B) ≤ A*S^3) (Q : Box 3) (hQ : 0 < Q.volume) :
    let X := cellDatum (referenceLocalGradient d hs hν l n U p q)
      (referenceLocalResidual d hs hν l n U p q) Q
    HasScaledPolynomial d hs hν l n U p q Q (cellScale A X) := by
  classical
  intro X
  let P := polynomial (Sum.elim p q) (weight Q) (referenceFace Q d (S:=S) (ν:=ν) p)
    (referenceScale Q d hs hν l n U p q)
  obtain ⟨hdeg,hc,v,hv',ht,he⟩ := wide_local_polynomial d hs hν l n U p q Q hQ
  have h (i : Axis ⊕ Axis) : MemLp (fun ω => X ω i) 2 (environmentLaw d) ∧
      coeffAbsSum (P i) ≤ lpNorm (fun ω => X ω i) 2 (environmentLaw d) + A*S^3 := by
    obtain ⟨hm,hi⟩ := reference_coefficient_le d hs hν l n U p q hd hv hS hb hp hq hB hg Q hQ i
    exact ⟨hm,(hc i).trans (hi.trans (add_le_add le_rfl hBA))⟩
  obtain ⟨hm,hd',hc',he'⟩ := normalize_polynomial hA (one_le_pow₀ (by linarith : 1 ≤ S) (n:=3))
    X P hdeg h
  refine ⟨hm,v,fun i => C (cellScale A X)⁻¹ * P i,hv',ht,hd',hc',?_⟩
  filter_upwards [he] with ω hω
  intro i
  exact (congrFun hω i).trans (he' _ i)

end LocalQuadratic

open LocalQuadratic

/-- The normalized polynomial on each cell has absolute coefficient sum at
most S³. The deterministic factors restoring the original data have uniformly
bounded volume-weighted mean square. -/
theorem wide_local_coefficients (d : ℕ) (hd : d = 2 ∨ d = 3) (c₀ C₀ : ℝ) (hc : 0 < c₀) :
    ∃ A K : ℝ, 0 < A ∧ 0 < K ∧ ∀ (U : Box 3) (P : Partition U) (l n : ℕ),
      (∀ i, U.size i = 2^(l+n)) → (∀ k i, (P.cell k).size i = 2^l) →
      ∀ {S ν : ℝ} (hs : 0 < S) (hν : 0 < ν), 3 ≤ ν → ν ≤ S →
      max ((2/c₀)^2) (16^4) ≤ S → dyadicRange d c₀ C₀ S ν l →
      (n:ℝ)*Real.log 2 ≤ wideGap d S → ∀ p q : Axis → ℝ,
      (∑ j, p j^2) + (∑ j, q j^2) ≤ 1 →
      let F := referenceLocalGradient d hs hν l n U p q
      let G := referenceLocalResidual d hs hν l n U p q
      let m := fun k => cellScale A (cellDatum F G (P.cell k))
      (∀ k, HasScaledPolynomial d hs hν l n U p q (P.cell k) (m k)) ∧
        (∑ k : P.Index, ((P.cell k).volume:ℝ)/U.volume * m k^2) ≤ K := by
  obtain ⟨D,hD,hg⟩ := centered_gradient_norm d hd
  obtain ⟨A,hA,hscale⟩ := exists_scale_constant d hD
  obtain ⟨K,hK,h⟩ := wide_local_square d hd c₀ C₀ hc
  refine ⟨A,2*A^2+2*(2+2*K),hA,by positivity,?_⟩
  intro U P l n hn hQ s v hs hv hv₃ hS hlarge hR hh p q hpq F G m
  have hU := U.volume_pos_iff.mpr fun i => by rw [hn]; positivity
  have hp := le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg (q j))) hpq
  have hq := le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg (p j))) hpq
  have hb := meanStepB_le_one_of_wide d hv₃ hS (max_le_iff.mp hlarge).2 hh
  refine ⟨fun k => scaled_polynomial d hs hv l n U p q hd hv₃ hS hb hp hq
    (by positivity : 0 ≤ D*n) hA (hg U l n hs hv hv₃ hS p q hq)
    (hscale (by linarith : 1 ≤ s) n hh) (P.cell k) (P.cell_volume_pos k),?_⟩
  obtain ⟨hj,_,he⟩ := h U P l n hn hQ hs hv hv₃ hS hlarge hR hh p q hpq
  exact (partition_scale_sq_le P hU A F G).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hj.trans he) (by norm_num)))

end OrientedLines
