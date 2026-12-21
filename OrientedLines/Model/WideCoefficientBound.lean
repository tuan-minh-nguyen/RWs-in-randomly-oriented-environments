module

public import OrientedLines.Model.WideFaceForms

/-! # Absolute coefficients and the second moment of a reference datum -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

namespace LocalQuadratic

local notation "μ" => environmentLaw dfix
local notation "I" => Axis ⊕ Axis

theorem coefficientBound_le {J : Type} [Fintype J] (b : I → ℝ) (w : J → ℝ)
    (a : I → J → ℝ) (T : Index J → Environment dfix → ℝ) (hT : ∀ k, IsLineForm (T k))
    (r : Index J → ℝ) (hr : ∀ k, r k = lpNorm (T k) 2 μ)
    {V B : ℝ} (hv : 0 ≤ V) (hb : 0 ≤ B) (hw : ∑ f, |w f| ≤ 72)
    (i : I) (hi : |b i| ≤ 1) (ha : ∀ f, |a i f| ≤ 2)
    (hV : ∀ f, lpNorm (T (.inr (.inl f))) 2 μ ≤ V)
    (hB : ∀ f, lpNorm (T (.inr (.inr (i,f)))) 2 μ ≤ 2*B)
    (X : Environment dfix → ℝ)
    (he : ∀ ω, X ω = b i + T (.inl i) ω +
      ∑ f, w f * T (.inr (.inl f)) ω * (a i f + T (.inr (.inr (i,f))) ω)) :
    MemLp X 2 μ ∧
      coefficientBound b w a r i ≤ lpNorm X 2 μ + (1+72*V*(4+2*B)) := by
  obtain ⟨hm,h⟩ := linear_part_le (b i) w (a i) (T (.inl i))
    (fun f => T (.inr (.inl f))) (fun f => T (.inr (.inr (i,f))))
    (hT _) (fun _ => hT _) (fun _ => hT _) X he
  have hs : (∑ f, |w f| * lpNorm (T (.inr (.inl f))) 2 μ) ≤ 72*V := by
    refine (Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hV f) (abs_nonneg (w f))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hw hv
  have hs₁ : (∑ f, |w f| * lpNorm (T (.inr (.inl f))) 2 μ * |a i f|) ≤ 72*V*2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (ha f)
      (mul_nonneg (abs_nonneg _) lpNorm_nonneg)
  have hs₂ : (∑ f, |w f| * lpNorm (T (.inr (.inl f))) 2 μ *
      (|a i f| + lpNorm (T (.inr (.inr (i,f)))) 2 μ)) ≤ 72*V*(2+2*B) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 2+2*B))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (add_le_add (ha f) (hB f))
      (mul_nonneg (abs_nonneg _) lpNorm_nonneg)
  refine ⟨hm,?_⟩
  simp only [coefficientBound,hr]
  linarith only [hi,h,hs₁,hs₂]

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (U : Box 3) (p q : Axis → ℝ)

theorem stream_norm_le (hd : d = 2 ∨ d = 3) (hS : ν ≤ S) (hb : meanStepB d S ν n ≤ 1)
    (x : Lattice) (i j : Axis) :
    lpNorm (fun ω => multiplierPlaquette (referenceStream d hs hν l n) ω x i j) 2
      (environmentLaw d) ≤ Real.pi*S := by
  let m := referenceStream d hs hν l n
  let a := lineWeights d S ν
  let c := streamLineCoeffs m x i j
  have ha (k) : a k ≤ S := by unfold a lineWeights; split <;> first | assumption | exact le_rfl
  have he : (∫ ω, (multiplierPlaquette m ω x i j)^2 ∂environmentLaw d) = ‖c‖^2 := by
    rw [← integral_lineField_sq_eq]
    exact integral_congr_ae ((ae_lineField_streamLineCoeffs m x i j).symm.pow_const (2:ℕ))
  rw [norm_two (memLp_multiplierPlaquette m x i j),he]
  refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [mul_pow,sq S]
  have hpos := lineWeights_pos d hs hν
  refine le_trans (b:=Real.pi^2 * (a i*a j)) ((div_le_iff₀ (mul_pos (hpos i) (hpos j))).mp ?_) ?_
  · exact (reference_stream_coefficient_le d hs hν l n hd x i j).trans
      (mul_le_of_le_one_right (sq_nonneg _) hb)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul (ha i) (ha j) (hpos j).le hs.le) (sq_nonneg _)

private theorem unit_entry_le (p : Axis → ℝ) (hp : ∑ j, p j^2 ≤ 1) (j : Axis) : |p j| ≤ 1 := by
  have h := (Finset.single_le_sum (s:=Finset.univ) (f:=fun j => p j^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans hp
  nlinarith only [h,sq_abs (p j),sq_nonneg (|p j|-1)]

theorem reference_coefficient_le (hd : d = 2 ∨ d = 3) (hv : 3 ≤ ν) (hS : ν ≤ S)
    (hb : meanStepB d S ν n ≤ 1) (hp : ∑ j, p j^2 ≤ 1) (hq : ∑ j, q j^2 ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x j, lpNorm (fun ω => (referenceTrialPair d U l (l+n) hs hν p q ω).1 x j -
      referenceGradientData d S ν p j) 2 (environmentLaw d) ≤ B)
    (Q : Box 3) (hQ : 0 < Q.volume) (i : I) :
    let a := referenceFace Q d (S:=S) (ν:=ν) p
    let r := referenceScale Q d hs hν l n U p q
    let X := fun ω => cellDatum (referenceLocalGradient d hs hν l n U p q)
      (referenceLocalResidual d hs hν l n U p q) Q ω i
    MemLp X 2 (environmentLaw d) ∧
      coefficientBound (Sum.elim p q) (weight Q) a r i ≤
        lpNorm X 2 (environmentLaw d) + (1+72*(Real.pi*S)*(4+2*B)) := by
  intro a r X
  have ht := referenceForms_linear Q d hs hν l n U p q hQ
  have hi : |Sum.elim p q i| ≤ 1 := by
    cases i with
    | inl j => exact unit_entry_le p hp j
    | inr j => exact unit_entry_le q hq j
  exact coefficientBound_le _ _ _ _ ht r (fun k => (norm_two (ht k).memLp_two).symm)
    (by positivity) hB (weight_sum_le Q hQ) i hi
    (abs_referenceFace_le d Q p hv hS (unit_entry_le p hp) i)
    (fun f => stream_norm_le d hs hν l n hd hS hb f.val.1 f.val.2.1 f.val.2.2)
    (centered_face_norm d hs hν l n U Q p q hv hS hB hg i) X
    (fun ω => reference_expansion Q d hs hν l n U p q ω i)

end LocalQuadratic
end OrientedLines
