module

public import OrientedLines.Model.WideGradientForms

/-! # Moment bounds for the face averages in the reference datum -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

namespace LocalQuadratic
local notation "μ" => environmentLaw dfix

private theorem norm_avg (f g : Environment dfix → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {B : ℝ} (h₁ : lpNorm f 2 μ ≤ B) (h₂ : lpNorm g 2 μ ≤ B) :
    MemLp (fun ω => (f ω + g ω)/2) 2 μ ∧ lpNorm (fun ω => (f ω + g ω)/2) 2 μ ≤ B := by
  rw [show (fun ω => (f ω + g ω)/2) = fun ω => (1/2:ℝ)*(f+g) ω from
    funext fun ω => by rw [Pi.add_apply]; ring]
  refine ⟨(hf.add hg).const_mul _,?_⟩
  rw [norm_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [h₁,h₂,lpNorm_add_le (g:=g) hf (by norm_num)]

theorem face_norm (s : Axis → ℝ) (hs : ∀ j, 1 ≤ s j)
    (F : Environment dfix → Box.EdgeField 3) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ x j, MemLp (fun ω => F ω x j) 2 μ)
    (h : ∀ x j, lpNorm (fun ω => F ω x j) 2 μ ≤ B)
    (i : Axis ⊕ Axis) (f : Lattice × Axis × Axis) :
    lpNorm (fun ω => face s (F ω) i f) 2 μ ≤ 2*B := by
  cases i with
  | inl j =>
    change lpNorm (0 : Environment dfix → ℝ) 2 μ ≤ 2*B
    simpa using (show 0 ≤ 2*B by positivity)
  | inr j =>
    obtain ⟨x,k,l⟩ := f
    let E := constField (Pi.single j (1:ℝ))
    let A := fun ω => faceA (F ω) x k l
    let D := fun ω => faceB (F ω) x k l
    have hA : MemLp A 2 μ ∧ lpNorm A 2 μ ≤ B :=
      norm_avg _ _ (hm x k) (hm (x+unit l) k) (h x k) (h (x+unit l) k)
    have hD : MemLp D 2 μ ∧ lpNorm D 2 μ ≤ B :=
      norm_avg _ _ (hm x l) (hm (x+unit k) l) (h x l) (h (x+unit k) l)
    have he (j' : Axis) : |E x j'| ≤ 1 := by
      simp only [E,constField,Pi.single_apply]
      split <;> norm_num
    have ha : |faceA E x k l| ≤ 1 := by
      rw [faceA,show E (x+unit l) k = E x k from rfl,add_self_div_two]
      exact he k
    have hd : |faceB E x k l| ≤ 1 := by
      rw [faceB,show E (x+unit k) l = E x l from rfl,add_self_div_two]
      exact he l
    have hc : |-(s j)⁻¹| ≤ 1 := by
      rw [abs_neg,abs_inv,abs_of_pos (lt_of_lt_of_le zero_lt_one (hs j))]
      exact inv_le_one_of_one_le₀ (hs j)
    let u := fun ω => faceA E x k l * D ω
    let v := fun ω => faceB E x k l * A ω
    change lpNorm (fun ω => -(s j)⁻¹ * (u-v) ω) 2 μ ≤ 2*B
    rw [norm_mul,two_mul]
    refine (mul_le_of_le_one_left lpNorm_nonneg hc).trans ?_
    refine (lpNorm_sub_le (hD.1.const_mul (faceA E x k l)) (g:=v) (by norm_num)).trans ?_
    unfold v
    rw [norm_mul,norm_mul]
    exact add_le_add ((mul_le_of_le_one_left lpNorm_nonneg ha).trans hD.2)
      ((mul_le_of_le_one_left lpNorm_nonneg hd).trans hA.2)

theorem face_sub (s : Axis → ℝ) (F G : Box.EdgeField 3)
    (i : Axis ⊕ Axis) (f : Lattice × Axis × Axis) :
    face s F i f - face s G i f = face s (F-G) i f := by
  cases i <;> simp only [face,Sum.elim_inl,Sum.elim_inr,faceA,faceB,Pi.sub_apply] <;> ring

theorem face_const_le (d : ℕ) (s P : Axis → ℝ) (hs : ∀ j, 1 ≤ s j) (hp : ∀ j, |P j| ≤ 1)
    (i : Axis ⊕ Axis) (f : Lattice × Axis × Axis) :
    |face s (constField P) i f| ≤ 2 := by
  have hh := face_norm s hs (fun _ : Environment d => constField P) zero_le_one
    (fun _ _ => memLp_const _) (fun _ j => by
      change lpNorm (fun _ => P j) 2 (environmentLaw d) ≤ 1
      simpa [lpNorm_const,Real.norm_eq_abs] using hp j) i f
  simpa [lpNorm_const,Real.norm_eq_abs] using hh

theorem centered_face_norm (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (U Q : Box 3)
    (p q : Axis → ℝ) (hv : 3 ≤ ν) (hS : ν ≤ S) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x j, lpNorm (fun ω => (referenceTrialPair d U l (l+n) hs hν p q ω).1 x j -
          referenceGradientData d S ν p j) 2 (environmentLaw d) ≤ B)
    (i : Axis ⊕ Axis) (f : ↥Q.plaquettes) :
    lpNorm (referenceForms Q d hs hν l n U p q (.inr (.inr (i,f)))) 2 (environmentLaw d) ≤ 2*B := by
  let s := fun j => Real.sqrt (lineWeights d S ν j)
  have ha (j : Axis) : 1 ≤ s j := Real.one_le_sqrt.mpr (by unfold lineWeights; split <;> linarith)
  let F := fun ω => (referenceTrialPair d U l (l+n) hs hν p q ω).1
  let P := constField (referenceGradientData d S ν p)
  change lpNorm (fun ω => face s (F ω) i f.val - face s P i f.val) 2 (environmentLaw d) ≤ _
  simp_rw [face_sub]
  exact face_norm s ha (fun ω => F ω - P) hB
    (fun x j => (trial_gradient_affine d U hs hν l n p q x j).memLp_two) h i f.val

theorem abs_referenceFace_le (d : ℕ) (Q : Box 3) (p : Axis → ℝ)
    (hv : 3 ≤ ν) (hS : ν ≤ S) (hp : ∀ j, |p j| ≤ 1) (i : Axis ⊕ Axis) (f : ↥Q.plaquettes) :
    |referenceFace Q d (S:=S) (ν:=ν) p i f| ≤ 2 := by
  have ha (j : Axis) : 1 ≤ Real.sqrt (lineWeights d S ν j) :=
    Real.one_le_sqrt.mpr (by unfold lineWeights; split <;> linarith)
  refine face_const_le d _ _ ha ?_ i f.val
  intro j
  rw [referenceGradientData,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_iff₀ (zero_lt_one.trans_le (ha j))).mpr (by rw [one_mul]; exact (hp j).trans (ha j))

end LocalQuadratic
end OrientedLines
