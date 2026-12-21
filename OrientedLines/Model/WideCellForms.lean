module

public import OrientedLines.Model.WideFluxForms
public import OrientedLines.Model.LocalQuadratic

/-! # The linear forms in the six entries of the local datum -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

namespace LocalQuadratic

local notation "I" => Axis ⊕ Axis
variable (Q : Box 3)

noncomputable def weight (f : ↥Q.plaquettes) : ℝ :=
  Q.plaquetteWeight f.val.1 f.val.2.1 f.val.2.2 / Q.volume

/-- The signed contribution of a face to the second mean in (local.data),
before multiplication by the stream and the weight. -/
noncomputable def face (s : Axis → ℝ) (F : Box.EdgeField 3) (i : I)
    (f : Lattice × Axis × Axis) : ℝ :=
  Sum.elim (fun _ => 0) (fun j =>
    let E := constField (Pi.single j (1:ℝ))
    (-(s j)⁻¹) * (faceA E f.1 f.2.1 f.2.2 * faceB F f.1 f.2.1 f.2.2 -
      faceB E f.1 f.2.1 f.2.2 * faceA F f.1 f.2.1 f.2.2)) i

theorem mean_stream (κ : Lattice → Axis → Axis → ℝ) (s : Axis → ℝ)
    (F : Box.EdgeField 3) (j : Axis) :
    -(s j)⁻¹ * Q.edgeMean (Q.streamOp κ F) j =
      ∑ f : ↥Q.plaquettes, weight Q f * κ f.val.1 f.val.2.1 f.val.2.2 *
        face s F (.inr j) f.val := by
  have hm : Q.edgeMean (Q.streamOp κ F) j =
      Q.streamForm κ (constField (Pi.single j 1)) F := by
    rw [← Q.edgeInner_streamOp,Q.edgeInner_comm,Q.edgeInner_constField]
    simp [Pi.single_apply]
  rw [hm,Box.streamForm,Finset.sum_div,Finset.sum_subtype Q.plaquettes (fun _ => Iff.rfl),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  simp only [face,Sum.elim_inr,weight]
  ring

theorem centered_face (s P : Axis → ℝ) (F : Environment dfix → Box.EdgeField 3)
    (hF : ∀ x j, IsLineForm (fun ω => F ω x j - P j)) (i : I) (f : Lattice × Axis × Axis) :
    IsLineForm (fun ω => face s (F ω) i f - face s (constField P) i f) := by
  cases i with
  | inl j => simpa only [face,Sum.elim_inl,sub_zero] using (IsLineForm.zero (dfix:=dfix))
  | inr j =>
    obtain ⟨x,k,l⟩ := f
    let E := constField (Pi.single j (1:ℝ))
    have ha := ((hF x k).add (hF (x+unit l) k)).const_mul (1/2)
    have hb := ((hF x l).add (hF (x+unit k) l)).const_mul (1/2)
    convert ((hb.const_mul (faceA E x k l)).sub (ha.const_mul (faceB E x k l))).const_mul
      (-(s j)⁻¹) using 1
    funext ω
    simp only [face,Sum.elim_inr,faceA,faceB,E,constField]
    ring

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (U : Box 3) (p q : Axis → ℝ)

noncomputable def referenceFace (i : I) (f : ↥Q.plaquettes) : ℝ :=
  face (fun j => Real.sqrt (lineWeights d S ν j))
    (constField (referenceGradientData d S ν p)) i f.val

noncomputable def referenceForms : Index (↥Q.plaquettes) → Environment d → ℝ :=
  let s := fun j => Real.sqrt (lineWeights d S ν j)
  let z := referenceTrialPair d U l (l+n) hs hν p q
  let κ := multiplierPlaquette (referenceStream d hs hν l n)
  Sum.elim (fun i ω => Sum.elim
    (fun j => s j * Q.edgeMean (z ω).1 j - p j)
    (fun j => (s j)⁻¹ * Q.edgeMean (z ω).2 j - q j) i)
    (Sum.elim (fun f ω => κ ω f.val.1 f.val.2.1 f.val.2.2)
      (fun e ω => face s (z ω).1 e.1 e.2.val - referenceFace Q d (S:=S) (ν:=ν) p e.1 e.2))

theorem referenceForms_linear (hQ : 0 < Q.volume) (k : Index (↥Q.plaquettes)) :
    IsLineForm (referenceForms Q d hs hν l n U p q k) := by
  let s := fun j => Real.sqrt (lineWeights d S ν j)
  let z := referenceTrialPair d U l (l+n) hs hν p q
  have h (j : Axis) : s j ≠ 0 := (Real.sqrt_pos.2 (lineWeights_pos d hs hν j)).ne'
  rcases k with (j|j)|(f|⟨i,f⟩)
  · have ht := (isLineForm_centered Q (fun ω => (z ω).1) hQ
      (referenceGradientData d S ν p) (trial_gradient_affine d U hs hν l n p q)).1 j
    change IsLineForm (fun ω => s j * Q.edgeMean (z ω).1 j - p j)
    simpa only [referenceGradientData,mul_sub,show s j * (p j /
      Real.sqrt (lineWeights d S ν j)) = p j from mul_div_cancel₀ _ (h j)] using ht.const_mul (s j)
  · have ht := (isLineForm_centered Q (fun ω => (z ω).2) hQ
      (fun j => s j*q j) (trial_flux_affine d U hs hν l n p q)).1 j
    change IsLineForm (fun ω => (s j)⁻¹ * Q.edgeMean (z ω).2 j - q j)
    simpa only [mul_sub,inv_mul_cancel_left₀ (h j)] using ht.const_mul (s j)⁻¹
  · exact isLineForm_multiplierPlaquette (referenceStream d hs hν l n) f.val.1 f.val.2.1 f.val.2.2
  · exact centered_face s (referenceGradientData d S ν p) (fun ω => (z ω).1)
      (trial_gradient_affine d U hs hν l n p q) i f.val

/-- The expansion is pointwise for the chosen representatives. -/
theorem reference_expansion (ω : Environment d) (i : I) :
    let T := referenceForms Q d hs hν l n U p q
    let a := referenceFace Q d (S:=S) (ν:=ν) p
    cellDatum (referenceLocalGradient d hs hν l n U p q)
      (referenceLocalResidual d hs hν l n U p q) Q ω i =
        Sum.elim p q i + T (.inl i) ω +
          ∑ f, weight Q f * T (.inr (.inl f)) ω * (a i f + T (.inr (.inr (i,f))) ω) := by
  intro T a
  rw [reference_local_data_eq]
  let s := fun j => Real.sqrt (lineWeights d S ν j)
  let z := referenceTrialPair d U l (l+n) hs hν p q ω
  let κ := multiplierPlaquette (referenceStream d hs hν l n) ω
  cases i with
  | inl j =>
    simp only [a,T,referenceForms,Sum.elim_inl,Sum.elim_inr,add_sub_cancel,
      referenceFace,face,mul_zero,Finset.sum_const_zero,add_zero]
  | inr j =>
    simp only [a,T,referenceForms,Sum.elim_inl,Sum.elim_inr,add_sub_cancel,Q.edgeMean_sub]
    rw [← mean_stream Q κ s z.1 j]
    change (s j)⁻¹ * (Q.edgeMean z.2 j - Q.edgeMean (Q.streamOp κ z.1) j) =
      (s j)⁻¹ * Q.edgeMean z.2 j + -(s j)⁻¹ * Q.edgeMean (Q.streamOp κ z.1) j
    ring

end LocalQuadratic
end OrientedLines
