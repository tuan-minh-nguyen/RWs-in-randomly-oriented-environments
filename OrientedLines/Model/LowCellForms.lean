module

public import OrientedLines.Model.LowReferenceTrial

/-! # Fourier support of the normalized local datum -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

variable {R S ν : ℝ}

theorem IsLowLineForm.centered_mean (Q : Box 3) (F : Environment dfix → Box.EdgeField 3)
    (hQ : 0 < Q.volume) (c : Axis → ℝ)
    (hc : ∀ x i, IsLowLineForm R (fun ω => F ω x i - c i)) (i : Axis) :
    IsLowLineForm R (fun ω => Q.edgeMean (F ω) i - c i) := by
  have he : Q.edgeMean (constField c) i = c i :=
    Q.edgeMean_of_const (Q.volume_pos_iff.mp hQ) i (fun _ => rfl)
  have hm := IsLowLineForm.edgeMean Q (fun ω => F ω - constField c) hc i
  simpa only [Q.edgeMean_sub,he] using hm

namespace LocalQuadratic
local notation "I" => Axis ⊕ Axis

theorem centered_face_low (s P : Axis → ℝ) (F : Environment dfix → Box.EdgeField 3)
    (hF : ∀ x j, IsLowLineForm R (fun ω => F ω x j - P j)) (i : I) (f : Lattice × Axis × Axis) :
    IsLowLineForm R (fun ω => face s (F ω) i f - face s (constField P) i f) := by
  cases i with
  | inl j => simpa only [face,Sum.elim_inl,sub_zero] using (IsLowLineForm.zero (dfix:=dfix) (R:=R))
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

variable (Q : Box 3) (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (U : Box 3) (p q : Axis → ℝ)

theorem referenceForms_low (hQ : 0 < Q.volume) (k : Index (↥Q.plaquettes)) :
    IsLowLineForm ((2:ℝ)^l) (referenceForms Q d hs hν l n U p q k) := by
  let s := fun j => Real.sqrt (lineWeights d S ν j)
  let z := referenceTrialPair d U l (l+n) hs hν p q
  have h (j : Axis) : s j ≠ 0 := (Real.sqrt_pos.2 (lineWeights_pos d hs hν j)).ne'
  rcases k with (j|j)|(f|⟨i,f⟩)
  · have ht := (IsLowLineForm.centered_mean Q (fun ω => (z ω).1) hQ
      (referenceGradientData d S ν p) (lowForm_trialGradient d hs hν p q U l n)) j
    change IsLowLineForm ((2:ℝ)^l) (fun ω => s j * Q.edgeMean (z ω).1 j - p j)
    simpa only [referenceGradientData,mul_sub,show s j * (p j /
      Real.sqrt (lineWeights d S ν j)) = p j from mul_div_cancel₀ _ (h j)] using ht.const_mul (s j)
  · have ht := (IsLowLineForm.centered_mean Q (fun ω => (z ω).2) hQ
      (fun j => s j*q j) (lowForm_trialFlux d hs hν p q U l n)) j
    change IsLowLineForm ((2:ℝ)^l) (fun ω => (s j)⁻¹ * Q.edgeMean (z ω).2 j - q j)
    simpa only [mul_sub,inv_mul_cancel_left₀ (h j)] using ht.const_mul (s j)⁻¹
  · exact lowForm_referenceStream d hs hν l n f.val.1 f.val.2.1 f.val.2.2
  · exact centered_face_low s (referenceGradientData d S ν p) (fun ω => (z ω).1)
      (lowForm_trialGradient d hs hν p q U l n) i f.val

end LocalQuadratic
end OrientedLines
