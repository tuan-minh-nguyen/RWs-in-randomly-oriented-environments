module

public import OrientedLines.Model.StationaryStreamVariance

/-! # Square expansions for the stationary reference pair in Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix
variable {f w : Environment dfix → ℝ}

theorem IsLineForm.affine_sq (hf : IsLineForm f) (c : ℝ) :
    (∫ ω, (c+f ω)^2 ∂μ) = c^2 + ∫ ω, (f ω)^2 ∂μ := by
  obtain ⟨a,ha⟩ := hf
  have h₁ : (∫ ω, (c+f ω)^2 ∂μ) = ∫ ω, (c+lineField dfix a ω)^2 ∂μ :=
    integral_congr_ae (ha.mono fun _ h => congrArg (fun x => (c+x)^2) h)
  have h₂ : (∫ ω, (f ω)^2 ∂μ) = ∫ ω, (lineField dfix a ω)^2 ∂μ :=
    integral_congr_ae (ha.pow_const (2:ℕ))
  rw [h₁,h₂,integral_affine_lineField_sq,integral_lineField_sq_eq]

theorem IsLineForm.affine_sub_even_sq (hf : IsLineForm f)
    (hw : MemLp w 2 μ) (he : ∀ᵐ ω ∂μ, w (reverse ω) = w ω) (c : ℝ) :
    (∫ ω, (c + f ω - w ω)^2 ∂μ) =
      c^2 + (∫ ω, (f ω)^2 ∂μ) - 2*c*(∫ ω, w ω ∂μ) + (∫ ω, (w ω)^2 ∂μ) := by
  have h₀ : MemLp (fun ω => c + f ω) 2 μ := (memLp_const c).add hf.memLp_two
  have h₁ : Integrable (fun ω => (c+f ω)^2) μ := h₀.integrable_sq
  have h₂ : Integrable (fun ω => 2*c*w ω) μ := (hw.integrable (by norm_num)).const_mul _
  have h₃ : Integrable (fun ω => 2*(f ω*w ω)) μ := (hf.memLp_two.integrable_mul hw).const_mul _
  have h₄ : Integrable (fun ω => (w ω)^2) μ := hw.integrable_sq
  have hx (ω) : (c + f ω - w ω)^2 = ((c+f ω)^2-2*c*w ω-2*(f ω*w ω)) + (w ω)^2 := by ring
  simp_rw [hx]
  have h₅ : Integrable (fun ω => (c+f ω)^2-2*c*w ω) μ := h₁.sub h₂
  have h₆ : Integrable (fun ω => (c+f ω)^2-2*c*w ω-2*(f ω*w ω)) μ := h₅.sub h₃
  rw [integral_add h₆ h₄,integral_sub h₅ h₃,integral_sub h₁ h₂,
    hf.affine_sq,integral_const_mul,integral_const_mul,hf.integral_mul_even he]
  ring

theorem reference_gradient_square {a : ℝ} (ha : 0 < a) (p : ℝ) (hf : IsLineForm f) :
    a * (∫ ω, (p / Real.sqrt a + f ω)^2 ∂μ) = p^2 + a * ∫ ω, (f ω)^2 ∂μ := by
  rw [hf.affine_sq,div_pow,Real.sq_sqrt ha.le]
  field_simp

theorem reference_flux_square {a : ℝ} (ha : 0 < a) (q : ℝ) (hf : IsLineForm f)
    (hw : MemLp w 2 μ) (he : ∀ᵐ ω ∂μ, w (reverse ω) = w ω) :
    (∫ ω, (Real.sqrt a*q + a*f ω - w ω)^2 ∂μ) / a =
      q^2 + a * (∫ ω, (f ω)^2 ∂μ) - 2 * (q / Real.sqrt a * ∫ ω, w ω ∂μ) +
        (∫ ω, (w ω)^2 ∂μ) / a := by
  rw [(hf.const_mul a).affine_sub_even_sq hw he,mul_pow,Real.sq_sqrt ha.le]
  simp_rw [mul_pow a,integral_const_mul]
  have ht : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  field_simp
  nlinarith only [show Real.sqrt a^2*q*(∫ ω, w ω ∂μ) = a*q*(∫ ω, w ω ∂μ) by
    rw [Real.sq_sqrt ha.le]]

theorem streamFull_const_add (κ : Lattice → Axis → Axis → ℝ) (p : Axis → ℝ)
    (G : Box.EdgeField 3) (x : Lattice) (j : Axis) :
    streamFull κ (fun y i => p i + G y i) x j =
      streamFull κ (constField p) x j + streamFull κ G x j := by
  simp only [streamFull,constField,← add_div,← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (p q : Axis → ℝ)

noncomputable def dyadicReferenceCorrector : EnvL2 d :=
  referenceCorrector d hs hν (by positivity : 0 < ((2:ℝ)^(l+n))⁻¹) ((2^l)⁻¹) p

noncomputable def referenceStreamGradient (ω : Environment d) (x : Lattice) (j : Axis) : ℝ :=
  streamFull (multiplierPlaquette (referenceStream d hs hν l n) ω)
    (grad (stationaryField (dyadicReferenceCorrector d hs hν l n q) ω)) x j

theorem reference_residual_eq (ω : Environment d) (x : Lattice) (j : Axis) :
    let z := dyadicReferencePair d l (l+n) hs hν p q ω
    let κ := multiplierPlaquette (referenceStream d hs hν l n) ω
    let a := lineWeights d S ν
    z.2 x j - streamFull κ z.1 x j =
      Real.sqrt (a j)*q j + a j * grad (stationaryField (dyadicReferenceCorrector d hs hν l n p) ω) x j -
        referenceStreamGradient d hs hν l n q ω x j := by
  intro z κ a
  let P := referenceGradientData d S ν p
  let g := fun r => grad (stationaryField (dyadicReferenceCorrector d hs hν l n r) ω)
  change Real.sqrt (a j)*q j + (streamFull κ (constField P) x j + a j*g p x j) -
    streamFull κ (fun y i => P i + g q y i) x j =
      Real.sqrt (a j)*q j + a j*g p x j - streamFull κ (g q) x j
  rw [streamFull_const_add]
  ring

end OrientedLines
