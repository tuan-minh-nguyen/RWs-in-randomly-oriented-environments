module

public import OrientedLines.Model.DirichletForm

/-!
# Discrete gradients on the environment

Section 2.2 of the manuscript writes `∇_i = τ_{e_i} − I` and `∇_i^* = τ_{−e_i} − I` for the
difference operators on `L²(ℙ)`, and `H = ½∇^*∇`. This file records them for the line
environments and restates the identities of Section 2.1 in that notation.

* `OrientedLines.gradient`, `OrientedLines.adjGradient`: the two operators.
* `OrientedLines.integral_gradient_mul`: they are adjoint, `⟨∇_i f, g⟩ = ⟨f, ∇_i^* g⟩`. The
  proof changes variables by `τ_{−e_i}`, which is where the invariance of `ℙ` is used.
* `OrientedLines.laplacian_eq_gradient`: `H = −½ ∑_i (∇_i + ∇_i^*)`, so
  `OrientedLines.laplacian` is the `H` of the manuscript.
* `OrientedLines.integral_mul_laplacian_gradient`: `⟨f, Hf⟩ = ½ ∑_i 𝔼|∇_i f|²`.
* `OrientedLines.envGenerator_eq_gradient`: the generator of the environment process as
  `−H + ½ ∑_i φ_i (∇_i − ∇_i^*)`, the identity `(envgen)` in the notation of Section 2.2.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace OrientedLines

noncomputable section

variable {dfix : ℕ}

/-- the discrete gradient `∇_i = τ_{e_i} - I` on functions of the environment -/
def gradient (i : Axis) (f : Environment dfix → ℝ) (ω : Environment dfix) : ℝ :=
  f (translate (unitVec i) ω) - f ω

/-- its adjoint `∇_i^* = τ_{-e_i} - I` -/
def adjGradient (i : Axis) (f : Environment dfix → ℝ) (ω : Environment dfix) : ℝ :=
  f (translate (-unitVec i) ω) - f ω

theorem measurable_gradient (i : Axis) {f : Environment dfix → ℝ} (hf : Measurable f) :
    Measurable (gradient i f) :=
  (hf.comp (measurable_translate (unitVec i))).sub hf

theorem measurable_adjGradient (i : Axis) {f : Environment dfix → ℝ} (hf : Measurable f) :
    Measurable (adjGradient i f) :=
  (hf.comp (measurable_translate (-unitVec i))).sub hf

theorem abs_gradient_le (i : Axis) {f : Environment dfix → ℝ} {C : ℝ} (hC : ∀ ω, |f ω| ≤ C)
    (ω : Environment dfix) : |gradient i f ω| ≤ 2 * C := by
  unfold gradient
  have h1 := abs_le.mp (hC (translate (unitVec i) ω))
  have h2 := abs_le.mp (hC ω)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem abs_adjGradient_le (i : Axis) {f : Environment dfix → ℝ} {C : ℝ} (hC : ∀ ω, |f ω| ≤ C)
    (ω : Environment dfix) : |adjGradient i f ω| ≤ 2 * C := by
  unfold adjGradient
  have h1 := abs_le.mp (hC (translate (-unitVec i) ω))
  have h2 := abs_le.mp (hC ω)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **`∇_i` and `∇_i^*` are adjoint on `L²(ℙ)`**: `⟨∇_i f, g⟩ = ⟨f, ∇_i^* g⟩`. -/
theorem integral_gradient_mul (i : Axis) {f g : Environment dfix → ℝ} {C : ℝ}
    (hf : Measurable f)
    (hg : Measurable g) (hCf : ∀ ω, |f ω| ≤ C) (hCg : ∀ ω, |g ω| ≤ C) :
    ∫ ω, gradient i f ω * g ω ∂(environmentLaw dfix)
      = ∫ ω, f ω * adjGradient i g ω ∂(environmentLaw dfix) := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hCf (fun _ _ => true))
  have hprod : ∀ (u v : Environment dfix → ℝ), Measurable u → Measurable v →
      (∀ ω, |u ω| ≤ C) → (∀ ω, |v ω| ≤ C) →
      Integrable (fun ω => u ω * v ω) (environmentLaw dfix) := by
    intro u v hu hv hCu hCv
    exact integrable_of_bounded (hu.mul hv) (C := C * C)
      (fun ω => by rw [abs_mul]; exact mul_le_mul (hCu ω) (hCv ω) (abs_nonneg _) hC0)
  have hshift : ∫ ω, f (translate (unitVec i) ω) * g ω ∂(environmentLaw dfix)
      = ∫ ω, f ω * g (translate (-unitVec i) ω) ∂(environmentLaw dfix) := by
    have hm : Measurable (fun ω : Environment dfix => f ω * g (translate (-unitVec i) ω)) :=
      hf.mul (hg.comp (measurable_translate (-unitVec i)))
    rw [← integral_translate (unitVec i) hm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    show f (translate (unitVec i) ω) * g ω
      = f (translate (unitVec i) ω) * g (translate (-unitVec i) (translate (unitVec i) ω))
    rw [translate_neg_translate]
  have hl : ∫ ω, gradient i f ω * g ω ∂(environmentLaw dfix)
      = (∫ ω, f (translate (unitVec i) ω) * g ω ∂(environmentLaw dfix))
        - ∫ ω, f ω * g ω ∂(environmentLaw dfix) := by
    rw [← integral_sub (hprod (fun ω => f (translate (unitVec i) ω)) g
      (hf.comp (measurable_translate (unitVec i))) hg
      (fun ω => hCf _) hCg) (hprod f g hf hg hCf hCg)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by unfold gradient; ring)
  have hr : ∫ ω, f ω * adjGradient i g ω ∂(environmentLaw dfix)
      = (∫ ω, f ω * g (translate (-unitVec i) ω) ∂(environmentLaw dfix))
        - ∫ ω, f ω * g ω ∂(environmentLaw dfix) := by
    rw [← integral_sub (hprod f (fun ω => g (translate (-unitVec i) ω)) hf
      (hg.comp (measurable_translate (-unitVec i))) hCf
      (fun ω => hCg _)) (hprod f g hf hg hCf hCg)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by unfold adjGradient; ring)
  rw [hl, hr, hshift]

/-- `H = ½∇^*∇` in the notation of the manuscript -/
theorem laplacian_eq_gradient (f : Environment dfix → ℝ) (ω : Environment dfix) :
    laplacian f ω = -(∑ i : Axis, (gradient i f ω + adjGradient i f ω)) / 2 := by
  unfold laplacian gradient adjGradient
  rw [← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `⟨f, Hf⟩ = ½ ∑_i 𝔼|∇_i f|²` -/
theorem integral_mul_laplacian_gradient {f : Environment dfix → ℝ} {C : ℝ} (hf : Measurable f)
    (hC : ∀ ω, |f ω| ≤ C) :
    ∫ ω, f ω * laplacian f ω ∂(environmentLaw dfix)
      = (∑ i : Axis, ∫ ω, gradient i f ω ^ 2 ∂(environmentLaw dfix)) / 2 :=
  integral_mul_laplacian hf hC

/-- the generator in the notation of the manuscript -/
theorem envGenerator_eq_gradient (f : Environment dfix → ℝ) (ω : Environment dfix) :
    envGenerator f ω
      = -laplacian f ω
        + (∑ i : Axis, (drift ω 0 i : ℝ) * (gradient i f ω - adjGradient i f ω)) / 2 := by
  rw [envGenerator_eq]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by unfold gradient adjGradient; ring

end

end OrientedLines
