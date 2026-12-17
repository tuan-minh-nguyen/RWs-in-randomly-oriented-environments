module

public import OrientedLines.Model.StandingHypotheses

/-!
# The adjoint of the generator of the environment process

Section 2.1 of the manuscript writes the generator of the environment process and its adjoint
as

`Gf = ∑_k p_k (τ_k f − f)`,  `G*f = ∑_k (p_{-k} ∘ τ_k)(τ_k f − f)`  `(Ggen)`.

The first is `OrientedLines.envGenerator`; the second is
`OrientedLines.adjEnvGenerator`. For the line environments the coefficient
`p_{-k} ∘ τ_k` is simply the rate of the opposite move
(`OrientedLines.jumpRate_flip_translate_eq`), so `G*f = ∑_k p_{-k} (τ_k f − f)`
(`OrientedLines.adjEnvGenerator_eq`).

`OrientedLines.integral_mul_envGenerator_eq_integral_adj` proves the duality `⟨f, Gg⟩ = ⟨G*f, g⟩`
for bounded measurable `f` and `g`. The proof changes variables by `τ_{-k}` in the terms
containing `τ_k g`, which is where the invariance of `ℙ` under the translations is used, and
the remaining terms cancel by the doubly stochastic condition
(`OrientedLines.sum_jumpRate_flip_translate`). This is the identity the manuscript uses to
derive the Dirichlet form `(dirform)`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace OrientedLines

noncomputable section

variable {dfix : ℕ}

/-- the adjoint `G*` of the generator of the environment process -/
noncomputable def adjEnvGenerator (f : Environment dfix → ℝ) (ω : Environment dfix) : ℝ :=
  ∑ c : Choice, jumpRate (translate (spatialJump c) ω) 0 (flipChoice c) *
    (f (translate (spatialJump c) ω) - f ω)

theorem adjEnvGenerator_eq (f : Environment dfix → ℝ) (ω : Environment dfix) :
    adjEnvGenerator f ω
      = ∑ c : Choice, jumpRate ω 0 (flipChoice c) * (f (translate (spatialJump c) ω) - f ω) := by
  unfold adjEnvGenerator
  exact Finset.sum_congr rfl fun c _ => by rw [jumpRate_flip_translate_eq]

theorem measurable_adjRate (c : Choice) :
    Measurable (fun ω : Environment dfix =>
      jumpRate (translate (spatialJump c) ω) 0 (flipChoice c)) :=
  (measurable_jumpRate 0 (flipChoice c)).comp (measurable_translate (spatialJump c))

theorem integrable_triple {u v r : Environment dfix → ℝ} {C : ℝ}
    (hu : Measurable u) (hr : Measurable r) (hv : Measurable v)
    (hCu : ∀ ω, |u ω| ≤ C) (hCv : ∀ ω, |v ω| ≤ C) (hr0 : ∀ ω, 0 ≤ r ω) (hr1 : ∀ ω, r ω ≤ 1) :
    Integrable (fun ω => u ω * r ω * v ω) (environmentLaw dfix) := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hCu (fun _ _ => true))
  refine integrable_of_bounded ((hu.mul hr).mul hv) (C := C * 1 * C) (fun ω => ?_)
  rw [abs_mul, abs_mul]
  refine mul_le_mul (mul_le_mul (hCu _) ?_ (abs_nonneg _) hC0) (hCv _) (abs_nonneg _)
    (by positivity)
  rw [abs_of_nonneg (hr0 ω)]
  exact hr1 ω

/-- the change of variables behind the duality `⟨f, Gg⟩ = ⟨G*f, g⟩` -/
theorem integral_shift_term {f g : Environment dfix → ℝ} (hf : Measurable f)
    (hg : Measurable g) (c : Choice) :
    ∫ ω, f ω * jumpRate ω 0 c * g (translate (spatialJump c) ω) ∂(environmentLaw dfix)
      = ∫ ω, f (translate (spatialJump (flipChoice c)) ω)
          * jumpRate (translate (spatialJump (flipChoice c)) ω) 0 c * g ω
          ∂(environmentLaw dfix) := by
  have hmeas : Measurable (fun ω : Environment dfix =>
      f ω * jumpRate ω 0 c * g (translate (spatialJump c) ω)) :=
    (hf.mul (measurable_jumpRate 0 c)).mul (hg.comp (measurable_translate (spatialJump c)))
  rw [← integral_translate (spatialJump (flipChoice c)) hmeas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have hback : translate (spatialJump c) (translate (spatialJump (flipChoice c)) ω) = ω := by
    rw [translate_translate, spatialJump_flipChoice]
    simp
  show f (translate (spatialJump (flipChoice c)) ω)
      * jumpRate (translate (spatialJump (flipChoice c)) ω) 0 c
      * g (translate (spatialJump c) (translate (spatialJump (flipChoice c)) ω)) = _
  rw [hback]

/-- **duality of the generator of the environment process and its adjoint**:
`⟨f, Gg⟩ = ⟨G*f, g⟩`, which is where the doubly stochastic condition enters. -/
theorem integral_mul_envGenerator_eq_integral_adj {f g : Environment dfix → ℝ} {C : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hCf : ∀ ω, |f ω| ≤ C) (hCg : ∀ ω, |g ω| ≤ C) :
    ∫ ω, f ω * envGenerator g ω ∂(environmentLaw dfix)
      = ∫ ω, adjEnvGenerator f ω * g ω ∂(environmentLaw dfix) := by
  classical
  set A : Choice → ℝ := fun c => ∫ ω, f (translate (spatialJump c) ω)
    * jumpRate (translate (spatialJump c) ω) 0 (flipChoice c) * g ω ∂(environmentLaw dfix)
    with hA
  set B : Choice → ℝ := fun c =>
    ∫ ω, f ω * jumpRate ω 0 c * g ω ∂(environmentLaw dfix) with hB
  set B' : Choice → ℝ := fun c => ∫ ω, f ω
    * jumpRate (translate (spatialJump c) ω) 0 (flipChoice c) * g ω ∂(environmentLaw dfix)
    with hB'
  have hq0 : ∀ (c : Choice) (ω : Environment dfix),
      0 ≤ jumpRate (translate (spatialJump c) ω) 0 (flipChoice c) := fun c ω =>
    jumpRate_nonneg _ _ _
  have hq1 : ∀ (c : Choice) (ω : Environment dfix),
      jumpRate (translate (spatialJump c) ω) 0 (flipChoice c) ≤ 1 := fun c ω =>
    jumpRate_le_one _ _ _
  -- the left-hand side
  have hleft : ∫ ω, f ω * envGenerator g ω ∂(environmentLaw dfix)
      = (∑ c : Choice, A c) - ∑ c : Choice, B c := by
    have hpt : ∀ ω : Environment dfix, f ω * envGenerator g ω
        = ∑ c : Choice, (f ω * jumpRate ω 0 c * g (translate (spatialJump c) ω)
            - f ω * jumpRate ω 0 c * g ω) := by
      intro ω
      unfold envGenerator
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hi1 : ∀ c : Choice, Integrable (fun ω : Environment dfix =>
        f ω * jumpRate ω 0 c * g (translate (spatialJump c) ω)) (environmentLaw dfix) :=
      fun c => integrable_triple hf (measurable_jumpRate 0 c)
        (hg.comp (measurable_translate (spatialJump c))) hCf (fun ω => hCg _)
        (fun ω => jumpRate_nonneg ω 0 c) (fun ω => jumpRate_le_one ω 0 c)
    have hi2 : ∀ c : Choice, Integrable (fun ω : Environment dfix =>
        f ω * jumpRate ω 0 c * g ω) (environmentLaw dfix) :=
      fun c => integrable_triple hf (measurable_jumpRate 0 c) hg hCf hCg
        (fun ω => jumpRate_nonneg ω 0 c) (fun ω => jumpRate_le_one ω 0 c)
    have hi3 : ∀ c : Choice, Integrable (fun ω : Environment dfix =>
        f ω * jumpRate ω 0 c * g (translate (spatialJump c) ω)
          - f ω * jumpRate ω 0 c * g ω) (environmentLaw dfix) :=
      fun c => (hi1 c).sub (hi2 c)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_finsetSum _ (fun c _ => hi3 c)]
    have hterm : ∀ c : Choice, ∫ ω, (f ω * jumpRate ω 0 c * g (translate (spatialJump c) ω)
        - f ω * jumpRate ω 0 c * g ω) ∂(environmentLaw dfix) = A (flipChoice c) - B c := by
      intro c
      rw [integral_sub (hi1 c) (hi2 c), integral_shift_term hf hg c]
      congr 1
      rw [hA]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
        simp only [flipChoice_flipChoice])
    rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_sub_distrib]
    congr 1
    exact Fintype.sum_equiv flipEquiv _ _ (fun c => rfl)
  -- the right-hand side
  have hright : ∫ ω, adjEnvGenerator f ω * g ω ∂(environmentLaw dfix)
      = (∑ c : Choice, A c) - ∑ c : Choice, B' c := by
    have hpt : ∀ ω : Environment dfix, adjEnvGenerator f ω * g ω
        = ∑ c : Choice, (f (translate (spatialJump c) ω)
            * jumpRate (translate (spatialJump c) ω) 0 (flipChoice c) * g ω
          - f ω * jumpRate (translate (spatialJump c) ω) 0 (flipChoice c) * g ω) := by
      intro ω
      unfold adjEnvGenerator
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hi1 : ∀ c : Choice, Integrable (fun ω : Environment dfix =>
        f (translate (spatialJump c) ω)
          * jumpRate (translate (spatialJump c) ω) 0 (flipChoice c) * g ω)
        (environmentLaw dfix) :=
      fun c => integrable_triple (hf.comp (measurable_translate (spatialJump c)))
        (measurable_adjRate c) hg (fun ω => hCf _) hCg (hq0 c) (hq1 c)
    have hi2 : ∀ c : Choice, Integrable (fun ω : Environment dfix =>
        f ω * jumpRate (translate (spatialJump c) ω) 0 (flipChoice c) * g ω)
        (environmentLaw dfix) :=
      fun c => integrable_triple hf (measurable_adjRate c) hg hCf hCg (hq0 c) (hq1 c)
    have hi3 : ∀ c : Choice, Integrable (fun ω : Environment dfix =>
        f (translate (spatialJump c) ω)
            * jumpRate (translate (spatialJump c) ω) 0 (flipChoice c) * g ω
          - f ω * jumpRate (translate (spatialJump c) ω) 0 (flipChoice c) * g ω)
        (environmentLaw dfix) := fun c => (hi1 c).sub (hi2 c)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_finsetSum _ (fun c _ => hi3 c)]
    rw [Finset.sum_congr rfl (fun c _ => integral_sub (hi1 c) (hi2 c)),
      Finset.sum_sub_distrib]
  -- the doubly stochastic condition
  have hds : ∑ c : Choice, B c = ∑ c : Choice, B' c := by
    have hi1 : ∀ c : Choice, Integrable (fun ω : Environment dfix =>
        f ω * jumpRate ω 0 c * g ω) (environmentLaw dfix) :=
      fun c => integrable_triple hf (measurable_jumpRate 0 c) hg hCf hCg
        (fun ω => jumpRate_nonneg ω 0 c) (fun ω => jumpRate_le_one ω 0 c)
    have hi2 : ∀ c : Choice, Integrable (fun ω : Environment dfix =>
        f ω * jumpRate (translate (spatialJump c) ω) 0 (flipChoice c) * g ω)
        (environmentLaw dfix) :=
      fun c => integrable_triple hf (measurable_adjRate c) hg hCf hCg (hq0 c) (hq1 c)
    rw [hB, hB', ← integral_finsetSum _ (fun c _ => hi1 c),
      ← integral_finsetSum _ (fun c _ => hi2 c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    show (∑ c : Choice, f ω * jumpRate ω 0 c * g ω)
      = ∑ c : Choice, f ω * jumpRate (translate (spatialJump c) ω) 0 (flipChoice c) * g ω
    have key : ∀ r : Choice → ℝ,
        ∑ c : Choice, f ω * r c * g ω = f ω * (∑ c : Choice, r c) * g ω := by
      intro r
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [key (fun c => jumpRate ω 0 c),
      key (fun c => jumpRate (translate (spatialJump c) ω) 0 (flipChoice c)),
      sum_jumpRate_flip_translate]
  rw [hleft, hright, hds]

end

end OrientedLines
