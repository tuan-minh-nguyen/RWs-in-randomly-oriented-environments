module

public import OrientedLines.Analysis.AffineStreamEnergy
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smoothness of the finite affine minimum and its coordinate derivatives -/

@[expose] public section

namespace OrientedLines.Analysis
open RealInnerProductSpace ContinuousLinearMap Finset
open scoped ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {B J : Type*} [Fintype B] [DecidableEq B]

omit [CompleteSpace H] [FiniteDimensional ℝ H] [DecidableEq B] in
/-- The full perturbation from the identity is nilpotent, not just each
individual stream operator. -/
theorem sum_streamOperators_sq_zero (L : B → H →L[ℝ] H)
    (hL : ∀ b c z, L b (L c z)=0) (ξ : B → ℝ) (z : H) :
    (∑ b, ξ b • L b) ((∑ b, ξ b • L b) z)=0 := by
  simp [_root_.sum_apply,map_sum,hL]

theorem streamEnergy_eq_pertEnergy (V : Submodule ℝ H) (x : H)
    (L : B → H →L[ℝ] H) (hL : ∀ b c z, L b (L c z)=0) (ξ : B → ℝ) :
    streamEnergy V x L ξ =
      pertEnergyDeriv (transformedVariation V 1) (∑ b, ξ b • L b) (transformedMinimizer V x 1) 0 1 := by
  let S := ∑ b, ξ b • L b
  let LL : Unit → H →L[ℝ] H := fun _ => S
  have hLL : ∀ b c z, LL b (LL c z)=0 := fun _ _ z => sum_streamOperators_sq_zero L hL ξ z
  have h := streamEnergy_update_add V x LL hLL (fun _ => 0) () 1
  simpa [LL,S,linearStreamTransform,streamEnergy] using h

/-- All derivatives of the minimum energy exist as functions of the full
finite coefficient array. We use the fixed original variation space and
the inverse of its compressed operator. -/
theorem contDiff_streamEnergy (V : Submodule ℝ H) (x : H)
    (L : B → H →L[ℝ] H) (hL : ∀ b c z, L b (L c z)=0) :
    ContDiff ℝ ∞ (streamEnergy V x L) := by
  let S := fun ξ : B → ℝ => ∑ b, ξ b • L b
  let W := transformedVariation V (1 : H →L[ℝ] H)
  let Y := transformedMinimizer V x (1 : H →L[ℝ] H)
  let D := fun ξ => pertOp (S ξ) 1
  let Q := fun ξ => pertCompression W (S ξ) 1
  let b := fun ξ => W.orthogonalProjectionOnto (D ξ Y)
  have hS : ContDiff ℝ ∞ S := by
    dsimp only [S]
    exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const
  have hA : ContDiff ℝ ∞ (fun ξ => adjoint (S ξ)) := by
    -- Adjoint is a linear isometry over the real numbers.
    exact (adjoint.toLinearIsometry.toContinuousLinearMap.contDiff).comp hS
  have hD : ContDiff ℝ ∞ D := by
    dsimp [D,pertOp]
    simpa using (hS.add hA).add (hA.clm_comp hS)
  have hQ : ContDiff ℝ ∞ Q := by
    dsimp only [Q,pertCompression]
    exact contDiff_const.clm_comp ((contDiff_const.add hD).clm_comp contDiff_const)
  have hI : ContDiff ℝ ∞ (fun ξ => ContinuousLinearMap.inverse (Q ξ)) := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    let e := pertCompressionEquiv W (S ξ) (sum_streamOperators_sq_zero L hL ξ) 1
    have he : (e : W →L[ℝ] W)=Q ξ := rfl
    exact ((he ▸ contDiffAt_map_inverse (n:=∞) e).comp ξ hQ.contDiffAt)
  have hb : ContDiff ℝ ∞ b :=
    (W.orthogonalProjectionOnto.contDiff).comp (hD.clm_apply contDiff_const)
  have he (ξ : B → ℝ) : streamEnergy V x L ξ =
      ‖Y‖^2+⟪Y,D ξ Y⟫-⟪b ξ,ContinuousLinearMap.inverse (Q ξ) (b ξ)⟫ := by
    have h := streamEnergy_eq_pertEnergy V x L hL ξ
    rw [h,pertEnergyDeriv_zero_eq _ _ _ (sum_streamOperators_sq_zero L hL ξ)]
    change _ = ‖Y‖^2+⟪Y,D ξ Y⟫-⟪b ξ,ContinuousLinearMap.inverse (Q ξ) (b ξ)⟫
    have he : Q ξ = (pertCompressionEquiv W (S ξ) (sum_streamOperators_sq_zero L hL ξ) 1 : W →L[ℝ] W) := rfl
    rw [he,inverse_equiv]
    rfl
  rw [show streamEnergy V x L = _ from funext he]
  exact (contDiff_const.add (contDiff_const.inner ℝ (hD.clm_apply contDiff_const))).sub (hb.inner ℝ (hI.clm_apply hb))

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open RealInnerProductSpace ContinuousLinearMap Finset
open scoped ContDiff
variable {B : Type*} [Fintype B] [DecidableEq B]

noncomputable def iteratedCoordinateDeriv (f : (B → ℝ) → ℝ) (b : B) : ℕ → (B → ℝ) → ℝ
  | 0 => f
  | n+1 => fun ξ => fderiv ℝ (iteratedCoordinateDeriv f b n) ξ (Pi.single b 1)

theorem contDiff_iteratedCoordinateDeriv (f : (B → ℝ) → ℝ) (b : B) (h : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedCoordinateDeriv f b n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact (ih.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem iteratedDeriv_update_eq_coordinateDeriv (f : (B → ℝ) → ℝ) (b : B) (h : ContDiff ℝ ∞ f)
    (ξ : B → ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => f (Function.update ξ b t)) =
      fun t => iteratedCoordinateDeriv f b n (Function.update ξ b t) := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have hd := (contDiff_iteratedCoordinateDeriv f b h n).differentiable (by norm_num)
      (Function.update ξ b t)
    have hu : HasDerivAt (fun t => Function.update ξ b t) (Pi.single b 1) t := by
      apply hasDerivAt_pi.2
      intro j
      by_cases hj : j=b
      · subst j; simp only [Function.update_self,Pi.single_eq_same]; exact hasDerivAt_id t
      · simp only [Function.update_of_ne hj,Pi.single_eq_of_ne hj]; exact hasDerivAt_const t (ξ j)
    have hh := hd.hasFDerivAt.comp_hasDerivAt t hu
    exact hh.deriv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {J : Type*}

theorem contDiff_streamEnergyProduct (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0) :
    ContDiff ℝ ∞ (streamEnergyProduct js V x L) := by
  induction js with
  | nil => exact contDiff_const
  | cons j js ih =>
    exact (contDiff_streamEnergy (V j) (x j) (L j) (hL j)).mul ih

theorem contDiff_streamEnergyProductPartial (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (n : ℕ) (b : B) :
    ContDiff ℝ ∞ (streamEnergyProductPartial js V x L n b) := by
  have h := contDiff_streamEnergyProduct js V x L hL
  have he : streamEnergyProductPartial js V x L n b =
      iteratedCoordinateDeriv (streamEnergyProduct js V x L) b n := by
    funext ξ
    unfold streamEnergyProductPartial
    rw [iteratedDeriv_update_eq_coordinateDeriv _ _ h ξ n]
    simp only [Function.update_eq_self]
  rw [he]
  exact contDiff_iteratedCoordinateDeriv _ _ h n


theorem continuous_streamEnergyProductPartial_shift (js : List J) (V : J → Submodule ℝ H)
    (x : J → H) (L : J → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (b : B) (n : ℕ) :
    Continuous (fun y : (B → ℝ) × ℝ =>
      streamEnergyProductPartial js V x L n b (Function.update y.1 b (y.1 b+y.2))) := by
  apply (contDiff_streamEnergyProductPartial js V x L hL n b).continuous.comp
  apply continuous_pi
  intro c
  by_cases hc : c=b
  · subst c
    simp only [Function.update_self]
    change Continuous (fun y : (B → ℝ) × ℝ => y.1 b+y.2)
    fun_prop
  · simp only [Function.update_of_ne hc]
    change Continuous (fun y : (B → ℝ) × ℝ => y.1 c)
    fun_prop

theorem continuous_streamDerivativeEnvelope_one (js : List J) (V : J → Submodule ℝ H)
    (x : J → H) (L : J → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0) (b : B) :
    Continuous (fun ξ : B → ℝ => Real.sqrt (sSup ((fun t =>
      |streamEnergyProductPartial js V x L 1 b (Function.update ξ b (ξ b+t))|^2) '' Set.Icc (-2:ℝ) 2))) := by
  apply Real.continuous_sqrt.comp
  apply isCompact_Icc.continuous_sSup
  exact (continuous_streamEnergyProductPartial_shift js V x L hL b 1).abs.pow 2

theorem continuous_streamDerivativeEnvelope (js : List J) (V : J → Submodule ℝ H)
    (x : J → H) (L : J → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0) (b : B) (n : ℕ) :
    Continuous (fun ξ : B → ℝ => sSup ((fun t =>
      |streamEnergyProductPartial js V x L n b (Function.update ξ b (ξ b+t))|) '' Set.Icc (-2:ℝ) 2)) := by
  apply isCompact_Icc.continuous_sSup
  exact (continuous_streamEnergyProductPartial_shift js V x L hL b n).abs
end OrientedLines.Analysis
