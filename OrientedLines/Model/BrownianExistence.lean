module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import OrientedLines.Brownian.Existence
public import OrientedLines.Model.Brownian

/-!
# Existence of standard Brownian motion in `ℝ³`

We take three independent copies of a real Brownian motion with continuous paths, one
for each axis, on the product of three copies of its sample space.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OrientedLines

noncomputable section

/-- A representative with every path continuous of a real Brownian motion with almost
surely continuous paths. On the null set of discontinuous paths it is the zero path. -/
def continuousVersion {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := by
  classical
  exact fun t ω => if Continuous (B · ω) then B t ω else 0

@[simp] theorem continuousVersion_apply_of_continuous {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hω : Continuous (B · ω)) (t : ℝ≥0) : continuousVersion B t ω = B t ω := by
  simp [continuousVersion, hω]

@[simp] theorem continuousVersion_apply_of_not_continuous {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hω : ¬ Continuous (B · ω)) (t : ℝ≥0) : continuousVersion B t ω = 0 := by
  simp [continuousVersion, hω]

theorem continuous_continuousVersion {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Continuous (continuousVersion B · ω) := by
  by_cases hω : Continuous (B · ω)
  · simpa only [continuousVersion_apply_of_continuous hω] using hω
  · simp only [continuousVersion_apply_of_not_continuous hω]
    exact continuous_const

theorem isBrownianReal_continuousVersion {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P) :
    IsBrownianReal (continuousVersion B) P where
  toIsPreBrownianReal := hB.toIsPreBrownianReal.congr (fun t => by
    filter_upwards [hB.cont] with ω hω
    exact (continuousVersion_apply_of_continuous hω t).symm)
  cont := Eventually.of_forall (continuous_continuousVersion B)

/-- Independent copies of a real process, one for each axis, on the product space. -/
def productProcess {Ω T : Type*} (B : T → Ω → ℝ) : Axis × T → (Axis → Ω) → ℝ :=
  fun p w => B p.2 (w p.1)

private lemma hasGaussianLaw_pullback {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {μ : Measure Ω} {ν : Measure Ω'} {Z : Ω' → Ω}
    (hZ : MeasurePreserving Z ν μ) {X : Ω → E} (hX : HasGaussianLaw X μ) :
    HasGaussianLaw (X ∘ Z) ν := by
  let _ : IsGaussian (μ.map X) := hX.isGaussian_map
  exact (((⟨hX.aemeasurable, rfl⟩ : HasLaw X (μ.map X) μ).comp
    hZ.hasLaw)).hasGaussianLaw

/-- Independent copies of a Gaussian process are jointly Gaussian. -/
theorem isGaussianProcess_productProcess {Ω T : Type*} [MeasurableSpace Ω]
    {B : T → Ω → ℝ} {P : Measure Ω} (hB : IsGaussianProcess B P) :
    IsGaussianProcess (productProcess B) (Measure.pi fun _ : Axis => P) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  refine ⟨fun I => ?_⟩
  classical
  let S : Finset T := I.image Prod.snd
  let time (p : I) : S := ⟨p.1.2, Finset.mem_image.mpr ⟨p.1, p.property, rfl⟩⟩
  let V (ω : Ω) : S → ℝ := S.restrict (B · ω)
  have hV : HasGaussianLaw V P := hB.hasGaussianLaw S
  have hcoord (i : Axis) : HasGaussianLaw (fun w : Axis → Ω => V (w i))
      (Measure.pi fun _ : Axis => P) := by
    simpa only [Function.comp_def] using
      hasGaussianLaw_pullback (measurePreserving_eval (fun _ : Axis => P) i) hV
  have hind : iIndepFun (fun (i : Axis) (w : Axis → Ω) => V (w i))
      (Measure.pi fun _ : Axis => P) :=
    iIndepFun_pi (X := fun _ : Axis => V) (fun _ => hV.aemeasurable)
  have hjoint := iIndepFun.hasGaussianLaw hcoord hind
  let L : (Axis → S → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun p =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) (time p)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Axis => S → ℝ) p.1.1)
  apply (hjoint.map L).congr
  filter_upwards with w
  funext p
  simp [L, V, Finset.restrict_def, time, productProcess]

/-- Three independent copies of a real Brownian motion form a standard Brownian motion
in `ℝ³`. -/
theorem isStandardBrownian_productProcess {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P) :
    IsStandardBrownian (fun i t => productProcess (continuousVersion B) (i, t))
      (Measure.pi fun _ : Axis => P) := by
  let C := continuousVersion B
  have hC : IsBrownianReal C P := isBrownianReal_continuousVersion hB
  let _ : IsProbabilityMeasure P := hC.isGaussianProcess.isProbabilityMeasure
  have heval (i : Axis) : MeasurePreserving (Function.eval i)
      (Measure.pi fun _ : Axis => P) P := measurePreserving_eval (fun _ : Axis => P) i
  have hgauss (i : Axis) (t : ℝ≥0) : HasGaussianLaw (fun w : Axis → Ω => C t (w i))
      (Measure.pi fun _ : Axis => P) := by
    simpa only [Function.comp_def] using hasGaussianLaw_pullback (heval i)
      (hC.isGaussianProcess.hasGaussianLaw_eval t)
  refine
    { gaussian := isGaussianProcess_productProcess hC.isGaussianProcess
      mean := ?_
      covariance := ?_
      cont := ?_ }
  · intro i t
    have hlaw : HasLaw (fun w : Axis → Ω => C t (w i)) (gaussianReal 0 t)
        (Measure.pi fun _ : Axis => P) := (hC.hasLaw_eval t).comp (heval i).hasLaw
    simpa [productProcess, integral_id_gaussianReal] using hlaw.integral_eq
  · intro i j s t
    by_cases hij : i = j
    · subst hij
      have hc := (heval i).hasLaw.covariance_fun_comp (hC.aemeasurable s) (hC.aemeasurable t)
      simp only [if_true]
      change cov[fun w : Axis → Ω => C s (w i), fun w => C t (w i);
        Measure.pi fun _ : Axis => P] = ((min s t : ℝ≥0) : ℝ)
      exact hc.trans (hC.covariance_eval s t)
    · have hfam : iIndepFun
          (fun (k : Axis) (w : Axis → Ω) => C (if k = i then s else t) (w k))
          (Measure.pi fun _ : Axis => P) :=
        iIndepFun_pi (X := fun k : Axis => C (if k = i then s else t))
          (fun k => hC.aemeasurable _)
      have hpair : (fun w : Axis → Ω => C s (w i)) ⟂ᵢ[Measure.pi fun _ : Axis => P]
          (fun w => C t (w j)) := by
        simpa [if_neg (Ne.symm hij)] using hfam.indepFun hij
      simp only [hij, if_false]
      change cov[fun w : Axis → Ω => C s (w i), fun w => C t (w j);
        Measure.pi fun _ : Axis => P] = 0
      exact hpair.covariance_eq_zero (hgauss i s).memLp_two (hgauss j t).memLp_two
  · intro w i
    simpa [productProcess] using continuous_continuousVersion B (w i)

/-- **A standard Brownian motion in `ℝ³` exists.** -/
theorem nonempty_standardBrownianModel : Nonempty StandardBrownianModel := by
  obtain ⟨P, B, hB, -, -⟩ := Brownian.exists_isBrownianReal
  let _ : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  exact ⟨{ Ω := Axis → (ℝ≥0 → ℝ)
           P := Measure.pi fun _ : Axis => P
           B := fun i t => productProcess (continuousVersion B) (i, t)
           isStandard := isStandardBrownian_productProcess hB }⟩

end

end OrientedLines
