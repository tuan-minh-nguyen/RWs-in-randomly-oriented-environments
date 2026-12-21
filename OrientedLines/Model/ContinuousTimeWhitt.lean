module
public import OrientedLines.Model.MixedMartingalePaths
public import OrientedLines.Model.Brownian

/-! # Explicit external input: Whitt's continuous-time martingale FCLT

Theorem 2.1(ii) in W. Whitt, *Proofs of the martingale FCLT*, Probability
Surveys 4 (2007), 268--302, applied after deterministic time changes.

We state its continuous-interpolation corollary: the fourth-power
domination implies the required vanishing expected squared maximum
jump, and the uniform approximation transfers the continuous-limit
convergence to the interpolants. We require the resulting tightness on
continuous path space explicitly in this corollary. This proposition
is an external input, not a Lean axiom or a proved theorem. It has no
random-environment assumptions.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Finset WithLp
open scoped ENNReal NNReal Topology OrientedLines
namespace OrientedLines

noncomputable def scaledBrownianContinuous (B : StandardBrownianModel) (σ : Axis→ℝ)
    (w : B.Ω) : C(ℝ≥0,EuclideanSpace ℝ Axis) :=
  ⟨fun t=>toLp 2 (fun i=>σ i*B.B i t w),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i=>continuous_const.mul (B.isStandard.cont w i))⟩

def ContinuousTimeWhitt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : StandardBrownianModel) (σ : Axis→ℝ)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (r : ℕ→ℝ≥0) (N : ℕ)
    (M : ℕ→Axis→ℝ≥0→Ω→ℝ) (Q : ℕ→Axis→Axis→ℝ≥0→Ω→ℝ)
    (Y : ℕ→Ω→C(ℝ≥0,EuclideanSpace ℝ Axis)) (J : ℕ→ℝ≥0→Ω→ℝ≥0∞),
    (∀ n,0<r n) →
    (∀ n≥N,∀ i,Martingale (M n i) F P ∧ (∀ t,MemLp (M n i t) 2 P) ∧ (∀ z,M n i 0 z=0)) →
    (∀ n≥N,∀ i j,IsStronglyPredictable F (Q n i j) ∧
      (∀ z,Continuous (fun t=>Q n i j t z) ∧ Q n i j 0 z=0 ∧
        ∃ f g : ℝ≥0→ℝ,Monotone f ∧ Monotone g ∧ ∀ t,Q n i j t z=f t-g t) ∧
      Martingale (fun t z=>M n i t z*M n j t z-Q n i j t z) F P) →
    (∀ n≥N,∀ i z t,ContinuousWithinAt (fun u=>M n i u z) (Ioi t) t ∧
      (∃ l,Tendsto (fun u=>M n i u z) (𝓝[<]t) (𝓝 l))) →
    (∀ H : ℕ,∀ ε : ℚ,0<ε→∀ i j,
      Tendsto (fun n=>P {z | ∃ t≤r n*(H+1:ℕ),
        (ε:ℝ)< |Q n i j t z-(t:ℝ)/(r n:ℝ)*(if i=j then (σ i)^2 else 0)|}) atTop (𝓝 0)) →
    (∀ n m,Measurable (J n m)) →
    (∀ H : ℕ,Tendsto (fun n=>∫⁻ z,J n (H+1:ℕ) z ∂P) atTop (𝓝 0)) →
    (∀ n H,∀ᵐ z ∂P,∀ t,0<t→t≤r n*(H+1:ℕ) →
      ENNReal.ofReal ((∑ i : Axis,(M n i t z-(fun u=>M n i u z).leftLim t)^2)^2)≤J n (H+1:ℕ) z) →
    (∀ n,Measurable (Y n)) →
    (∀ n H,∀ᵐ z ∂P,∀ t : ℝ≥0,t≤(H+1:ℕ)→
      ENNReal.ofReal ((∑ i : Axis,(M n i (r n*t) z-Y n z t i)^2)^2)≤J n (H+1:ℕ) z) →
    TendstoInDistribution Y atTop (scaledBrownianContinuous B σ) (fun _=>P) B.P ∧
      IsTightMeasureSet (Set.range fun n=>P.map (Y n))

end OrientedLines
