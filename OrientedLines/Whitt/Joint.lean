-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/Joint.lean.
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The Cramér–Wold criterion for a finite family of observations

For each coefficient vector, we evaluate the characteristic function of the
corresponding scalar sum at one. We then apply Lévy's continuity theorem in
Euclidean space, in the form `ProbabilityMeasure.tendsto_iff_tendsto_charFun`.
-/

@[expose] public section

open MeasureTheory Filter WithLp ProbabilityTheory

namespace OrientedLines.Whitt

variable {I Ω Ω' : Type*} [Fintype I] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'}

private lemma charFun_joint_eq {Z : Ω → I → ℝ} (hZ : AEMeasurable Z P)
    (c : EuclideanSpace ℝ I) :
    charFun (P.map (toLp 2 ∘ Z)) c =
      charFun (P.map (fun ω ↦ ∑ i, c i * Z ω i)) 1 := by
  have h := (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp_aemeasurable hZ
  have hsum : AEMeasurable (fun ω ↦ ∑ i, c i * Z ω i) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hZ.eval i).const_mul _
  rw [charFun_apply, charFun_apply_real, integral_map h (by fun_prop),
    integral_map hsum (by fun_prop)]
  simp [PiLp.inner_apply, RCLike.inner_apply]

/-- We deduce joint convergence in distribution from convergence of all real linear
combinations. Taking the coordinate projections also verifies measurability. -/
theorem tendstoInDistribution_of_linear_combinations
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ℕ → Ω → I → ℝ} {Y : Ω' → I → ℝ}
    (h : ∀ c : I → ℝ, TendstoInDistribution (fun n ω ↦ ∑ i, c i * X n ω i) atTop
      (fun ω ↦ ∑ i, c i * Y ω i) (fun _ ↦ P) Q) :
    TendstoInDistribution X atTop Y (fun _ ↦ P) Q := by
  classical
  have hX (n : ℕ) : AEMeasurable (X n) P := by
    refine aemeasurable_pi_iff.mpr fun i ↦ ?_
    simpa [Pi.single_apply, ite_mul] using (h (Pi.single i 1)).forall_aemeasurable n
  have hY : AEMeasurable Y Q := by
    refine aemeasurable_pi_iff.mpr fun i ↦ ?_
    simpa [Pi.single_apply, ite_mul] using (h (Pi.single i 1)).aemeasurable_limit
  have ht := (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable
  have hE : TendstoInDistribution (fun n ↦ toLp 2 ∘ X n) atTop
      (toLp 2 ∘ Y) (fun _ ↦ P) Q := by
    refine ⟨fun n ↦ ht.comp_aemeasurable (hX n), ht.comp_aemeasurable hY, ?_⟩
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun c ↦ ?_
    simp only [ProbabilityMeasure.coe_mk, charFun_joint_eq (hX _), charFun_joint_eq hY]
    exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (h (ofLp c)).tendsto 1
  exact hE.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : I ↦ ℝ))

/-- For a centered Gaussian process, we identify the one-dimensional law of a
linear combination from its covariance matrix. This includes zero variance. -/
theorem gaussian_linear_combination {Y : I → Ω → ℝ} (hG : IsGaussianProcess Y P)
    (h0 : ∀ i, P[Y i] = 0) (c : I → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * cov[Y i, Y j; P] ∧
      HasLaw (fun ω ↦ ∑ i, c i * Y i ω)
        (gaussianReal 0 (∑ i, ∑ j, c i * c j * cov[Y i, Y j; P]).toNNReal) P := by
  have := hG.isProbabilityMeasure
  have hZ : IsGaussianProcess (fun i ω ↦ c i * Y i ω) P := hG.smul c
  have hS := hZ.hasGaussianLaw_fun_sum (I := Finset.univ)
  have hm : P[fun ω ↦ ∑ i, c i * Y i ω] = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ (hZ.hasGaussianLaw_eval i).integrable]
    simp [integral_const_mul, h0]
  have hv : Var[fun ω ↦ ∑ i, c i * Y i ω; P] =
      ∑ i, ∑ j, c i * c j * cov[Y i, Y j; P] := by
    rw [variance_fun_sum fun i ↦ (hZ.hasGaussianLaw_eval i).memLp_two]
    simp only [covariance_const_mul_left]
    simp only [covariance_const_mul_right, mul_assoc]
  rw [← hv]
  exact ⟨variance_nonneg _ _, hS.aemeasurable, by rw [hS.map_eq_gaussianReal, hm]⟩

/-- We obtain joint convergence to a centered Gaussian process on a finite index set
by proving a scalar central limit theorem for each coefficient vector. -/
theorem tendstoInDistribution_of_gaussian_linear_combinations
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ℕ → Ω → I → ℝ} {Y : I → Ω' → ℝ} (hG : IsGaussianProcess Y Q)
    (h0 : ∀ i, Q[Y i] = 0)
    (h : ∀ c : I → ℝ, TendstoInDistribution (fun n ω ↦ ∑ i, c i * X n ω i)
      atTop id (fun _ ↦ P)
      (gaussianReal 0 (∑ i, ∑ j, c i * c j * cov[Y i, Y j; Q]).toNNReal)) :
    TendstoInDistribution X atTop (fun ω i ↦ Y i ω) (fun _ ↦ P) Q := by
  refine tendstoInDistribution_of_linear_combinations fun c ↦ ?_
  have hY := (gaussian_linear_combination hG h0 c).2
  refine ⟨(h c).forall_aemeasurable, hY.aemeasurable, ?_⟩
  have hc := (h c).tendsto
  rw! [Measure.map_id] at hc
  rw! [hY.map_eq]
  exact hc

end OrientedLines.Whitt
