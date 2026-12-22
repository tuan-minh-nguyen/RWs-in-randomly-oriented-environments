module
public import OrientedLines.Model.MixedPhysicalLimit
public import OrientedLines.Model.MixedMeanSquare
public import OrientedLines.Model.OneDirectionTheorem

/-! # Theorem 1.1 of the current manuscript

The statement combines the two path limits with the exact annealed mean square
displacement asymptotic for each of the three models. The only external proof input
is the continuous-time martingale functional central limit theorem of Whitt
(Theorem 2.1(ii)), represented by `ContinuousTimeWhitt`.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal Topology
namespace OrientedLines

theorem mixedLimitDeviation_two : mixedLimitDeviation 2 = LineModel.two.limitCoeff := by
  funext i
  unfold mixedLimitDeviation mixedLimitCovariance LineModel.limitCoeff LineModel.dfix LineModel.limitDeviation
  by_cases hi : i.val<2
  · rw [if_pos rfl,if_pos hi,if_pos hi,if_pos rfl,Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)]
    congr 1
    norm_num
  · rw [if_pos rfl,if_neg hi,if_neg hi,Real.sqrt_one]

theorem mixedLimitDeviation_three : mixedLimitDeviation 3 = LineModel.three.limitCoeff := by
  funext i
  have hi : i.val<3 := i.isLt
  unfold mixedLimitDeviation mixedLimitCovariance LineModel.limitCoeff LineModel.dfix LineModel.limitDeviation
  rw [if_pos rfl,if_pos hi,if_neg (by decide : ¬(3:ℕ)=2),if_pos hi,
    Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)]
  congr 1
  norm_num

/-- Quenched convergence for every one of the models in the manuscript. -/
theorem ae_quenched_invariance_principle (W : ContinuousTimeWhitt) (m : LineModel)
    (B : StandardBrownianModel) : ∀ᵐ ω ∂environmentLaw m.dfix,
    TendstoInDistribution
      (fun T : ℝ≥0=>scaledPath (spatialScale m.dfix m.logExponent T) T) atTop
      (B.scaledPath m.limitCoeff) (fun _=>quenchedLaw ω 0) B.P := by
  cases m
  · exact ae_quenched_oneDirection_physical B
  · have hh := ae_quenched_mixed_physical W (dfix:=2) (Or.inl rfl) 107 le_rfl B
    rw [mixedLimitDeviation_two,show (1:ℝ)/iterationPower 2=LineModel.two.logExponent by norm_num [iterationPower,LineModel.logExponent]] at hh
    exact hh
  · have hh := ae_quenched_mixed_physical W (dfix:=3) (Or.inr rfl) 107 le_rfl B
    rw [mixedLimitDeviation_three,show (1:ℝ)/iterationPower 3=LineModel.three.logExponent by norm_num [iterationPower,LineModel.logExponent]] at hh
    exact hh

theorem annealed_invariance_principle (W : ContinuousTimeWhitt) (m : LineModel)
    (B : StandardBrownianModel) :
    TendstoInDistribution
      (fun T : ℝ≥0=>fun p : Environment m.dfix×WalkSpace=>scaledPath (spatialScale m.dfix m.logExponent T) T p.2)
      atTop (B.scaledPath m.limitCoeff) (fun _=>annealedLaw m.dfix 0) B.P :=
  annealed_of_quenched (environmentLaw m.dfix) (quenchedKernel m.dfix 0) B.P
    (fun T=>scaledPath (spatialScale m.dfix m.logExponent T) T)
    (B.scaledPath m.limitCoeff) (fun _=>measurable_scaledPath _ _)
    (by simpa only [quenchedKernel_apply] using ae_quenched_invariance_principle W m B)

/-- The exact leading term of the annealed mean square displacement in Theorem 1.1. -/
noncomputable def leadingMeanSquare : LineModel → ℝ → ℝ
  | .one => fun t => Real.pi⁻¹*t*Real.log t
  | .two => fun t => 2*(3/(2*Real.pi))^(2/3:ℝ)*t*(Real.log t)^(2/3:ℝ)
  | .three => fun t => 3*Real.sqrt (2/Real.pi)*t*Real.sqrt (Real.log t)

theorem annealedMeanSquare_asymptotic (m : LineModel) :
    annealedMeanSquare m.dfix ~[atTop] leadingMeanSquare m := by
  cases m
  · exact annealedMeanSquare_one_asymptotic
  · exact annealedMeanSquare_two_asymptotic
  · exact annealedMeanSquare_three_asymptotic

/-- The entire current Theorem 1.1, conditional on the cited Whitt theorem. -/
theorem invariance_principle_current (W : ContinuousTimeWhitt) (m : LineModel) (B : StandardBrownianModel) :
    (∀ᵐ ω ∂environmentLaw m.dfix,
      TendstoInDistribution (fun T : ℝ≥0=>scaledPath (spatialScale m.dfix m.logExponent T) T)
        atTop (B.scaledPath m.limitCoeff) (fun _=>quenchedLaw ω 0) B.P) ∧
    TendstoInDistribution
      (fun T : ℝ≥0=>fun p : Environment m.dfix×WalkSpace=>scaledPath (spatialScale m.dfix m.logExponent T) T p.2)
      atTop (B.scaledPath m.limitCoeff) (fun _=>annealedLaw m.dfix 0) B.P ∧
    annealedMeanSquare m.dfix ~[atTop] leadingMeanSquare m :=
  ⟨ae_quenched_invariance_principle W m B,annealed_invariance_principle W m B,annealedMeanSquare_asymptotic m⟩

end OrientedLines
