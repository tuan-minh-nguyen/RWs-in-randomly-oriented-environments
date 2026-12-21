module
public import OrientedLines.Model.ShiftedAdditiveMaximal

/-! # Stationarity at deterministic continuous times with an independent shift -/
@[expose] public section
open MeasureTheory Finset Filter
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete
variable {dfix R : ℕ} [NeZero R]

theorem lintegral_shiftedEnvAtTime_eq (t : ℝ) (F : ShiftedEnvironment dfix R→ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ q : ShiftedWalkSpace dfix R,
      F (shiftedTranslate (continuousPath 0 q.1.2 t) (q.1.1,q.2)) ∂shiftedAnnealedLaw dfix R)=
      ∫⁻ w,F w ∂shiftedEnvironmentLaw R dfix := by
  let A (n : ℕ) (g : ClockSpace) : ℝ≥0∞ := if (realizedJumpClock g).count t=n then 1 else 0
  have hA (n : ℕ) : Measurable (A n) := by
    have hh : A n=({g : ClockSpace | (realizedJumpClock g).count t=n}).indicator (fun _=> (1:ℝ≥0∞)) := by
      funext g; simp [A,Set.indicator]
    rw [hh]
    exact measurable_const.indicator (measurable_count t (measurableSet_singleton n))
  have hsum (g : ClockSpace) : (∑' n,A n g)=1 := by
    rw [tsum_eq_single ((realizedJumpClock g).count t)]
    · simp [A]
    · intro n hn
      simp [A,Ne.symm hn]
  have he (q : ShiftedWalkSpace dfix R) : F (shiftedTranslate (continuousPath 0 q.1.2 t) (q.1.1,q.2))=
      ∑' n,A n q.1.2.1*F (shiftedEnvAtJump n q) := by
    rw [tsum_eq_single ((realizedJumpClock q.1.2.1).count t)]
    · simp [A,shiftedEnvAtJump,continuousPath]
    · intro n hn
      simp [A,Ne.symm hn]
  simp_rw [he]
  have hmeas (n : ℕ) : AEMeasurable (fun q : ShiftedWalkSpace dfix R=>A n q.1.2.1*F (shiftedEnvAtJump n q)) (shiftedAnnealedLaw dfix R) :=
    (((hA n).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).mul
      (hF.comp (measurable_shiftedEnvAtJump n))).aemeasurable
  rw [lintegral_tsum hmeas]
  simp_rw [lintegral_shifted_clock_mul_envAtJump _ _ (hA _) F hF]
  rw [ENNReal.tsum_mul_right,←lintegral_tsum (fun n=>(hA n).aemeasurable)]
  simp_rw [hsum,lintegral_const,measure_univ,mul_one,one_mul]

end OrientedLines
