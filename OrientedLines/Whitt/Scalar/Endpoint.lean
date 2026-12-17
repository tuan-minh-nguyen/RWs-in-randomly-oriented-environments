-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/Scalar/Endpoint.lean.
module

public import OrientedLines.Whitt.Scalar.GridJumps
public import OrientedLines.Whitt.GridMesh

/-!
# Gaussian limit of a martingale increment on a fixed time interval

This is the one-dimensional marginal conclusion in Whitt, Theorem 2.1(ii),
for martingales on a common probability space with continuous brackets.
We sample on regular grids, choosing their sizes so that the conditional
Lindeberg condition and convergence of the predictable variances hold
on the same sequence of grids.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace OrientedLines.Whitt.Scalar

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The conditional Lindeberg condition holds on all sufficiently fine
regular grids, with a separate deterministic lower bound for each row. -/
theorem exists_regularGrid_lindeberg {T : ℝ≥0}
    {M : ℕ → ℝ≥0 → Ω → ℝ} {F : ℕ → Filtration ℝ≥0 mΩ}
    (hM : ∀ n, Martingale (M n) (F n) P) (h2 : ∀ n s, MemLp (M n s) 2 P)
    (hr : ∀ n, ∀ᵐ ω ∂P, ∀ s, ContinuousWithinAt (fun u => M n u ω) (Ioi s) s)
    (hl : ∀ n, ∀ᵐ ω ∂P, ∀ s, ∃ l, Tendsto (fun u => M n u ω) (𝓝[<] s) (𝓝 l))
    {J : ℕ → Ω → ℝ}
    (hJ : ∀ n, Integrable (J n) P) (hJ0 : ∀ n, 0 ≤ᵐ[P] J n)
    (hj : ∀ n, ∀ᵐ ω ∂P, ∀ s ∈ Ioc 0 T,
      (M n s ω - Function.leftLim (fun u => M n u ω) s) ^ 2 ≤ J n ω)
    (hlim : Tendsto (fun n => ∫ ω, J n ω ∂P) atTop (𝓝 0))
    : ∃ R : ℕ → ℕ, ∀ r : ℕ → ℕ, (∀ n, R n ≤ r n) →
      let A := MartDiffArray.ofGrid M F P hM h2 (fun n => regularGrid T (r n))
        (fun n => regularGrid_mono T (r n)) r
      ∀ ε, 0 < ε → TendstoInMeasure P (fun n => A.lindeberg n ε) atTop 0 := by
  obtain ⟨R, hR⟩ := exists_grid_lindeberg hM h2 hr hl hJ hJ0 hj hlim
    (fun _ => regularGrid T) (fun _ => regularGrid_mono T)
    (fun _ => regularGrid_end_le T) (fun _ => regularGrid_mesh T)
  exact ⟨R, fun r h => hR r h r (fun _ => le_rfl)⟩

/-- We assume a square-integrable càdlàg martingale in each row. We control
the squared jumps by an integrable random variable whose expectation tends
to zero. At time `T` we assume convergence in probability of the bracket
increment to the variance of the Gaussian limit. -/
theorem tendstoInDistribution_increment {T : ℝ≥0}
    {M B : ℕ → ℝ≥0 → Ω → ℝ} {F : ℕ → Filtration ℝ≥0 mΩ}
    (hM : ∀ n, Martingale (M n) (F n) P) (h2 : ∀ n s, MemLp (M n s) 2 P)
    (hr : ∀ n, ∀ᵐ ω ∂P, ∀ s, ContinuousWithinAt (fun u => M n u ω) (Ioi s) s)
    (hl : ∀ n, ∀ᵐ ω ∂P, ∀ s, ∃ l, Tendsto (fun u => M n u ω) (𝓝[<] s) (𝓝 l))
    {J : ℕ → Ω → ℝ}
    (hJ : ∀ n, Integrable (J n) P) (hJ0 : ∀ n, 0 ≤ᵐ[P] J n)
    (hj : ∀ n, ∀ᵐ ω ∂P, ∀ s ∈ Ioc 0 T,
      (M n s ω - Function.leftLim (fun u => M n u ω) s) ^ 2 ≤ J n ω)
    (hlim : Tendsto (fun n => ∫ ω, J n ω ∂P) atTop (𝓝 0))
    (hB : ∀ n, Martingale (fun s ω => M n s ω ^ 2 - B n s ω) (F n) P)
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun u => B n u ω))
    (hm : ∀ n, ∀ᵐ ω ∂P, Monotone (fun u => B n u ω))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} {σ2 : ℝ} (hσ2 : 0 ≤ σ2) (hY : HasLaw Y (gaussianReal 0 σ2.toNNReal) P')
    (hV : TendstoInMeasure P (fun n => B n T - B n 0) atTop (fun _ => σ2)) :
    TendstoInDistribution (fun n => M n T - M n 0) atTop Y (fun _ => P) P' := by
  let t := fun _ : ℕ => regularGrid T
  have ht : ∀ n k, Monotone (t n k) := fun _ => regularGrid_mono T
  have hT : ∀ n k, t n k k ≤ T := fun _ => regularGrid_end_le T
  obtain ⟨R, hR⟩ := exists_regularGrid_lindeberg hM h2 hr hl hJ hJ0 hj hlim
  have hB1 (n) := MartDiffArray.integrable_compensator (h2 n) (hB n)
  obtain ⟨K, hK⟩ := exists_grid_sum_integral_min hB1 hc hm t ht hT (fun _ => regularGrid_mesh T)
  let r (n : ℕ) := max (R n) (K n) + 1
  have hrR (n) : R n ≤ r n := (le_max_left _ _).trans (Nat.le_succ _)
  have hrK (n) : K n ≤ r n := (le_max_right _ _).trans (Nat.le_succ _)
  have hend (n) : t n (r n) (r n) = T := regularGrid_end T (Nat.succ_pos _)
  have hstart (n) : t n (r n) 0 = 0 := regularGrid_zero T _
  have hv : TendstoInMeasure P
      (fun n => B n (t n (r n) (r n)) - B n (t n (r n) 0)) atTop (fun _ => σ2) := by
    simp only [hend, hstart]
    exact hV
  have h := MartDiffArray.tendstoInDistribution_ofGrid M F P hM h2
    (fun n => t n (r n)) (fun n => ht n (r n)) r hB hm (hK r hrK r (fun _ => le_rfl))
    hσ2 hY hv (hR r hrR)
  simpa only [hend, hstart] using h

end OrientedLines.Whitt.Scalar
