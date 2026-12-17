-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/Scalar/Sampling.lean.
module

public import OrientedLines.Whitt.GridVariance
public import OrientedLines.Whitt.Scalar.MartingaleCLT
public import Mathlib.Probability.Martingale.Basic

/-!
# Sampling a continuous-time martingale on deterministic grids

We identify the row sums with the increments between the two endpoints.
When `M² - B` is a martingale, we express each conditional variance in terms
of the corresponding increment of `B`.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped NNReal Topology

namespace OrientedLines.Whitt.Scalar.MartDiffArray

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

lemma condExp_increment {M : ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hM : Martingale M F P) {s u : ℝ≥0} (hsu : s ≤ u) :
    P[M u - M s | F s] =ᵐ[P] 0 := by
  refine (condExp_sub (hM.integrable u) (hM.integrable s) (F s)).trans ?_
  simpa only [sub_self] using (hM.condExp_ae_eq hsu).sub (hM.condExp_ae_eq (le_refl s))

lemma integrable_compensator {M B : ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} (h2 : ∀ t, MemLp (M t) 2 P)
    (hB : Martingale (fun t ω => M t ω ^ 2 - B t ω) F P) (t : ℝ≥0) : Integrable (B t) P := by
  rw [show B t = (fun ω => M t ω ^ 2) - (fun ω => M t ω ^ 2 - B t ω) from by
    funext ω; simp]
  exact (h2 t).integrable_sq.sub (hB.integrable t)

/-- Conditional variance on a deterministic interval of the time grid. -/
theorem condExp_sq_increment {M B : ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} (hM : Martingale M F P) (h2 : ∀ t, MemLp (M t) 2 P)
    (hB : Martingale (fun t ω => M t ω ^ 2 - B t ω) F P) {s u : ℝ≥0} (hsu : s ≤ u) :
    P[fun ω => (M u ω - M s ω) ^ 2 | F s] =ᵐ[P] P[B u - B s | F s] := by
  let Q := fun t ω => M t ω ^ 2 - B t ω
  have hi := integrable_compensator h2 hB
  have hQ : Integrable (Q u - Q s) P := (hB.integrable u).sub (hB.integrable s)
  have hY := (hi u).sub (hi s)
  let V : Ω → ℝ := fun ω => 2 * M s ω
  have hVD : Integrable (V * (M u - M s)) P :=
    ((h2 s).const_mul 2).integrable_mul ((h2 u).sub (h2 s))
  have hV : StronglyMeasurable[F s] V := (hM.stronglyMeasurable s).const_mul 2
  have hzero : P[V * (M u - M s) | F s] =ᵐ[P] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left hV hVD
      ((hM.integrable u).sub (hM.integrable s))).trans ?_
    filter_upwards [condExp_increment hM hsu] with ω he
    rw [Pi.mul_apply, he, Pi.zero_apply, mul_zero]
  rw [show (fun ω => (M u ω - M s ω) ^ 2) =
      (Q u - Q s) + (B u - B s) - V * (M u - M s) from by
    funext ω
    simp only [Q, V, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    ring]
  refine (condExp_sub (hQ.add hY) hVD (F s)).trans ?_
  have h0 : P[Q u - Q s | F s] =ᵐ[P] 0 := condExp_increment hB hsu
  filter_upwards [condExp_add hQ hY (F s), hzero, h0] with ω he hz hq
  rw [Pi.sub_apply, he, Pi.add_apply, hz, hq, Pi.zero_apply, zero_add, sub_zero]

variable (M : ℕ → ℝ≥0 → Ω → ℝ) (F : ℕ → Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (hM : ∀ n, Martingale (M n) (F n) P) (h2 : ∀ n s, MemLp (M n s) 2 P)
    (t : ℕ → ℕ → ℝ≥0) (ht : ∀ n, Monotone (t n)) (k : ℕ → ℕ)

/-- Row `n` consists of the first `k n` increments of `M n` along the grid `t n`. -/
noncomputable def ofGrid : MartDiffArray P where
  𝓕 n := ⟨fun i => F n (t n i), (F n).mono'.comp (ht n), fun _ => (F n).le _⟩
  d n i := M n (t n (i + 1)) - M n (t n i)
  k := k
  memLp n _ := (h2 n _).sub (h2 n _)
  mgdiff n i := condExp_increment (hM n) (ht n i.le_succ)
  adapted n i := ((hM n).stronglyMeasurable _).sub
    (((hM n).stronglyMeasurable _).mono ((F n).mono (ht n i.le_succ)))

lemma rowSum_ofGrid (n : ℕ) :
    (ofGrid M F P hM h2 t ht k).rowSum n = M n (t n (k n)) - M n (t n 0) := by
  funext ω
  exact Finset.sum_range_sub (fun i => M n (t n i) ω) (k n)

lemma condVar_ofGrid {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : ∀ n, Martingale (fun s ω => M n s ω ^ 2 - B n s ω) (F n) P) (n i : ℕ) :
    (ofGrid M F P hM h2 t ht k).condVar n i =ᵐ[P]
      P[B n (t n (i + 1)) - B n (t n i) | F n (t n i)] :=
  condExp_sq_increment (hM n) (h2 n) (hB n) (ht n i.le_succ)

/-- We transfer convergence of the bracket to the sampled predictable variance. -/
theorem tendstoInMeasure_predVar_ofGrid [IsProbabilityMeasure P] {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : ∀ n, Martingale (fun s ω => M n s ω ^ 2 - B n s ω) (F n) P)
    (hm : ∀ n, ∀ᵐ ω ∂P, Monotone (fun u => B n u ω))
    (hsmall : Tendsto (fun n => ∑ i ∈ Finset.range (k n),
      ∫ ω, (B n (t n (i+1)) ω - B n (t n i) ω) *
        min (B n (t n (i+1)) ω - B n (t n i) ω) 1 ∂P) atTop (𝓝 0))
    {Z : Ω → ℝ}
    (hV : TendstoInMeasure P (fun n => B n (t n (k n)) - B n (t n 0)) atTop Z) :
    TendstoInMeasure P (ofGrid M F P hM h2 t ht k).predVar atTop Z := by
  let A := ofGrid M F P hM h2 t ht k
  let D := fun n i => B n (t n (i + 1)) - B n (t n i)
  have hBad (n u) : StronglyMeasurable[F n u] (B n u) := by
    rw [show B n u = (fun ω => M n u ω * M n u ω) - (fun ω => M n u ω ^ 2 - B n u ω)
        from by funext ω; simp [pow_two]]
    exact (((hM n).stronglyMeasurable u).mul ((hM n).stronglyMeasurable u)).sub
      ((hB n).stronglyMeasurable u)
  have hD : ∀ n i, StronglyMeasurable[A.𝓕 n (i + 1)] (D n i) :=
    fun n i => (hBad n _).sub ((hBad n _).mono ((F n).mono (ht n i.le_succ)))
  have hBlim : TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range (k n), D n i ω)
      atTop Z := by
    rw [show (fun n ω => ∑ i ∈ Finset.range (k n), D n i ω) =
        (fun n => B n (t n (k n)) - B n (t n 0)) from by
      funext n ω
      exact Finset.sum_range_sub (fun i => B n (t n i) ω) (k n)]
    exact hV
  have hB1 (n) := integrable_compensator (h2 n) (hB n)
  have hnonneg (n i) : 0 ≤ᵐ[P] D n i := by
    filter_upwards [hm n] with ω hω
    exact sub_nonneg.mpr (hω (ht n i.le_succ))
  exact tendstoInMeasure_gridVariance A.𝓕 A.d D k hD (fun n _ => (hB1 n _).sub (hB1 n _)) hnonneg
      (condVar_ofGrid M F P hM h2 t ht k hB) hsmall hBlim

/-- The scalar CLT for deterministic samples of a sequence of martingales.
We assume the conditional Lindeberg condition for the sampled increments.
For the compensator of the square, we assume convergence in probability
of its total increment and convergence to zero of the expected sum of
each increment multiplied by its truncation at one. -/
theorem tendstoInDistribution_ofGrid [IsProbabilityMeasure P] {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : ∀ n, Martingale (fun s ω => M n s ω ^ 2 - B n s ω) (F n) P)
    (hm : ∀ n, ∀ᵐ ω ∂P, Monotone (fun u => B n u ω))
    (hsmall : Tendsto (fun n => ∑ i ∈ Finset.range (k n),
      ∫ ω, (B n (t n (i+1)) ω - B n (t n i) ω) *
        min (B n (t n (i+1)) ω - B n (t n i) ω) 1 ∂P) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} {σ2 : ℝ} (hσ2 : 0 ≤ σ2) (hY : HasLaw Y (gaussianReal 0 σ2.toNNReal) P')
    (hV : TendstoInMeasure P (fun n => B n (t n (k n)) - B n (t n 0)) atTop (fun _ => σ2))
    (hLindeberg : ∀ ε, 0 < ε → TendstoInMeasure P
      (fun n => (ofGrid M F P hM h2 t ht k).lindeberg n ε) atTop 0) :
    TendstoInDistribution (fun n => M n (t n (k n)) - M n (t n 0)) atTop Y (fun _ => P) P' := by
  let A := ofGrid M F P hM h2 t ht k
  have hPV := tendstoInMeasure_predVar_ofGrid M F P hM h2 t ht k hB hm hsmall hV
  rw [show (fun n => M n (t n (k n)) - M n (t n 0)) = A.rowSum from
    (funext (rowSum_ofGrid M F P hM h2 t ht k)).symm]
  exact A.mart_clt hσ2 hY hPV hLindeberg

end OrientedLines.Whitt.Scalar.MartDiffArray
