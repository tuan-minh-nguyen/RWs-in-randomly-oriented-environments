module
public import OrientedLines.Model.LowFrequencyMaximal
public import OrientedLines.Model.ShiftedDrift
public import OrientedLines.Model.ShiftedCompletedPath

/-! # Low-frequency drift estimate with the independent cell shift -/
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {dfix R : ℕ} [NeZero R]

/-- The low-frequency field depends only on the cut-off set, not on
the positive weights in the Fourier symbol. -/
theorem lowFreqDrift_ballComplCutoff_eq
    (i : OrientedAxis dfix) {σ τ : {j : Axis // j≠i.1}→ℝ}
    (hσ : ∀ j,0<σ j) (hτ : ∀ j,0<τ j) {r : ℝ} (hr : 0<r) :
    lowFreqDrift i (ballComplCutoff (T:=2*Real.pi) hσ hr)=
      lowFreqDrift i (ballComplCutoff (T:=2*Real.pi) hτ hr) := by
  rw [lowFreqDrift,lowFreqDrift,indicatorLp_eq_of_cutoff_set_eq _ _]
  simp

set_option maxHeartbeats 1200000 in
theorem shifted_lowFrequency_drift_tail_of_v8 {C : ℝ} (_hC : 0<C)
    (h : ∀ (i : OrientedAxis dfix) {r : ℝ} (hr : 0<r) (S : ℝ≥0) (hS : 1≤(S:ℝ)),
      let K := ballComplCutoff (T:=2*Real.pi)
        (fun _ : {j : Axis // j≠i.1}=>by norm_num : ∀ _ : {j : Axis // j≠i.1},0<(1/2:ℝ))
        (inv_pos.2 hr)
      let v := realPartLp (lowFreqDrift i K)
      (∫⁻ q : Environment dfix×WalkSpace,⨆ t : Set.Iic S,
        ENNReal.ofReal ((walkOccupation (fun x=>v (translate x q.1)) t.1 q.2)^8)
        ∂annealedLaw dfix 0)≤ENNReal.ofReal (C*(S:ℝ)^4*(1+Real.log (1+S/r^2))^4))
    (i : OrientedAxis dfix) {r : ℝ} (hr : 0<r)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) (S : ℝ≥0) (hS : 1≤(S:ℝ)) {x : ℝ} (hx : 0<x) :
    let K := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hr)
    let v := cutoffLowDrift σ K
    shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤S,
      x< |walkOccupation (fun z=>v (shiftedTranslate z (q.1.1,q.2)).1 i.1) t q.1.2|}≤
      ENNReal.ofReal (C*(S:ℝ)^4*(1+Real.log (1+S/r^2))^4)/ENNReal.ofReal (x^8) := by
  dsimp only
  let K := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hr)
  let K₀ := ballComplCutoff (T:=2*Real.pi)
    (fun _ : {j : Axis // j≠i.1}=>by norm_num : ∀ _ : {j : Axis // j≠i.1},0<(1/2:ℝ)) (inv_pos.mpr hr)
  let f := realPartLp (lowFreqDrift i K₀)
  have hf : Measurable (f : Environment dfix→ℝ) := (Lp.stronglyMeasurable f).measurable
  have hv (ω : Environment dfix) : cutoffLowDrift σ K ω i.1=f ω := by
    have hi := i.2
    simp only [cutoffLowDrift,dif_pos hi]
    exact congrArg (fun z=>realPartLp z ω) (lowFreqDrift_ballComplCutoff_eq i (hσ i) (fun _=>by norm_num) (inv_pos.mpr hr))
  have h' := h i hr S hS
  dsimp only at h'
  let F := fun q : Environment dfix×WalkSpace=>⨆ t : Iic S,
    ENNReal.ofReal ((walkOccupation (fun z=>f (translate z q.1)) t.1 q.2)^8)
  have hF' : F=fun q=>(occupationRunningSquare (fun z=>f (translate z q.1)) S q.2)^4 := by
    funext q
    simp only [F,occupationRunningSquare,ENNReal.iSup_pow,←ENNReal.ofReal_pow (sq_nonneg _),←pow_mul]
  have hF : Measurable F := by
    rw [hF']
    exact (measurable_annealed_occupationRunningSquare f hf S).pow_const 4
  have hproj : (∫⁻ q : ShiftedWalkSpace dfix R,F q.1 ∂shiftedAnnealedLaw dfix R) =
      ∫⁻ q,F q ∂annealedLaw dfix 0 :=
    (measurePreserving_fst (μ:=annealedLaw dfix 0) (ν:=cellShiftLaw R)).lintegral_comp hF
  change (∫⁻ q,F q ∂annealedLaw dfix 0)≤_ at h'
  have hM := meas_ge_le_lintegral_div (μ:=shiftedAnnealedLaw dfix R)
    (f:=fun q : ShiftedWalkSpace dfix R=>F q.1) (ε:=ENNReal.ofReal (x^8))
    (hF.comp measurable_fst).aemeasurable (by positivity) ENNReal.ofReal_ne_top
  refine (measure_mono (μ:=shiftedAnnealedLaw dfix R)
    (t:={q : ShiftedWalkSpace dfix R | ENNReal.ofReal (x^8)≤F q.1}) ?_).trans (hM.trans ?_)
  · rintro q ⟨t,ht,htail⟩
    change ENNReal.ofReal (x^8)≤F q.1
    refine le_trans ?_ (le_iSup (fun u : Iic S=>ENNReal.ofReal
      ((walkOccupation (fun z=>f (translate z q.1.1)) u.1 q.1.2)^8)) ⟨t,ht⟩)
    change x< |walkOccupation (fun z=>cutoffLowDrift σ K (translate z q.1.1) i.1) t q.1.2| at htail
    simp only [hv] at htail
    change x< |walkOccupation (fun z=>f (translate z q.1.1)) t q.1.2| at htail
    apply ENNReal.ofReal_le_ofReal
    have hpow := pow_le_pow_left₀ hx.le htail.le 8
    have heq (y : ℝ) : |y|^8=y^8 := by rw [show (8:ℕ)=2*4 by decide,pow_mul,pow_mul,sq_abs]
    simpa only [heq] using hpow
  · rw [hproj]
    exact ENNReal.div_le_div_right h' _
end OrientedLines
