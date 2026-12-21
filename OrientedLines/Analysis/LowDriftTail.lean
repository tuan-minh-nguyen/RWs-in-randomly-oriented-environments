module

public import OrientedLines.Analysis.CutoffTranslation
public import OrientedLines.Analysis.FourierEnergy
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Fourier tail of the low-frequency disk -/

@[expose] public section
open MeasureTheory Set Finset AddCircle
open scoped ENNReal Topology
namespace OrientedLines.Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {ι : Type*} [Fintype ι]

theorem ae_lowIndicator {σ : ι→ℝ} (hσ : ∀ j,0<σ j) {r : ℝ} (hr : 0<r) :
    let K := ballComplCutoff (T:=2*Real.pi) hσ hr
    (⇑(torusCharLp (T:=2*Real.pi) (0 : ι→ℤ)-indicatorLp K)) =ᵐ[torusMeasure ι (2*Real.pi)]
      {θ | torusRadius θ<r}.indicator (fun _ => (1:ℂ)) := by
  dsimp only
  let K := ballComplCutoff (T:=2*Real.pi) hσ hr
  filter_upwards [Lp.coeFn_sub (torusCharLp (T:=2*Real.pi) (0 : ι→ℤ)) (indicatorLp K),
    (memLp_torusChar (T:=2*Real.pi) (0 : ι→ℤ) 2).coeFn_toLp,
    (memLp_indicator_cutoff K).coeFn_toLp] with θ h1 h2 h3
  rw [h1,Pi.sub_apply,torusCharLp,h2,indicatorLp,h3,torusChar_zero]
  by_cases hθ : r≤torusRadius θ
  · rw [indicator_of_mem ((mem_ballComplCutoff_iff_radius hσ hr θ).mpr hθ),
      indicator_of_notMem (show θ∉{θ | torusRadius θ<r} from not_lt.mpr hθ),sub_self]
  · rw [indicator_of_notMem (fun hm => hθ ((mem_ballComplCutoff_iff_radius hσ hr θ).mp hm)),
      indicator_of_mem (show θ∈{θ | torusRadius θ<r} from lt_of_not_ge hθ),sub_zero]

theorem norm_sq_torusTranslate_lowIndicator_sub_le (hι : Fintype.card ι=2)
    {σ : ι→ℝ} (hσ : ∀ j,0<σ j) {r : ℝ} (hr : 0<r) (hr1 : r≤1/2)
    (t : ι→AddCircle (2*Real.pi)) (ht : torusRadius t≤r/2) :
    let K := ballComplCutoff (T:=2*Real.pi) hσ hr
    let f := torusCharLp (T:=2*Real.pi) (0 : ι→ℤ)-indicatorLp K
    ‖torusTranslate t f-f‖^2≤r*torusRadius t/Real.pi := by
  dsimp only
  let μ := torusMeasure ι (2*Real.pi)
  let K := ballComplCutoff (T:=2*Real.pi) hσ hr
  let f := torusCharLp (T:=2*Real.pi) (0 : ι→ℤ)-indicatorLp K
  let δ := torusRadius t
  let A := {θ : ι→AddCircle (2*Real.pi) | torusRadius θ<r}
  let B := {θ : ι→AddCircle (2*Real.pi) | r-δ≤torusRadius θ ∧ torusRadius θ<r+δ}
  let F := torusTranslate t f-f
  let g := B.indicator (fun _ => (1:ℝ))
  have hδ : 0≤δ := torusRadius_nonneg _
  have hB : MeasurableSet B := (measurableSet_torusRadius_ge (ι:=ι) (r-δ)).inter
    (measurableSet_torusRadius_lt (r+δ))
  have hgi : Integrable g μ := (integrable_const _).indicator hB
  have hFi : Integrable (fun θ => ‖F θ‖^2) μ :=
    (Lp.memLp F).integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hco : ⇑f=ᵐ[μ] A.indicator (fun _ => (1:ℂ)) := ae_lowIndicator hσ hr
  have hmain : ∀ᵐ θ ∂μ, ‖F θ‖^2≤g θ := by
    filter_upwards [Lp.coeFn_sub (torusTranslate t f) f,coeFn_torusTranslate t f,
      (measurePreserving_torus_add t).quasiMeasurePreserving.ae hco,hco] with θ h1 h2 h3 h4
    change F θ=(torusTranslate t f) θ-f θ at h1
    rw [h1,h2,h3,h4]
    have hupper := torusRadius_add_le θ t
    have hlower := torusRadius_shift_lower θ t
    change torusRadius (θ+t)≤torusRadius θ+δ at hupper
    change torusRadius θ-δ≤torusRadius (θ+t) at hlower
    have hg : 0≤g θ := indicator_nonneg (fun _ _=>zero_le_one) _
    by_cases hθ : θ∈A <;> by_cases hθt : θ+t∈A
    · rw [indicator_of_mem hθ,indicator_of_mem hθt,sub_self,norm_zero]
      simpa using hg
    · have hθ' : torusRadius θ<r := hθ
      have hθt' : r≤torusRadius (θ+t) := le_of_not_gt hθt
      have hb : θ∈B := ⟨by linarith,by linarith⟩
      rw [indicator_of_mem hθ,indicator_of_notMem hθt,show g θ=1 from indicator_of_mem hb _]
      norm_num
    · have hθ' : r≤torusRadius θ := le_of_not_gt hθ
      have hθt' : torusRadius (θ+t)<r := hθt
      have hb : θ∈B := ⟨by linarith,by linarith⟩
      rw [indicator_of_notMem hθ,indicator_of_mem hθt,show g θ=1 from indicator_of_mem hb _]
      norm_num
    · rw [indicator_of_notMem hθ,indicator_of_notMem hθt,sub_self,norm_zero]
      simpa using hg
  change ‖F‖^2≤r*δ/Real.pi
  rw [norm_sq_torusLp_integral]
  refine (integral_mono_ae hFi hgi hmain).trans_eq ?_
  rw [show g=B.indicator (fun _ => (1:ℝ)) from rfl,integral_indicator_const _ hB,smul_eq_mul,
    measureReal_torusRadius_band hι hr hδ (by linarith) (by linarith),mul_one]

/-- The Fourier tail of the disk indicator has squared mass at most C r/D. -/
theorem exists_lowIndicator_coeff_tail_bound :
    ∃ C : ℝ, 0<C ∧ ∀ (e : Fin 2≃ι) (σ : ι→ℝ) (hσ : ∀ j,0<σ j)
      (r D : ℝ) (hr : 0<r) (hr1 : r≤1/2) (_hD : 4/r≤D),
      let K := ballComplCutoff (T:=2*Real.pi) hσ hr
      let f := torusCharLp (T:=2*Real.pi) (0 : ι→ℤ)-indicatorLp K
      (∑' k : ι→ℤ, if 1<((k (e 0):ℝ)/D)^2+((k (e 1):ℝ)/D)^2
        then ‖torusCoeff f k‖^2 else 0)≤C*r/D := by
  obtain ⟨C,hC,h⟩ := exists_torusCoeff_tail_bound (ι:=ι)
  refine ⟨2*C,by positivity,?_⟩
  intro e σ hσ r D hr hr1 hD
  dsimp only
  have hι : Fintype.card ι=2 := by rw [Fintype.card_congr e.symm]; rfl
  have hDr : 4≤D*r := (div_le_iff₀ hr).mp hD
  have hD0 : 1≤D := ((le_div_iff₀ hr).mpr (by linarith : 1*r≤4)).trans hD
  have hDpos := zero_lt_one.trans_le hD0
  let K := ballComplCutoff (T:=2*Real.pi) hσ hr
  let f := torusCharLp (T:=2*Real.pi) (0 : ι→ℤ)-indicatorLp K
  refine (h e f D (2*r/D) ?_).trans_eq (by ring)
  intro t ht u hu
  let x := tailShift e D t u
  have hx := torusRadius_tailShift_le e hD0 ht hu
  have hx' : torusRadius x≤r/2 := hx.trans ((div_le_iff₀ hDpos).mpr (by nlinarith))
  refine (norm_sq_torusTranslate_lowIndicator_sub_le hι hσ hr hr1 x hx').trans ?_
  calc
    _ ≤ r*(2/D)/Real.pi := by gcongr
    _ = (2*r/D)/Real.pi := by ring
    _ ≤ _ := div_le_self (by positivity) (by linarith [Real.pi_gt_three])

end OrientedLines.Analysis
