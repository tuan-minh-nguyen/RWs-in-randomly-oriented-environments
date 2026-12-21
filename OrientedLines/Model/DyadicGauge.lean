module

public import OrientedLines.Model.DyadicTrace
public import OrientedLines.Model.GaugeEnergy

/-! # Changing the Fourier parameter in the normalized gradient entries -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

theorem meanStepT_le_inv_sq (dfix : ℕ) (hν : 0 < ν) (hs : ν ≤ S) :
    meanStepT dfix S ν ≤ (ν^2)⁻¹ := by
  have hS : 0 < S := hν.trans_le hs
  have h1 : ν ≤ Real.sqrt (S*ν) :=
    (Real.le_sqrt hν.le (by positivity)).mpr (by nlinarith)
  unfold meanStepT
  split <;> apply (inv_le_inv₀ (by positivity) (by positivity)).mpr <;> nlinarith

theorem meanStepT_sqrt_le (dfix : ℕ) (hν : 0 < ν) (hs : ν ≤ S) :
    Real.sqrt (meanStepT dfix S ν) ≤ ν⁻¹ := by
  rw [Real.sqrt_le_iff,inv_pow]
  exact ⟨by positivity,meanStepT_le_inv_sq dfix hν hs⟩

private theorem gauge_log_bounds {T e : ℝ} (hs : 0 < S) (ht : 0 < T) (he : e ≤ 1)
    (hu : T/S ≤ 1+e) (hv : S/T ≤ 1+e) :
    1/2 ≤ T/S ∧ T/S ≤ 2 ∧ |Real.log (T/S)| ≤ e := by
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < T/S)
  have hinv := Real.log_le_sub_one_of_pos (by positivity : 0 < S/T)
  rw [← inv_div,Real.log_inv,inv_div] at hinv
  refine ⟨(le_div_iff₀ hs).mpr ?_,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have h := (div_le_iff₀ ht).mp (show S/T ≤ 2 by linarith)
  linarith

theorem gradientEntry_eq_coarseForm (l : ℕ) (hd : 0 < dfix)
    (hν : 0 < ν) {T : ℝ} (ht : 0 < T) (a : Axis → ℝ) (ha : ∀ i, 0 < a i) (i : Axis) :
    let m := dyadicMultipliers dfix ht hν l
    let p : Axis → ℝ := Pi.single i 1
    let q : Axis → ℝ := 0
    gradientEntry l hν m a i =
      ∫ ω, (dyadicBox l).coarseForm (fun _ _ => ν) (multiplierPlaquette m ω)
        (fun j => p j/Real.sqrt (a j)) (fun j => q j*Real.sqrt (a j)) ∂environmentLaw dfix := by
  intro m p q
  rw [← dyadicEnergy_eq_coarseForm l hν m a p q,dyadicEnergy_single l hν m a ha (dyadic_canonical hd hν l ht)]
  simp [q]

/-- We change the Fourier parameter from S to T and keep the old
normalization. For three oriented directions the difference vanishes. -/
theorem exists_dyadic_gradient_change :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {dfix : ℕ} (_hdim : dfix = 2 ∨ dfix = 3) (l : ℕ)
      (S T ν e : ℝ) (hν : 1 ≤ ν) (hs : ν ≤ S) (hT : 0 < T),
      let hν₀ : 0 < ν := zero_lt_one.trans_le hν
      let m := dyadicMultipliers dfix (hν₀.trans_le hs) hν₀ l
      let m' := dyadicMultipliers dfix hT hν₀ l
      let a := lineWeights dfix S ν
      0 ≤ e → e ≤ 1 → T/S ≤ 1+e → S/T ≤ 1+e →
      ∀ i, gradientEntry l hν₀ m a i ≤ 2 →
        |gradientEntry l hν₀ m' a i - gradientEntry l hν₀ m a i| ≤
          (if dfix=2 then C*e*Real.sqrt (meanStepT dfix S ν) else 0) := by
  obtain ⟨C,hC,h⟩ := exists_gauge_energy_difference_constant 2 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro dfix hdim l S T ν e hν hs hT hν₀ m m' a he he' hu hv i hG
  have hs₀ := hν₀.trans_le hs
  rcases hdim with rfl|rfl
  · obtain ⟨hlo,hhi,hlog⟩ := gauge_log_bounds hs₀ hT he' hu hv
    let p := (Pi.single i 1 : Axis → ℝ)
    have hp : (∑ j, (p j)^2) + ∑ j, ((0:Axis → ℝ) j)^2 = 1 := by simp [p,Pi.single_apply]
    have h1 := h (dyadicBox l) (2^l) l (fun _ => rfl) le_rfl S T ν hs₀ hT hν hs hlo hhi p 0
    dsimp only at h1
    rw [hp,mul_one,mul_one] at h1
    have ha := lineWeights_pos 2 hs₀ hν₀
    rw [gradientEntry_eq_coarseForm l (by decide : 0 < 2) hν₀ hs₀ a ha i] at hG
    rw [gradientEntry_eq_coarseForm l (by decide : 0 < 2) hν₀ hT a ha i,
      gradientEntry_eq_coarseForm l (by decide : 0 < 2) hν₀ hs₀ a ha i]
    refine (h1 hG).trans ?_
    rw [if_pos rfl,meanStepT,if_pos rfl,_root_.mul_inv_rev]
    gcongr
  · have heq : m = m' := dyadicStreamCutoff_three_parameter_eq hs₀ hT hν₀ l
    rw [heq,sub_self,abs_zero,if_neg (by decide)]

end OrientedLines
