module

public import OrientedLines.Analysis.ReferenceIntegral
public import OrientedLines.Model.DyadicDefect

/-! # The integral and the leading coefficient of the reference fields -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

private theorem exists_transverse_order (hdim : dfix = 2 ∨ dfix = 3) (S ν : ℝ)
    (i : OrientedAxis dfix) :
    ∃ e : Fin 2 ≃ {j : Axis // j ≠ i.1},
      lineStreamDiagonal dfix S ν i (e 0) = S ∧
      lineStreamDiagonal dfix S ν i (e 1) = (if dfix=2 then ν else S) := by
  classical
  let e₀ := (Fintype.equivFinOfCardEq (card_transverse_axes i.1)).symm
  rcases hdim with rfl|rfl
  · have hi : (2:Axis) ≠ i.1 := by
      have h := i.2
      intro he
      rw [← he] at h
      exact (lt_irrefl 2) h
    let j : {j : Axis // j ≠ i.1} := ⟨2,hi⟩
    let e := e₀.trans (Equiv.swap (e₀ 1) j)
    have he : e 1 = j := Equiv.swap_apply_left _ _
    have h0 : (e 0).val ≠ (2:Axis) := by
      intro h
      have h' : e 0 = j := Subtype.ext h
      exact (by decide : (0:Fin 2) ≠ 1) (e.injective (h'.trans he.symm))
    have hlt : (e 0).val.val < 2 := by
      by_contra! hc
      apply h0
      apply Fin.ext
      change (e 0).val.val = 2
      omega
    exact ⟨e,if_pos hlt,by rw [he]; rfl⟩
  · exact ⟨e₀,if_pos (e₀ 0).val.isLt,by rw [if_neg (by decide : 3 ≠ 2)]; exact if_pos (e₀ 1).val.isLt⟩

/-- The same integral occurs on every oriented transverse plane. -/
theorem line_referenceIntegral_eq (hdim : dfix = 2 ∨ dfix = 3)
    (hs : 0 < S) (hν : 0 < ν) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) (hR' : R ≤ 1)
    (i j : OrientedAxis dfix) :
    let hσ := lineStreamDiagonal_pos (dfix:=dfix) hs hν
    referenceIntegral (hσ i) hr R = referenceIntegral (hσ j) hr R := by
  intro hσ
  obtain ⟨e,he,he'⟩ := exists_transverse_order hdim S ν i
  obtain ⟨f,hf,hf'⟩ := exists_transverse_order hdim S ν j
  apply mul_left_cancel₀ (by positivity : (2*Real.pi)^2 ≠ 0)
  rw [referenceIntegral_plane e (hσ i) hr hR hR',referenceIntegral_plane f (hσ j) hr hR hR']
  simp only [he,he',hf,hf']

theorem line_referenceIntegral_bounds (hdim : dfix = 2 ∨ dfix = 3)
    (hs : 0 < S) (hν : 0 < ν) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) (hR' : R ≤ 1)
    (i : OrientedAxis dfix) :
    let I := referenceIntegral (lineStreamDiagonal_pos hs hν i) hr R
    let c := ν*meanStepT dfix S ν/Real.pi
    0 ≤ I-c*Real.log (R/r) ∧ I-c*Real.log (R/r) ≤ c*R^2/4 := by
  obtain ⟨e,he,he'⟩ := exists_transverse_order hdim S ν i
  have hprod : (∏ j, lineStreamDiagonal dfix S ν i j) = S*(if dfix=2 then ν else S) := by
    rw [← Equiv.prod_comp e,Fin.prod_univ_two,he,he']
  have h := referenceIntegral_bounds (card_transverse_axes i.1) (lineStreamDiagonal_pos hs hν i)
    hr hR hR'
  have hc : (Real.pi * Real.sqrt (∏ j, lineStreamDiagonal dfix S ν i j))⁻¹ =
      ν*meanStepT dfix S ν/Real.pi := by
    rw [hprod]
    unfold meanStepT
    split
    · field_simp
    · rw [Real.sqrt_mul_self hs.le]; field_simp
  dsimp only at h
  rw [hc] at h
  exact h

/-- Equation (reference.integral) at R = 2^l and L = 2^(l+n),
after the factor 2/S in (stationary.gradient). -/
theorem dyadic_referenceIntegral_error (hdim : dfix = 2 ∨ dfix = 3)
    (hν : 3 ≤ ν) (hs : ν ≤ S) (l n : ℕ) (i : OrientedAxis dfix) :
    let hσ := lineStreamDiagonal_pos (dfix:=dfix) (by linarith : 0 < S) (by linarith : 0 < ν)
    let I := referenceIntegral (hσ i) (by positivity : 0 < (2:ℝ)⁻¹^(l+n)) ((2:ℝ)⁻¹^l)
    0 ≤ 2*I/S-meanStepB dfix S ν n ∧
      2*I/S-meanStepB dfix S ν n ≤ ((2:ℝ)^l)⁻¹^2 := by
  intro hσ I
  have hs₀ : 0 < S := by linarith
  have hν₀ : 0 < ν := by linarith
  have hr := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num) (Nat.le_add_right l n)
  obtain ⟨h₁,h₂⟩ := line_referenceIntegral_bounds hdim hs₀ hν₀ (by positivity : 0 < (2:ℝ)⁻¹^(l+n))
    hr (pow_le_one₀ (by positivity) (by norm_num)) i
  have hlog : Real.log ((2:ℝ)⁻¹^l/2⁻¹^(l+n)) = (n:ℝ)*Real.log 2 := by
    rw [inv_pow,inv_pow,inv_div_inv,log_dyadic_ratio]
  rw [hlog] at h₁ h₂
  let c := ν*meanStepT dfix S ν/Real.pi
  have h3 : c ≤ S := by
    rw [show c = ν*meanStepT dfix S ν/Real.pi by rfl,div_le_iff₀ Real.pi_pos]
    exact (mul_le_of_le_one_right hν₀.le (meanStepT_bounds hν hs dfix).2.2).trans
      (hs.trans (le_mul_of_one_le_right hs₀.le (by linarith [Real.pi_gt_three])))
  have he : 2*I/S-meanStepB dfix S ν n = (2/S)*(I-c*((n:ℝ)*Real.log 2)) := by
    unfold meanStepB c
    ring
  rw [he]
  refine ⟨mul_nonneg (by positivity) h₁,?_⟩
  have h4 : I-c*((n:ℝ)*Real.log 2) ≤ c*((2:ℝ)^l)⁻¹^2/4 := by simpa only [I,c,inv_pow] using h₂
  calc
    _ ≤ (2/S)*(S*((2:ℝ)^l)⁻¹^2/4) := mul_le_mul_of_nonneg_left
      (h4.trans (by gcongr)) (by positivity)
    _ = ((2:ℝ)^l)⁻¹^2/2 := by field_simp; norm_num
    _ ≤ _ := by linarith [sq_nonneg (((2:ℝ)^l)⁻¹)]

end OrientedLines
