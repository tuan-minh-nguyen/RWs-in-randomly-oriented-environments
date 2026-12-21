module

public import OrientedLines.Model.WideTrialFlux

/-! # First differences of the cutoff correction in the weighted gradient -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

/-- The random variable at one edge in the expansion of the gradient
of the product in (ref.gradient.cut). -/
noncomputable def cutGradientDifference (U : Box 3) (ρ : ℝ) (f : EnvL2 dfix)
    (x : Lattice) (j : Axis) : EnvL2 dfix :=
  (U.cubeCutoff ρ (x+unit j)-1) • transLp x (gradientLp j f) +
  (U.cubeCutoff ρ (x+unit j)-U.cubeCutoff ρ x) • transLp x f

theorem referenceGradientErrorLp_eq (U : Box 3) (ρ : ℕ) (a : Axis → ℝ) (f : EnvL2 dfix)
    (x : Lattice) (j : Axis) :
    referenceGradientErrorLp U ρ a f x j =
      Real.sqrt (a j) • cutGradientDifference U ρ f x j := by
  rw [referenceGradientErrorLp,cutGradientDifference,gradientLp,map_sub,transLp_transLp,
    show unitVec j + x = x + unit j from add_comm _ _]

theorem cutGradientDifference_step (U : Box 3) (f : EnvL2 dfix)
    {C ρ : ℝ}
    (h₁ : ∀ x i, |U.cubeCutoff ρ (x+unit i)-U.cubeCutoff ρ x| ≤ C/ρ)
    (h₂ : ∀ x j k, |(U.cubeCutoff ρ (x+unit k-unit j)-U.cubeCutoff ρ (x+unit k))-
      (U.cubeCutoff ρ (x-unit j)-U.cubeCutoff ρ x)| ≤ C/ρ^2)
    (x : Lattice) (j k : Axis)
    (hd : ‖gradientLp k (gradientLp j f)‖ ≤ 2/ρ * ‖gradientLp j f‖) :
    ‖cutGradientDifference U ρ f (x+unit k) j - cutGradientDifference U ρ f x j‖ ≤
      (2/ρ * ‖gradientLp j f‖ + C/ρ * ‖gradientLp j f‖) +
        (C/ρ * ‖gradientLp k f‖ + C/ρ^2 * ‖f‖) := by
  let η := U.cubeCutoff ρ
  let y := x+unit k
  have hη : |η (y+unit j)-1| ≤ 1 := abs_le.mpr (by
    have ht := U.cubeCutoff_le_one ρ (y+unit j)
    have ht' := U.cubeCutoff_nonneg ρ (y+unit j)
    unfold η
    constructor <;> linarith)
  have ha : |(η (y+unit j)-1) - (η (x+unit j)-1)| ≤ C/ρ := by
    rw [sub_sub_sub_cancel_right,show y+unit j = x+unit j+unit k by unfold y; abel]
    exact h₁ _ _
  have hb : |(η (y+unit j)-η y) - (η (x+unit j)-η x)| ≤ C/ρ^2 := by
    have hh := h₂ (x+unit j) j k
    rw [show x+unit j+unit k-unit j = y by unfold y; abel,add_sub_cancel_right,
      show x+unit j+unit k = y+unit j by unfold y; abel] at hh
    rw [← abs_neg,show -((η (y+unit j)-η y) - (η (x+unit j)-η x)) =
      (η y-η (y+unit j)) - (η x-η (x+unit j)) by ring]
    exact hh
  unfold cutGradientDifference
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans (add_le_add ((norm_smul_sub_smul_le _ _ _ _).trans ?_)
    ((norm_smul_sub_smul_le _ _ _ _).trans ?_))
  · rw [norm_transLp_forward_sub,(transLp x).norm_map]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hη).trans hd)
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  · rw [norm_transLp_forward_sub,(transLp x).norm_map]
    exact add_le_add (mul_le_mul_of_nonneg_right (h₁ _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- A path from the corner to any vertex consists of three straight
segments of at most R steps each. -/
theorem norm_sub_corner_le {E : Type*} [NormedAddCommGroup E] (F : Lattice → E)
    (Q : Box 3) {R : ℕ} (hQ : ∀ i, Q.size i = R) {x : Lattice} (hx : x ∈ Q.vertices)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ y i, ‖F (y+unit i) - F y‖ ≤ B) :
    ‖F x - F Q.corner‖ ≤ 3 * R * B := by
  let n := fun i => (x i - Q.corner i).toNat
  have hn (i : Axis) : (n i:ℤ) = x i - Q.corner i :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (Q.mem_vertices.mp hx i).1)
  have hle (i : Axis) : n i ≤ R := by
    have h₁ := (Q.mem_vertices.mp hx i).2
    rw [hQ] at h₁
    have h₂ := hn i
    omega
  have hh (y : Lattice) (i : Axis) (m : ℕ) : ‖F (y+m • unit i)-F y‖ ≤ (m:ℝ)*B := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm (_*B)]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (F (y+m • unit i)) _).trans
        (add_le_add (h _ _) ih)
  have hl (y : Lattice) (i : Axis) : ‖F (y+n i • unit i)-F y‖ ≤ (R:ℝ)*B :=
    (hh y i (n i)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle i) hB)
  let a := Q.corner + n 0 • unit 0
  let b := a + n 1 • unit 1
  have he : x = b + n 2 • unit 2 := by
    funext i
    fin_cases i <;> simp [a,b,unit,nsmul_eq_mul,hn]
  rw [he]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F b) _).trans ?_
  refine (add_le_add (hl b 2) ((norm_sub_le_norm_sub_add_norm_sub _ (F a) _).trans
    (add_le_add (hl a 1) (hl Q.corner 0)))).trans_eq ?_
  ring

end OrientedLines
