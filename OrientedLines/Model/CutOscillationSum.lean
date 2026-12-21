module

public import OrientedLines.Model.CutGradientBand

/-! # Summing the cutoff oscillations over the dyadic lengths -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

variable {U : Box 3} (P : Partition U)

theorem cellFluctuation_congr {F G : Environment dfix → Box.EdgeField 3}
    (h : ∀ᵐ ω ∂environmentLaw dfix, F ω = G ω) :
    cellSecondMoment P (cellFluctuation F) = cellSecondMoment P (cellFluctuation G) := by
  refine Finset.sum_congr rfl fun k _ => congrArg ((((P.cell k).volume:ℝ)/U.volume) * ·) ?_
  apply integral_congr_ae
  filter_upwards [h] with ω hω
  simp only [cellFluctuation,hω]

private theorem cellFluctuation_add_sqrt (F G : Environment dfix → Box.EdgeField 3)
    (hF : ∀ x i, MemLp (fun ω => F ω x i) 2 (environmentLaw dfix))
    (hG : ∀ x i, MemLp (fun ω => G ω x i) 2 (environmentLaw dfix))
    {B : ℝ} (hb : 0 < B) (he : cellSecondMoment P (cellFluctuation G) ≤ B) :
    Real.sqrt (cellSecondMoment P (cellFluctuation (F+G))) ≤
      Real.sqrt (cellSecondMoment P (cellFluctuation F)) + Real.sqrt B := by
  rw [cellFluctuation_add]
  apply sqrt_le_of_young (cellSecondMoment_nonneg P _) hb
  intro η hη
  exact (cellSecondMoment_young P _ _ (memLp_cellFluctuation F hF)
    (memLp_cellFluctuation G hG) hη).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity)))

/-- We sum the square roots of the band energies. The geometric factor
is independent of both endpoints. -/
theorem cellFluctuation_dyadic_sum (F : ℕ → Environment dfix → Box.EdgeField 3)
    (hF : ∀ k x i, MemLp (fun ω => F k ω x i) 2 (environmentLaw dfix))
    {l N : ℕ} (hl : l ≤ N) {A : ℝ} (ha : 0 < A)
    (h : ∀ k ∈ Finset.Ioc l N, cellSecondMoment P (cellFluctuation (F k)) ≤ A*(2^l/2^k)) :
    cellSecondMoment P (cellFluctuation (∑ k ∈ Finset.Ioc l N, F k)) ≤ 9*A := by
  let B := fun k : ℕ => Real.sqrt (A*(2^l/2^k))
  have he (m : ℕ) : (B m)^2 = A*(2^l/2^m) := Real.sq_sqrt (by positivity)
  have hstep (m : ℕ) : 4*B (m+1) ≤ 3*B m := by
    apply (sq_le_sq₀ (by unfold B; positivity) (by unfold B; positivity)).mp
    rw [mul_pow,mul_pow,he,he,pow_succ]
    field_simp
    norm_num
    rw [pow_succ]
    linarith only [show (0:ℝ) ≤ 2^m by positivity]
  have hsum : Real.sqrt (cellSecondMoment P (cellFluctuation (∑ k ∈ Finset.Ioc l N, F k))) +
      3*B N ≤ 3*Real.sqrt A := by
    induction N, hl using Nat.le_induction with
    | base =>
      have hz : cellSecondMoment P (cellFluctuation (0 : Environment dfix → Box.EdgeField 3)) = 0 := by
        simp [cellSecondMoment,cellFluctuation,Box.edgeMean,Box.edgeInner,constField]
      rw [Finset.Ioc_self,Finset.sum_empty,hz,Real.sqrt_zero,zero_add]
      simp [B]
    | succ m hm ih =>
      have hm' (x : Lattice) (i : Axis) :
          MemLp (fun ω => (∑ k ∈ Finset.Ioc l m, F k) ω x i) 2 (environmentLaw dfix) := by
        simp only [Finset.sum_apply]
        exact memLp_finsetSum _ fun k _ => hF k x i
      have hs := ih fun k hk => h k (Finset.Ioc_subset_Ioc_right (Nat.le_succ m) hk)
      have h₁ := cellFluctuation_add_sqrt P _ (F (m+1)) hm' (hF _) (by positivity)
        (h (m+1) (Finset.mem_Ioc.mpr ⟨by omega,le_rfl⟩))
      rw [Finset.sum_Ioc_succ_top hm]
      refine (add_le_add_left h₁ _).trans ?_
      change _ + B (m+1) + 3*B (m+1) ≤ _
      linarith only [hs,hstep m]
  have hn : 0 ≤ B N := Real.sqrt_nonneg _
  have he' := le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hn)) hsum
  refine (Real.sqrt_le_iff.mp he').2.trans_eq ?_
  rw [mul_pow,Real.sq_sqrt ha.le]
  norm_num

end OrientedLines
