module

public import OrientedLines.Analysis.PerturbationCalculus
public import OrientedLines.Analysis.LoomisWhitney
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace OrientedLines
open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The operator-norm estimate used for truncation in Step 4 of Proposition 3.1. -/
theorem norm_weighted_operator_sum_le {ι : Type*} (S : Finset ι)
    (L : ι → H →L[ℝ] H) (a : ι → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ z : H, ∑ b ∈ S, ‖L b z‖^2 ≤ K*‖z‖^2) :
    ‖∑ b ∈ S, a b • L b‖ ≤ Real.sqrt K*Real.sqrt (∑ b ∈ S, (a b)^2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  simp only [sum_apply,smul_apply]
  calc
    _ ≤ ∑ b ∈ S, ‖a b • L b z‖ := norm_sum_le _ _
    _ = ∑ b ∈ S, |a b| *‖L b z‖ := by simp_rw [norm_smul,Real.norm_eq_abs]
    _ ≤ Real.sqrt (∑ b ∈ S, (a b)^2)*Real.sqrt (∑ b ∈ S, ‖L b z‖^2) := by
      have hs := sum_mul_le_sqrt_mul_sqrt S (fun b => |a b|) (fun b => ‖L b z‖)
        (fun _ _ => abs_nonneg _) (fun _ _ => norm_nonneg _)
      simpa only [sq_abs] using hs
    _ ≤ Real.sqrt (∑ b ∈ S, (a b)^2)*Real.sqrt (K*‖z‖^2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h z)) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hK,Real.sqrt_sq (norm_nonneg _)]; ring

private theorem norm_operator_partial_sub_le (L : ℕ → H →L[ℝ] H) (a : ℕ → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (ha : Summable (fun b => (a b)^2))
    (hL : ∀ S : Finset ℕ, ∀ z : H, ∑ b ∈ S, ‖L b z‖^2 ≤ K*‖z‖^2)
    (n m : ℕ) (hnm : n ≤ m) :
    ‖(∑ b ∈ Finset.range m, a b • L b)-(∑ b ∈ Finset.range n, a b • L b)‖ ≤
      Real.sqrt K*Real.sqrt ((∑' b, (a b)^2)-(∑ b ∈ Finset.range n, (a b)^2)) := by
  have hsub : Finset.range n ⊆ Finset.range m := Finset.range_mono hnm
  have hsum : (∑ b ∈ Finset.range m, a b • L b)-(∑ b ∈ Finset.range n, a b • L b) =
      ∑ b ∈ Finset.range m \ Finset.range n, a b • L b := by
    rw [← Finset.sum_sdiff hsub]
    abel
  have hsq : (∑ b ∈ Finset.range m \ Finset.range n, (a b)^2) =
      (∑ b ∈ Finset.range m, (a b)^2)-(∑ b ∈ Finset.range n, (a b)^2) := by
    rw [← Finset.sum_sdiff hsub]
    ring
  rw [hsum]
  refine (norm_weighted_operator_sum_le _ L a K hK (hL _)).trans ?_
  rw [hsq]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (sub_le_sub_right (ha.sum_le_tsum _ (fun _ _ => sq_nonneg _)) _)) (Real.sqrt_nonneg _)

/-- The coefficient-weighted partial sums of the deterministic operators converge
in operator norm, using only the squared-sum bound and square-summability of coefficients. -/
theorem exists_tendsto_weighted_operator_sum [CompleteSpace H] (L : ℕ → H →L[ℝ] H)
    (a : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (ha : Summable (fun b => (a b)^2))
    (hL : ∀ S : Finset ℕ, ∀ z : H, ∑ b ∈ S, ‖L b z‖^2 ≤ K*‖z‖^2) :
    ∃ T : H →L[ℝ] H, Tendsto (fun n => ∑ b ∈ Finset.range n, a b • L b) atTop (𝓝 T) := by
  let r : ℕ → ℝ := fun n => Real.sqrt K*Real.sqrt ((∑' b, (a b)^2)-(∑ b ∈ Finset.range n, (a b)^2))
  have hr : Tendsto r atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (∑' b, (a b)^2))).sub ha.hasSum.tendsto_sum_nat
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h
    simpa [r] using (tendsto_const_nhds (x := Real.sqrt K)).mul hs
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_tendsto_0' r _ hr
  intro n m hnm
  rw [dist_comm,dist_eq_norm]
  exact norm_operator_partial_sub_le L a K hK ha hL n m hnm

/-- When the full covariance sum vanishes, the finite partial sum is bounded
by the square-summable coefficient tail, as required in Step 4. -/
theorem norm_partial_operator_sum_le_tail_of_tendsto_zero (L : ℕ → H →L[ℝ] H)
    (a : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (ha : Summable (fun b => (a b)^2))
    (hL : ∀ S : Finset ℕ, ∀ z : H, ∑ b ∈ S, ‖L b z‖^2 ≤ K*‖z‖^2)
    (hzero : Tendsto (fun n => ∑ b ∈ Finset.range n, a b • L b) atTop (𝓝 0)) (n : ℕ) :
    ‖∑ b ∈ Finset.range n, a b • L b‖ ≤
      Real.sqrt K*Real.sqrt ((∑' b, (a b)^2)-(∑ b ∈ Finset.range n, (a b)^2)) := by
  have h := (hzero.sub (tendsto_const_nhds (x := (∑ b ∈ Finset.range n, a b • L b)))).norm
  have he : ∀ᶠ m : ℕ in atTop, ‖(∑ b ∈ Finset.range m, a b • L b)-(∑ b ∈ Finset.range n, a b • L b)‖ ≤
      Real.sqrt K*Real.sqrt ((∑' b, (a b)^2)-(∑ b ∈ Finset.range n, (a b)^2)) :=
    (eventually_ge_atTop n).mono fun m hm => norm_operator_partial_sub_le L a K hK ha hL n m hm
  simpa using le_of_tendsto h he

end OrientedLines

namespace OrientedLines
open ContinuousLinearMap
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The square-zero products of the coefficient operators persist after conjugation. -/
theorem conjugate_coeff_mul_zero {ι : Type*} (L : ι → H →L[ℝ] H)
    (C D : H →L[ℝ] H) (hDC : D*C=1) (hL : ∀ b c, L b*L c=0) (b c : ι) :
    (C*L b*D)*(C*L c*D) = 0 := by
  calc
    _ = C*L b*(D*C)*L c*D := by noncomm_ring
    _ = 0 := by rw [hDC,mul_one,mul_assoc C (L b) (L c), hL,mul_zero,zero_mul]

omit [CompleteSpace H] in
/-- The covariance cancellation is preserved by the same conjugation. -/
theorem conjugate_coeff_sum {ι : Type*} (S : Finset ι) (L : ι → H →L[ℝ] H)
    (C D : H →L[ℝ] H) (a : ι → ℝ) :
    (∑ b ∈ S, a b • (C*L b*D)) = C*(∑ b ∈ S, a b • L b)*D := by
  simp only [Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,mul_smul_comm]

/-- The squared-sum estimate (Lb) persists under a bounded change of variables.
Both the operators and their adjoints are estimated. -/
theorem sum_conjugate_coeff_sq_le {ι : Type*} (S : Finset ι) (L : ι → H →L[ℝ] H)
    (C D : H →L[ℝ] H) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ z : H, ∑ b ∈ S, (‖L b z‖^2+‖adjoint (L b) z‖^2) ≤ K*‖z‖^2)
    (z : H) :
    ∑ b ∈ S, (‖(C*L b*D) z‖^2+‖adjoint (C*L b*D) z‖^2) ≤
      2*‖C‖^2*‖D‖^2*K*‖z‖^2 := by
  have hL (x : H) : ∑ b ∈ S, ‖L b x‖^2 ≤ K*‖x‖^2 := by
    refine le_trans (Finset.sum_le_sum fun b _ => le_add_of_nonneg_right (sq_nonneg _)) (h x)
  have hA (x : H) : ∑ b ∈ S, ‖adjoint (L b) x‖^2 ≤ K*‖x‖^2 := by
    refine le_trans (Finset.sum_le_sum fun b _ => le_add_of_nonneg_left (sq_nonneg _)) (h x)
  have h1 : ∑ b ∈ S, ‖(C*L b*D) z‖^2 ≤ ‖C‖^2*K*‖D‖^2*‖z‖^2 := by
    calc
      _ ≤ ∑ b ∈ S, ‖C‖^2*‖L b (D z)‖^2 := by
        apply Finset.sum_le_sum
        intro b _
        change ‖C (L b (D z))‖^2 ≤ _
        exact (pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm _) 2).trans_eq (by ring)
      _ = ‖C‖^2*(∑ b ∈ S, ‖L b (D z)‖^2) := by rw [Finset.mul_sum]
      _ ≤ ‖C‖^2*(K*‖D z‖^2) := mul_le_mul_of_nonneg_left (hL (D z)) (sq_nonneg _)
      _ ≤ ‖C‖^2*(K*(‖D‖*‖z‖)^2) := by gcongr; exact D.le_opNorm z
      _ = _ := by ring
  have h2 : ∑ b ∈ S, ‖adjoint (C*L b*D) z‖^2 ≤ ‖D‖^2*K*‖C‖^2*‖z‖^2 := by
    calc
      _ ≤ ∑ b ∈ S, ‖D‖^2*‖adjoint (L b) (adjoint C z)‖^2 := by
        apply Finset.sum_le_sum
        intro b _
        change ‖adjoint ((C.comp (L b)).comp D) z‖^2 ≤ _
        simp only [adjoint_comp,ContinuousLinearMap.comp_apply]
        have hnorm := (adjoint D).le_opNorm (adjoint (L b) (adjoint C z))
        rw [LinearIsometryEquiv.norm_map] at hnorm
        exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by ring)
      _ = ‖D‖^2*(∑ b ∈ S, ‖adjoint (L b) (adjoint C z)‖^2) := by rw [Finset.mul_sum]
      _ ≤ ‖D‖^2*(K*‖adjoint C z‖^2) := mul_le_mul_of_nonneg_left (hA (adjoint C z)) (sq_nonneg _)
      _ ≤ ‖D‖^2*(K*(‖C‖*‖z‖)^2) := by
        have hn := (adjoint C).le_opNorm z
        rw [LinearIsometryEquiv.norm_map] at hn
        gcongr
      _ = _ := by ring
  rw [Finset.sum_add_distrib]
  exact (add_le_add h1 h2).trans_eq (by ring)

end OrientedLines
