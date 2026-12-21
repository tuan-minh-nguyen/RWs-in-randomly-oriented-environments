module

public import OrientedLines.Model.WideStreamMoments

/-! # The two components of the correction E in (correct) -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix
variable (Q : Box 3)

theorem edgeMean_weighted (a : Axis → ℝ) (F : Box.EdgeField 3) (i : Axis) :
    Q.edgeMean (fun x j => Real.sqrt (a j) * F x j) i = Real.sqrt (a i) * Q.edgeMean F i := by
  unfold Box.edgeMean
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem weightedGradient_fluctuation (a : Axis → ℝ) (F : Environment dfix → Box.EdgeField 3) :
    weightedGradient a (cellFluctuation F Q) = cellFluctuation (weightedGradient a F) Q := by
  funext ω x i
  simp only [weightedGradient,cellFluctuation,Pi.sub_apply,constField,mul_sub]
  rw [← edgeMean_weighted]
  rfl

theorem expected_weighted_mean_le (hQ : 0 < Q.volume) (a : Axis → ℝ)
    (F : Environment dfix → Box.EdgeField 3) (hf : ∀ x i, MemLp (fun ω => F ω x i) 2 μ) :
    expectedEdgeSquare Q (weightedGradient a (fun ω => constField (Q.edgeMean (F ω)))) ≤
      expectedEdgeSquare Q (weightedGradient a F) := by
  have hs := Q.volume_pos_iff.mp hQ
  have hi := Q.integrable_edgeInner_self_of_memLp_two (weightedGradient a F)
    (fun x i => (hf x i).const_mul _)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => Q.edgeInner_self_nonneg _) hi
    (ae_of_all _ fun ω => ?_)
  let H := weightedGradient a F ω
  have he : weightedGradient a (fun ω => constField (Q.edgeMean (F ω))) ω =
      constField (Q.edgeMean H) := by
    funext x i
    exact (edgeMean_weighted Q a (F ω) i).symm
  dsimp only
  rw [he,Q.edgeInner_constField]
  have hi' (i : Axis) : Q.edgeMean (constField (Q.edgeMean H)) i = Q.edgeMean H i :=
    Q.edgeMean_of_const hs i (fun _ => rfl)
  simpa only [hi',sq] using Q.sum_sq_edgeMean_le hs H

/-- Squared cell norm of E_Q in (correct), before expectation. -/
noncomputable def trialErrorSquare (ν : ℝ) (κ₀ κ : Lattice → Axis → Axis → ℝ)
    (F G : Box.EdgeField 3) : ℝ :=
  let D := F - constField (Q.edgeMean F)
  let H := G - Q.streamOp κ F
  let Z := H - constField (Q.edgeMean H) - Q.streamOp κ₀ D
  ν * Q.edgeInner D D + Q.edgeInner Z Z / ν

theorem trialErrorSquare_nonneg (hv : 0 < ν) (κ₀ κ : Lattice → Axis → Axis → ℝ)
    (F G : Box.EdgeField 3) : 0 ≤ trialErrorSquare Q ν κ₀ κ F G :=
  add_nonneg (mul_nonneg hv.le (Q.edgeInner_self_nonneg _))
    (div_nonneg (Q.edgeInner_self_nonneg _) hv.le)

private theorem trial_error_centered (hQ : 0 < Q.volume) (κ : Lattice → Axis → Axis → ℝ)
    (hk : ∀ i j, κ Q.corner i j = -κ Q.corner j i) (F G : Box.EdgeField 3) :
    let p := Q.edgeMean F
    let H := G - Q.streamOp κ F
    let D := F - constField p
    let T := Q.streamOp (fun x i j => κ x i j - κ Q.corner i j) (constField p)
    let B := (G - constField (Q.edgeMean G)) - (Q.streamOp κ D + T)
    Q.edgeInner (H - constField (Q.edgeMean H)) (H - constField (Q.edgeMean H)) ≤
      Q.edgeInner B B := by
  intro p H D T B
  let J := fun i => ∑ j, κ Q.corner i j * p j
  let A := H - constField (Q.edgeMean G - J)
  have hs := Q.volume_pos_iff.mp hQ
  have he (e : Lattice × Axis) (he : e ∈ Q.edges) : A e.1 e.2 = B e.1 e.2 := by
    have hh := Q.streamOp_add κ D (constField p)
    rw [show D + constField p = F from sub_add_cancel _ _] at hh
    have hκ : κ = (fun x i j => κ x i j - κ Q.corner i j) + (fun _ => κ Q.corner) := by
      funext x i j
      simp
    have hT : Q.streamOp κ (constField p) = T + Q.streamOp (fun _ => κ Q.corner) (constField p) :=
      (congrArg (fun u => Q.streamOp u (constField p)) hκ).trans (Q.streamOp_add_coeff _ _ _)
    have hc := Q.streamOp_constant_coeff_constField hs _ hk p e.1 e.2
      (Q.mem_edgeSet_iff.mpr (Q.mem_edges.mp he))
    simp only [A,H,hh,hT,B,constField,Pi.sub_apply,Pi.add_apply,hc,J]
    ring
  have h : Q.edgeInner A A = Q.edgeInner B B :=
    (Q.edgeInner_congr_left he).trans (Q.edgeInner_congr_right he)
  exact (Q.edgeInner_centered_le_const hs H (Q.edgeMean G-J)).trans_eq h

theorem trialErrorSquare_le (hQ : 0 < Q.volume) (hv : 0 < ν)
    (a : Axis → ℝ) (ha : ∀ i, ν ≤ a i)
    (κ₀ κ : Lattice → Axis → Axis → ℝ) (hk : ∀ i j, κ Q.corner i j = -κ Q.corner j i)
    (F G : Box.EdgeField 3) :
    let D := F - constField (Q.edgeMean F)
    let B := G - constField (Q.edgeMean G)
    let W := fun x i => Real.sqrt (a i) * D x i
    let K := Q.streamOp κ D
    let T := Q.streamOp (fun x i j => κ x i j - κ Q.corner i j) (constField (Q.edgeMean F))
    let K₀ := Q.streamOp κ₀ D
    trialErrorSquare Q ν κ₀ κ F G ≤ Q.edgeInner W W +
      (4*Q.edgeInner B B + 8*Q.edgeInner K K + 8*Q.edgeInner T T + 2*Q.edgeInner K₀ K₀) / ν := by
  intro D B W K T K₀
  have hD : ν * Q.edgeInner D D ≤ Q.edgeInner W W := by
    unfold Box.edgeInner
    rw [← mul_div_assoc,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine Finset.sum_le_sum fun e _ => ?_
    simp only [W,mul_assoc,← sq,mul_pow,Real.sq_sqrt (hv.le.trans (ha e.2))]
    rw [mul_left_comm ν]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ha _) (sq_nonneg _))
      (Q.edgeWeight_pos _ _).le
  refine add_le_add hD (div_le_div_of_nonneg_right ?_ hv.le)
  refine (Q.edgeInner_sub_self_le _ _).trans ?_
  have hB := trial_error_centered Q hQ κ hk F G
  dsimp only at hB
  have h₁ := Q.edgeInner_sub_self_le B (K+T)
  have h₂ := Q.edgeInner_add_self_young 1 one_pos K T
  norm_num only [inv_one,one_add_one_eq_two] at h₂
  unfold K₀ K B D T at *
  linarith only [hB,h₁,h₂]

end OrientedLines
