module

public import OrientedLines.Model.ReferencePartitionError

/-! # Pairwise increments and the weighted variance in Step 4 of Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

namespace Discrete.Box
variable {m : ℕ} (Q : Box m)

private theorem weighted_increment_sum {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    {V a : ℝ} (hw : ∑ x ∈ s, w x = V) (ha : ∑ x ∈ s, w x * f x = V * a) :
    (∑ x ∈ s, ∑ y ∈ s, w x*w y*(f x-f y)^2) =
      2 * V * ∑ x ∈ s, w x * (f x - a)^2 := by
  have hz : ∑ x ∈ s, w x * (f x-a) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw,ha,sub_self]
  have he (x y : ι) :
      w x*w y*(f x-f y)^2 =
        w x*(f x-a)^2*w y + w x*(w y*(f y-a)^2) -
          2*(w x*(f x-a))*(w y*(f y-a)) := by ring
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [← Finset.mul_sum,hw,hz,mul_zero,Finset.sum_const_zero,sub_zero,← Finset.sum_mul]
  ring

/-- The variance identity (wide.variance) with exactly the two edge weights
and the full volume of the cell. -/
theorem wide_variance (hQ : 0 < Q.volume) (G : EdgeField m) :
    let H := G - constField (Q.edgeMean G)
    Q.edgeInner H H =
      (∑ i, ∑ x ∈ Q.edgeSet i, ∑ y ∈ Q.edgeSet i,
        Q.edgeWeight x i * Q.edgeWeight y i * (G x i - G y i)^2) / (2 * (Q.volume:ℝ)^2) := by
  intro H
  have hv : (Q.volume:ℝ) ≠ 0 := by positivity
  have he (i : Fin m) :
      (∑ x ∈ Q.edgeSet i, ∑ y ∈ Q.edgeSet i, Q.edgeWeight x i * Q.edgeWeight y i *
        (G x i - G y i)^2) =
      2 * (Q.volume:ℝ) * ∑ x ∈ Q.edgeSet i, Q.edgeWeight x i * (H x i)^2 := by
    apply weighted_increment_sum (Q.edgeSet i) (fun x => Q.edgeWeight x i) (fun x => G x i)
      (a:=Q.edgeMean G i) (Q.sum_edgeWeight_edgeSet i (Q.volume_pos_iff.mp hQ))
    rw [edgeMean,mul_div_cancel₀ _ hv]
  simp_rw [he]
  rw [← Finset.mul_sum,edgeInner,Q.sum_edges (fun x i => Q.edgeWeight x i * H x i * H x i)]
  simp only [mul_assoc,← sq]
  field_simp

/-- Expected squared oscillation on Q from an estimate on each pair of
parallel edges. The bound may depend on the direction. -/
theorem integral_wide_variance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hQ : 0 < Q.volume) (G : Ω → EdgeField m) (hG : ∀ x i, MemLp (fun ω => G ω x i) 2 μ)
    (A : Fin m → ℝ) (h : ∀ i, ∀ x ∈ Q.edgeSet i, ∀ y ∈ Q.edgeSet i,
      (∫ ω, (G ω x i - G ω y i)^2 ∂μ) ≤ A i) :
    let H := fun ω => G ω - constField (Q.edgeMean (G ω))
    (∫ ω, Q.edgeInner (H ω) (H ω) ∂μ) ≤ (∑ i, A i) / 2 := by
  let W (i : Fin m) (x y : Site m) (ω : Ω) :=
    Q.edgeWeight x i * Q.edgeWeight y i * (G ω x i - G ω y i)^2
  have hi (i : Fin m) (x y : Site m) : Integrable (W i x y) μ :=
    ((hG x i).sub (hG y i)).integrable_sq.const_mul _
  have hj (i : Fin m) (x : Site m) :
      Integrable (fun ω => ∑ y ∈ Q.edgeSet i, W i x y ω) μ :=
    integrable_finsetSum _ fun y _ => hi i x y
  have hk (i : Fin m) :
      Integrable (fun ω => ∑ x ∈ Q.edgeSet i, ∑ y ∈ Q.edgeSet i, W i x y ω) μ :=
    integrable_finsetSum _ fun x _ => hj i x
  intro H
  simp_rw [H,Q.wide_variance hQ,integral_div]
  rw [integral_finsetSum _ (fun i _ => hk i)]
  have hv : (Q.volume:ℝ) ≠ 0 := by positivity
  refine (div_le_div_of_nonneg_right (b := ∑ i, (Q.volume:ℝ)^2 * A i)
    (Finset.sum_le_sum fun i _ => ?_) (by positivity)).trans_eq ?_
  · rw [integral_finsetSum _ (fun x _ => hj i x)]
    refine (Finset.sum_le_sum (s:=Q.edgeSet i)
      (g:=fun x => ∑ y ∈ Q.edgeSet i, Q.edgeWeight x i * Q.edgeWeight y i * A i) fun x hx => ?_).trans_eq ?_
    · rw [integral_finsetSum _ (fun y _ => hi i x y)]
      refine Finset.sum_le_sum fun y hy => ?_
      unfold W
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h i x hx y hy)
        (mul_nonneg (Q.edgeWeight_pos x i).le (Q.edgeWeight_pos y i).le)
    · simp only [← Finset.sum_mul,← Finset.mul_sum,Q.sum_edgeWeight_edgeSet i
        (Q.volume_pos_iff.mp hQ),sq]
  · rw [← Finset.mul_sum]
    field_simp

end Discrete.Box
end OrientedLines
