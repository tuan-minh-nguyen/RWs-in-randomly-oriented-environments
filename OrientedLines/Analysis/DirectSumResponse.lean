module

public import OrientedLines.Analysis.CountableResponse
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Finite direct sums of quadratic response spaces -/

@[expose] public section

open scoped ENNReal RealInnerProductSpace Topology
open Finset Filter
namespace OrientedLines.Analysis

variable {J : Type*} [Fintype J] [DecidableEq J] (H : J → Type*)
    [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    [∀ j, FiniteDimensional ℝ (H j)]

abbrev ResponseDirectSum := PiLp 2 H

noncomputable def responseEmbed (j : J) : H j →L[ℝ] ResponseDirectSum H :=
  LinearMap.toContinuousLinearMap
    { toFun := PiLp.single 2 j
      map_add' := fun _ _ => PiLp.single_add 2 j
      map_smul' := by
        intro c x
        ext k
        by_cases hk : k=j
        · subst k
          simp [PiLp.single_eq_same]
        · simp [PiLp.single_eq_of_ne 2 hk] }

@[simp] theorem responseEmbed_apply (j : J) (x : H j) :
    responseEmbed H j x = PiLp.single 2 j x := rfl

@[simp] theorem norm_responseEmbed (j : J) (x : H j) :
    ‖responseEmbed H j x‖ = ‖x‖ := PiLp.norm_single 2 H j x

theorem inner_responseEmbed (j : J) (x : H j) (y : ResponseDirectSum H) :
    ⟪responseEmbed H j x,y⟫ = ⟪x,y j⟫ := by
  rw [PiLp.inner_apply]
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [PiLp.single_eq_of_ne 2 hk]
  · simp

omit [DecidableEq J] [∀ j, FiniteDimensional ℝ (H j)] in
theorem norm_proj_responseDirectSum_le (j : J) (z : ResponseDirectSum H) :
    ‖z j‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq (x := z),PiLp.inner_apply]
  simpa only [real_inner_self_eq_norm_sq] using
    (Finset.single_le_sum (f := fun k => ‖z k‖^2) (fun _ _ => sq_nonneg _) (mem_univ j))

noncomputable def responseOpEmbed (j : J) (A : H j →L[ℝ] H j) :
    ResponseDirectSum H →L[ℝ] ResponseDirectSum H :=
  (responseEmbed H j).comp (A.comp (PiLp.proj 2 H j))

theorem responseOpEmbed_apply (j : J) (A : H j →L[ℝ] H j) (z : ResponseDirectSum H) :
    responseOpEmbed H j A z = responseEmbed H j (A (z j)) := rfl

theorem responseOpEmbed_embed (j : J) (A : H j →L[ℝ] H j) (z : H j) :
    responseOpEmbed H j A (responseEmbed H j z) = responseEmbed H j (A z) := by
  rw [responseOpEmbed_apply]
  simp

theorem norm_responseOpEmbed_le (j : J) (A : H j →L[ℝ] H j) :
    ‖responseOpEmbed H j A‖ ≤ ‖A‖ := by
  apply (responseOpEmbed H j A).opNorm_le_bound (norm_nonneg _)
  intro z
  rw [responseOpEmbed_apply,norm_responseEmbed]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_proj_responseDirectSum_le H j z) (norm_nonneg _))

theorem responseOpEmbed_adjoint (j : J) (A : H j →L[ℝ] H j) :
    ContinuousLinearMap.adjoint (responseOpEmbed H j A) =
      responseOpEmbed H j (ContinuousLinearMap.adjoint A) := by
  ext z : 1
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right,responseOpEmbed_apply,responseOpEmbed_apply,
    inner_responseEmbed]
  calc
    _ = ⟪w j,ContinuousLinearMap.adjoint A (z j)⟫ :=
      (ContinuousLinearMap.adjoint_inner_right A _ _).symm
    _ = ⟪ContinuousLinearMap.adjoint A (z j),w j⟫ := real_inner_comm _ _
    _ = ⟪responseEmbed H j (ContinuousLinearMap.adjoint A (z j)),w⟫ :=
      (inner_responseEmbed H j _ w).symm
    _ = _ := real_inner_comm _ _

noncomputable def responseOpEmbedCLM (j : J) :
    (H j →L[ℝ] H j) →L[ℝ] (ResponseDirectSum H →L[ℝ] ResponseDirectSum H) :=
  LinearMap.toContinuousLinearMap {
    toFun := responseOpEmbed H j
    map_add' := by intro A B; ext z : 1; simp [responseOpEmbed_apply,map_add]
    map_smul' := by intro c A; ext z : 1; simp [responseOpEmbed_apply,map_smul] }

theorem responseOpEmbedCLM_apply (j : J) (A : H j →L[ℝ] H j) :
    responseOpEmbedCLM H j A = responseOpEmbed H j A := rfl

theorem responseOpEmbed_mul_zero (j : J) (A B : H j →L[ℝ] H j)
    (h : ∀ z,A (B z)=0) (z : ResponseDirectSum H) :
    responseOpEmbed H j A (responseOpEmbed H j B z) = 0 := by
  rw [responseOpEmbed_apply H j B,responseOpEmbed_embed,h,map_zero]

theorem sum_sq_responseOpEmbed_le {I : Type*} (S : Finset I) (j : J)
    (L : I → H j →L[ℝ] H j) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ z : H j, ∑ b ∈ S, (‖L b z‖^2+‖ContinuousLinearMap.adjoint (L b) z‖^2) ≤ D*‖z‖^2)
    (z : ResponseDirectSum H) :
    ∑ b ∈ S, (‖responseOpEmbed H j (L b) z‖^2 +
      ‖ContinuousLinearMap.adjoint (responseOpEmbed H j (L b)) z‖^2) ≤ D*‖z‖^2 := by
  simp_rw [responseOpEmbed_adjoint,responseOpEmbed_apply,norm_responseEmbed]
  exact (h (z j)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_proj_responseDirectSum_le H j z) 2) hD)

theorem responseTransform_embed (j : J) (A : H j →L[ℝ] H j) (x : H j) :
    (1+responseOpEmbed H j A) (responseEmbed H j x) = responseEmbed H j ((1+A) x) := by
  rw [add_apply,one_apply_eq_self,responseOpEmbed_embed,
    add_apply,one_apply_eq_self,map_add]

theorem transformedMinimizer_responseEmbed (j : J) (V : Submodule ℝ (H j))
    (x : H j) (A : H j →L[ℝ] H j) :
    transformedMinimizer (V.map (responseEmbed H j).toLinearMap) (responseEmbed H j x)
      (1+responseOpEmbed H j A) =
      responseEmbed H j (transformedMinimizer V x (1+A)) := by
  let V' := V.map (responseEmbed H j).toLinearMap
  let x' := responseEmbed H j x
  let T := 1+A
  let T' := 1+responseOpEmbed H j A
  let Y := transformedMinimizer V' x' T'
  let y := responseEmbed H j (transformedMinimizer V x T)
  have hya : ∃ v : V', y = T' (x'+v) := by
    obtain ⟨v,hv⟩ := transformedMinimizer_mem_affine V x T
    refine ⟨⟨responseEmbed H j v,⟨v,v.property,rfl⟩⟩,?_⟩
    change responseEmbed H j (transformedMinimizer V x T) =
      T' (responseEmbed H j x+responseEmbed H j v)
    rw [hv,← map_add,responseTransform_embed]
  obtain ⟨v,hv⟩ := hya
  obtain ⟨w,hw⟩ := transformedMinimizer_mem_affine V' x' T'
  have hd : y-Y ∈ transformedVariation V' T' := by
    refine ⟨((v-w:V') : ResponseDirectSum H),(v-w).property,?_⟩
    change T' ((v:ResponseDirectSum H)-(w:ResponseDirectSum H)) = y-Y
    rw [hv,show Y = T' (x'+w) from hw,map_sub]
    simp only [map_add]
    abel
  have hyorth (u : transformedVariation V' T') : ⟪y,(u:ResponseDirectSum H)⟫ = 0 := by
    obtain ⟨u₀,hu₀,hu⟩ := u.property
    obtain ⟨a,ha,hea⟩ := Submodule.mem_map.mp hu₀
    have he : (u:ResponseDirectSum H) = responseEmbed H j (T a) := by
      rw [← hu,← hea]
      exact responseTransform_embed H j A a
    rw [he,show y = responseEmbed H j (transformedMinimizer V x T) from rfl,inner_responseEmbed]
    simp only [responseEmbed_apply,PiLp.single_eq_same]
    exact transformedMinimizer_orthogonal V x T ⟨T a,⟨a,ha,rfl⟩⟩
  have hz : ⟪y-Y,y-Y⟫ = 0 := by
    rw [inner_sub_left,hyorth ⟨y-Y,hd⟩,transformedMinimizer_orthogonal V' x' T' ⟨y-Y,hd⟩,sub_zero]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hz)).symm

theorem responseOpEmbed_sum {I : Type*} (S : Finset I) (j : J)
    (L : I → H j →L[ℝ] H j) (a : I → ℝ) :
    responseOpEmbed H j (∑ b ∈ S, a b • L b) =
      ∑ b ∈ S, a b • responseOpEmbed H j (L b) := by
  rw [← responseOpEmbedCLM_apply,map_sum]
  simp only [map_smul,responseOpEmbedCLM_apply]

theorem norm_sq_transformedMinimizer_responseEmbed (j : J) (V : Submodule ℝ (H j))
    (x : H j) (A : H j →L[ℝ] H j) :
    ‖transformedMinimizer (V.map (responseEmbed H j).toLinearMap) (responseEmbed H j x)
      (1+responseOpEmbed H j A)‖^2 = ‖transformedMinimizer V x (1+A)‖^2 := by
  rw [transformedMinimizer_responseEmbed,norm_responseEmbed]

theorem inner_responseEmbed_responseEmbed (j : J) (x y : H j) :
    ⟪responseEmbed H j x,responseEmbed H j y⟫ = ⟪x,y⟫ := by rw [inner_responseEmbed]; simp

theorem quadratic_responseEmbed (j : J) (A : H j →L[ℝ] H j) (x : H j) :
    ⟪responseEmbed H j x,responseOpEmbed H j A (responseEmbed H j x)⟫ = ⟪x,A x⟫ := by
  rw [responseOpEmbed_embed,inner_responseEmbed_responseEmbed]

theorem symm_responseOpEmbed (j : J) (B : H j →L[ℝ] H j)
    (h : ∀ x y,⟪B x,y⟫ = ⟪x,B y⟫) (x y : ResponseDirectSum H) :
    ⟪responseOpEmbed H j B x,y⟫ = ⟪x,responseOpEmbed H j B y⟫ := by
  rw [responseOpEmbed_apply,responseOpEmbed_apply,inner_responseEmbed,h]
  calc
    _ = ⟪B (y j),x j⟫ := real_inner_comm _ _
    _ = ⟪responseEmbed H j (B (y j)), x⟫ := (inner_responseEmbed H j _ x).symm
    _ = _ := real_inner_comm _ _

theorem partialStreamEnergy_responseEmbed {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (j : J) (V : Submodule ℝ (H j)) (x : H j)
    (L : ℕ → H j →L[ℝ] H j) (ξ : X → ℝ) (N : ℕ) (e : ℕ → X) :
    partialStreamEnergy (V.map (responseEmbed H j).toLinearMap) (responseEmbed H j x)
      (fun b => responseOpEmbed H j (L b)) ξ N e = partialStreamEnergy V x L ξ N e := by
  rw [partialStreamEnergy_eq,partialStreamEnergy_eq,← responseOpEmbed_sum,
    norm_sq_transformedMinimizer_responseEmbed]

theorem tendsto_responseOpEmbed_sum_zero (j : J) (L : ℕ → H j →L[ℝ] H j) (a : ℕ → ℝ)
    (h : Tendsto (fun N => ∑ b ∈ range N, a b • L b) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ b ∈ range N, a b • responseOpEmbed H j (L b)) atTop (𝓝 0) := by
  have hh := (responseOpEmbedCLM H j).continuous.continuousAt.tendsto.comp h
  rw [map_zero] at hh
  apply hh.congr
  intro N
  exact responseOpEmbed_sum H (range N) j L a

end OrientedLines.Analysis
