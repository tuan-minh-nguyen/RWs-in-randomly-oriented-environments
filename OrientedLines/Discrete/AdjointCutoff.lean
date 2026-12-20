module

public import OrientedLines.Discrete.AdjointMoments
public import OrientedLines.Discrete.PlaquetteOperator
public import OrientedLines.Discrete.AnisotropicPoincare

/-! # Testing the adjoint equation

The weighted stream commutator and the glued slab test (loccont) of Proposition 4.1.
-/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (U : Box d)

private theorem abs_face_cutoff_le (a b c e u v w t m δ : ℝ) (hδ : 0≤δ)
    (hu : |u-m|≤δ) (hv : |v-m|≤δ) (hw : |w-m|≤δ) (ht : |t-m|≤δ) :
    |(u*a+v*b)/2*((c+e)/2)-(w*c+t*e)/2*((a+b)/2)|≤
      δ/2*(a^2+b^2+c^2+e^2) := by
  have hmul (x y k : ℝ) (hk : |k-m|≤δ) : |(k-m)*x*y|≤δ*((x^2+y^2)/2) := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ δ*(|x| * |y|) := by
        rw [←mul_assoc]; gcongr
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hδ
        nlinarith [sq_nonneg (|x| - |y|),sq_abs x,sq_abs y]
  have h₁ := hmul a c u hu
  have h₂ := hmul a e u hu
  have h₃ := hmul b c v hv
  have h₄ := hmul b e v hv
  have h₅ := hmul c a w hw
  have h₆ := hmul c b w hw
  have h₇ := hmul e a t ht
  have h₈ := hmul e b t ht
  have heq : (u*a+v*b)/2*((c+e)/2)-(w*c+t*e)/2*((a+b)/2)=
      ((((u-m)*a*c) + (u-m)*a*e + (v-m)*b*c + (v-m)*b*e) -
        ((w-m)*c*a + (w-m)*c*b + (t-m)*e*a + (t-m)*e*b))/4 := by ring
  rw [heq,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  have ha := abs_add_le ((u-m)*a*c+(u-m)*a*e+(v-m)*b*c+(v-m)*b*e)
      (-((w-m)*c*a+(w-m)*c*b+(t-m)*e*a+(t-m)*e*b))
  rw [←sub_eq_add_neg,abs_neg] at ha
  have hb := abs_add_le ((u-m)*a*c+(u-m)*a*e+(v-m)*b*c) ((v-m)*b*e)
  have hc := abs_add_le ((u-m)*a*c+(u-m)*a*e) ((v-m)*b*c)
  have hd := abs_add_le ((u-m)*a*c) ((u-m)*a*e)
  have he := abs_add_le ((w-m)*c*a+(w-m)*c*b+(t-m)*e*a) ((t-m)*e*b)
  have hf := abs_add_le ((w-m)*c*a+(w-m)*c*b) ((t-m)*e*a)
  have hg := abs_add_le ((w-m)*c*a) ((w-m)*c*b)
  nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,ha,hb,hc,hd,he,hf,hg]

private theorem sum_plaquette_incident_sq_le (hU : 0<U.volume)
    (f : ↥U.plaquettes→↥U.edges) (j : ↥U.plaquettes→Fin d)
    (hf : Function.Injective (fun p=>(f p,j p)))
    (hw : ∀ p, U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2≤
      2*U.edgeWeight (f p).val.1 (f p).val.2)
    (F : Site d→Fin d→ℝ) :
    ∑ p : ↥U.plaquettes,(U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2/U.volume)*
      (F (f p).val.1 (f p).val.2)^2≤2*d*U.edgeInner F F := by
  let z := U.weightedEdgeRestrict F
  have hp (p : ↥U.plaquettes) :
      (U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2/U.volume)*
      (F (f p).val.1 (f p).val.2)^2≤2*(z.ofLp (f p))^2 := by
    have hh := U.sq_scaled_incident_le hU p (f p) (hw p) z
    have he : z.ofLp (f p)/U.edgeScale (f p)=F (f p).val.1 (f p).val.2 := by
      rw [← U.weightedEdgeExtend_apply_mem,U.weightedEdgeExtend_weightedEdgeRestrict hU F _ (f p).property]
    rw [he,mul_pow,plaquetteScale,Real.sq_sqrt] at hh
    · exact hh
    · unfold plaquetteWeight
      exact div_nonneg (Finset.prod_nonneg fun i _=>(U.faceWeight_pos _ i).le) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ p : ↥U.plaquettes,2*(z.ofLp (f p))^2 := Finset.sum_le_sum fun p _=>hp p
    _ = 2*(∑ p : ↥U.plaquettes,(z.ofLp (f p))^2) := by rw [Finset.mul_sum]
    _ ≤ 2*((d:ℝ)*‖z‖^2) := mul_le_mul_of_nonneg_left (U.sum_sq_incident_le _ hf z) (by norm_num)
    _ = _ := by rw [U.norm_sq_weightedEdgeRestrict]; ring

/-- The skew stream commutator is bounded by the variation of the edge multiplier
on each face. -/
theorem abs_edgeInner_streamOp_cutoff_le (hU : 0<U.volume)
    (κ : Site d→Fin d→Fin d→ℝ) (F η : Site d→Fin d→ℝ) (χ : Site d→ℝ)
    {K δ : ℝ} (hK : 0≤K) (hδ : 0≤δ)
    (hκ : ∀ p : ↥U.plaquettes, |κ p.val.1 p.val.2.1 p.val.2.2|≤K)
    (hη : ∀ p : ↥U.plaquettes,
      |η p.val.1 p.val.2.1-χ p.val.1|≤δ ∧
      |η (p.val.1+unit p.val.2.2) p.val.2.1-χ p.val.1|≤δ ∧
      |η p.val.1 p.val.2.2-χ p.val.1|≤δ ∧
      |η (p.val.1+unit p.val.2.1) p.val.2.2-χ p.val.1|≤δ) :
    |U.edgeInner (fun x i=>η x i*F x i) (U.streamOp κ F)|≤
      4*d*K*δ*U.edgeInner F F := by
  let H := fun (f : ↥U.plaquettes→↥U.edges) (p : ↥U.plaquettes)=>
    (U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2/U.volume)*(F (f p).val.1 (f p).val.2)^2
  have ha := U.sum_plaquette_incident_sq_le hU U.lowerA (fun p=>p.val.2.2)
    U.lowerA_injective U.plaquetteWeight_lowerA_le F
  have hb := U.sum_plaquette_incident_sq_le hU U.upperA (fun p=>p.val.2.2)
    U.upperA_injective U.plaquetteWeight_upperA_le F
  have hc := U.sum_plaquette_incident_sq_le hU U.lowerB (fun p=>p.val.2.1)
    U.lowerB_injective U.plaquetteWeight_lowerB_le F
  have hd := U.sum_plaquette_incident_sq_le hU U.upperB (fun p=>p.val.2.1)
    U.upperB_injective U.plaquetteWeight_upperB_le F
  change ∑ p,H U.lowerA p≤_ at ha
  change ∑ p,H U.upperA p≤_ at hb
  change ∑ p,H U.lowerB p≤_ at hc
  change ∑ p,H U.upperB p≤_ at hd
  rw [U.edgeInner_streamOp,streamForm,Finset.sum_div]
  rw [Finset.sum_subtype U.plaquettes (fun _=>Iff.rfl) (fun p=>
    U.plaquetteWeight p.1 p.2.1 p.2.2 * κ p.1 p.2.1 p.2.2 *
      (faceA (fun x i=>η x i*F x i) p.1 p.2.1 p.2.2 * faceB F p.1 p.2.1 p.2.2 -
        faceB (fun x i=>η x i*F x i) p.1 p.2.1 p.2.2 * faceA F p.1 p.2.1 p.2.2)/U.volume)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ p : ↥U.plaquettes,K*δ/2*(H U.lowerA p+H U.upperA p+H U.lowerB p+H U.upperB p) := by
      apply Finset.sum_le_sum
      intro p _
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hη p
      have hp := abs_face_cutoff_le (F p.val.1 p.val.2.1)
        (F (p.val.1+unit p.val.2.2) p.val.2.1)
        (F p.val.1 p.val.2.2) (F (p.val.1+unit p.val.2.1) p.val.2.2)
        (η p.val.1 p.val.2.1) (η (p.val.1+unit p.val.2.2) p.val.2.1)
        (η p.val.1 p.val.2.2) (η (p.val.1+unit p.val.2.1) p.val.2.2)
        (χ p.val.1) δ hδ h₁ h₂ h₃ h₄
      have hW : 0≤U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2 := by
        unfold plaquetteWeight
        exact Finset.prod_nonneg fun i _=>(U.faceWeight_pos _ i).le
      rw [abs_div,abs_mul,abs_mul,abs_of_nonneg hW,abs_of_nonneg (Nat.cast_nonneg U.volume : (0:ℝ)≤U.volume)]
      unfold H lowerA upperA lowerB upperB
      dsimp only
      calc
        _ ≤ (U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2*K*
          (δ/2*((F p.val.1 p.val.2.1)^2+(F (p.val.1+unit p.val.2.2) p.val.2.1)^2+
            (F p.val.1 p.val.2.2)^2+(F (p.val.1+unit p.val.2.1) p.val.2.2)^2)))/U.volume := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          gcongr
          · exact hκ p
          · exact hp
        _ = _ := by ring
    _ = K*δ/2*((∑ p,H U.lowerA p)+(∑ p,H U.upperA p)+(∑ p,H U.lowerB p)+(∑ p,H U.upperB p)) := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
    _ ≤ K*δ/2*(2*d*U.edgeInner F F+2*d*U.edgeInner F F+2*d*U.edgeInner F F+2*d*U.edgeInner F F) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add ha hb) hc) hd) (by positivity)
    _ = _ := by ring

/-- Testing the adjoint equation with any zero-boundary function whose edge
gradient has the product-rule decomposition. -/
theorem adjoint_cutoff_test (ν : ℝ) (κ : Site d→Fin d→Fin d→ℝ)
    (z f : Site d→ℝ) (η V : Site d→Fin d→ℝ)
    (hz : ∀ x∈U.interior,U.adjDiv (U.adjointFlux ν κ z) x=0)
    (hf : f∈U.zeroBoundary)
    (hgrad : ∀ e∈U.edges,grad f e.1 e.2=
      η e.1 e.2*grad z e.1 e.2+V e.1 e.2) :
    ν*U.edgeInner (fun x i=>η x i*grad z x i) (grad z)=
      U.edgeInner V (U.adjointFlux ν κ z)+
        U.edgeInner (fun x i=>η x i*grad z x i) (U.streamOp κ (grad z)) := by
  have hzero : U.edgeInner (grad f) (U.adjointFlux ν κ z)=0 := by
    rw [U.edgeInner_grad,inner]
    have hh : ∑ x∈U.vertices,U.vertexWeight x*f x*U.adjDiv (U.adjointFlux ν κ z) x=0 := by
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : x∈U.interior
      · rw [hz x hx,mul_zero]
      · rw [U.mem_zeroBoundary.mp hf x hx,mul_zero,zero_mul]
    rw [hh,zero_div]
  have he : U.edgeInner (grad f) (U.adjointFlux ν κ z)=
      U.edgeInner ((fun x i=>η x i*grad z x i)+V) (U.adjointFlux ν κ z) :=
    U.edgeInner_congr_left hgrad
  rw [he,U.edgeInner_add_left] at hzero
  have hp : U.edgeInner (fun x i=>η x i*grad z x i) (U.adjointFlux ν κ z)=
      -ν*U.edgeInner (fun x i=>η x i*grad z x i) (grad z)+
        U.edgeInner (fun x i=>η x i*grad z x i) (U.streamOp κ (grad z)) := by
    unfold adjointFlux
    rw [U.edgeInner_add_right,←neg_smul,U.edgeInner_smul_right]
  rw [hp] at hzero
  linarith

/-- The local cutoff estimate (loccont), for the weighted stream operator. -/
theorem adjoint_cutoff_test_le (hU : 0<U.volume)
    (ν : ℝ) (κ : Site d→Fin d→Fin d→ℝ)
    (z f χ : Site d→ℝ) (η V : Site d→Fin d→ℝ)
    (hz : ∀ x∈U.interior,U.adjDiv (U.adjointFlux ν κ z) x=0)
    (hf : f∈U.zeroBoundary)
    (hgrad : ∀ e∈U.edges,grad f e.1 e.2=η e.1 e.2*grad z e.1 e.2+V e.1 e.2)
    {K δ : ℝ} (hK : 0≤K) (hδ : 0≤δ)
    (hκ : ∀ p : ↥U.plaquettes, |κ p.val.1 p.val.2.1 p.val.2.2|≤K)
    (hη : ∀ p : ↥U.plaquettes,
      |η p.val.1 p.val.2.1-χ p.val.1|≤δ ∧
      |η (p.val.1+unit p.val.2.2) p.val.2.1-χ p.val.1|≤δ ∧
      |η p.val.1 p.val.2.2-χ p.val.1|≤δ ∧
      |η (p.val.1+unit p.val.2.1) p.val.2.2-χ p.val.1|≤δ) :
    ν*U.edgeInner (fun x i=>η x i*grad z x i) (grad z)≤
      |U.edgeInner V (U.adjointFlux ν κ z)|+4*d*K*δ*U.edgeInner (grad z) (grad z) := by
  rw [U.adjoint_cutoff_test ν κ z f η V hz hf hgrad]
  exact add_le_add (le_abs_self _) ((le_abs_self _).trans
    (U.abs_edgeInner_streamOp_cutoff_le hU κ (grad z) η χ hK hδ hκ hη))

/-- The midpoint cutoff differs from its value at the base vertex of a face by
at most three halves of its edge gradient bound. -/
theorem edgeAvg_face_variation (χ : Site d→ℝ) {δ : ℝ}
    (hδ : 0≤δ) (hχ : ∀ e∈U.edges,|grad χ e.1 e.2|≤δ)
    (p : ↥U.plaquettes) :
    |edgeAvg χ p.val.1 p.val.2.1-χ p.val.1|≤3*δ/2 ∧
    |edgeAvg χ (p.val.1+unit p.val.2.2) p.val.2.1-χ p.val.1|≤3*δ/2 ∧
    |edgeAvg χ p.val.1 p.val.2.2-χ p.val.1|≤3*δ/2 ∧
    |edgeAvg χ (p.val.1+unit p.val.2.1) p.val.2.2-χ p.val.1|≤3*δ/2 := by
  have h₁ := abs_le.mp (hχ _ (U.mem_edges_of_mem_plaquettes_lowerA p.property))
  have h₂ := abs_le.mp (hχ _ (U.mem_edges_of_mem_plaquettes_upperA p.property))
  have h₃ := abs_le.mp (hχ _ (U.mem_edges_of_mem_plaquettes_lowerB p.property))
  have h₄ := abs_le.mp (hχ _ (U.mem_edges_of_mem_plaquettes_upperB p.property))
  simp only [grad] at h₁ h₂ h₃ h₄
  change -δ≤χ (p.val.1+unit p.val.2.1)-χ p.val.1 ∧ _ at h₁
  change -δ≤χ ((p.val.1+unit p.val.2.2)+unit p.val.2.1)-χ (p.val.1+unit p.val.2.2) ∧ _ at h₂
  change -δ≤χ (p.val.1+unit p.val.2.2)-χ p.val.1 ∧ _ at h₃
  change -δ≤χ ((p.val.1+unit p.val.2.1)+unit p.val.2.2)-χ (p.val.1+unit p.val.2.1) ∧ _ at h₄
  simp only [edgeAvg,abs_le]
  exact ⟨⟨by linarith [h₁.1,h₁.2],by linarith [h₁.1,h₁.2]⟩,
    ⟨by linarith [h₃.1,h₃.2,h₂.1,h₂.2],by linarith [h₃.1,h₃.2,h₂.1,h₂.2]⟩,
    ⟨by linarith [h₃.1,h₃.2],by linarith [h₃.1,h₃.2]⟩,
    ⟨by linarith [h₁.1,h₁.2,h₄.1,h₄.2],by linarith [h₁.1,h₁.2,h₄.1,h₄.2]⟩⟩

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Partition

variable {d : ℕ} {U : Box d} (P : Partition U)

/-- The test function of Step 3, formed by the slab cutoffs and their respective
weighted cell means. -/
noncomputable def cutoffTest (χ : P.Index→Site d→ℝ) (z : Site d→ℝ) : Site d→ℝ :=
  P.glue (fun k x=>χ k x*(z x-(P.cell k).inner z 1))

/-- The second term in the discrete product rule for the glued cutoff test. -/
noncomputable def cutoffField (χ : P.Index→Site d→ℝ) (z : Site d→ℝ) : Site d→Fin d→ℝ :=
  fun x i=>grad (P.cutoffTest χ z) x i-edgeAvg (P.glue χ) x i*grad z x i

theorem cutoffTest_mem_zeroBoundary (χ : P.Index→Site d→ℝ) (z : Site d→ℝ)
    (hχ : ∀ k,χ k∈(P.cell k).zeroBoundary) : P.cutoffTest χ z∈U.zeroBoundary := by
  apply P.glue_mem_zeroBoundary
  intro k x hx
  change χ k x*(z x-(P.cell k).inner z 1)=0
  rw [(P.cell k).mem_zeroBoundary.mp (hχ k) x hx,zero_mul]

theorem edgeAvg_glue_eq_of_mem_edges (χ : P.Index→Site d→ℝ)
    (hχ : ∀ k,χ k∈(P.cell k).zeroBoundary) {k : P.Index} {e : Site d×Fin d}
    (he : e∈(P.cell k).edges) :
    edgeAvg (P.glue χ) e.1 e.2=edgeAvg (χ k) e.1 e.2 := by
  obtain ⟨h₁,h₂⟩ := (P.cell k).mem_edges.mp he
  unfold edgeAvg
  rw [P.glue_eq_of_mem_vertices hχ h₁,P.glue_eq_of_mem_vertices hχ h₂]

theorem cutoffField_eq_of_mem_edges (χ : P.Index→Site d→ℝ) (z : Site d→ℝ)
    (hχ : ∀ k,χ k∈(P.cell k).zeroBoundary) {k : P.Index} {e : Site d×Fin d}
    (he : e∈(P.cell k).edges) :
    P.cutoffField χ z e.1 e.2=
      edgeAvg (fun x=>z x-(P.cell k).inner z 1) e.1 e.2*grad (χ k) e.1 e.2 := by
  have hf : ∀ k,(fun x=>χ k x*(z x-(P.cell k).inner z 1))∈(P.cell k).zeroBoundary := by
    intro j x hx
    change χ j x*(z x-(P.cell j).inner z 1)=0
    rw [(P.cell j).mem_zeroBoundary.mp (hχ j) x hx,zero_mul]
  unfold cutoffField cutoffTest
  rw [P.grad_glue_eq_of_mem_edges hf he,P.edgeAvg_glue_eq_of_mem_edges χ hχ he,grad_mul]
  have hg : grad (fun x=>z x-(P.cell k).inner z 1) e.1 e.2=grad z e.1 e.2 := by
    unfold grad
    ring
  rw [hg]
  ring

/-- Step 3 tests the actual glued slab function. The constant is explicit, and
only the first difference bound on the glued cutoff enters. -/
theorem cutoff_local_contraction (hU : 0<U.volume)
    (ν : ℝ) (κ : Site d→Fin d→Fin d→ℝ)
    (z : Site d→ℝ) (χ : P.Index→Site d→ℝ)
    (hz : ∀ x∈U.interior,U.adjDiv (U.adjointFlux ν κ z) x=0)
    (hχ : ∀ k,χ k∈(P.cell k).zeroBoundary)
    {K δ : ℝ} (hK : 0≤K) (hδ : 0≤δ)
    (hκ : ∀ p : ↥U.plaquettes, |κ p.val.1 p.val.2.1 p.val.2.2|≤K)
    (hgrad : ∀ e∈U.edges,|grad (P.glue χ) e.1 e.2|≤δ) :
    ν*U.edgeInner (fun x i=>edgeAvg (P.glue χ) x i*grad z x i) (grad z)≤
      |U.edgeInner (P.cutoffField χ z) (U.adjointFlux ν κ z)|+
        6*d*K*δ*U.edgeInner (grad z) (grad z) := by
  have hh := U.adjoint_cutoff_test_le hU ν κ z (P.cutoffTest χ z) (P.glue χ)
    (edgeAvg (P.glue χ)) (P.cutoffField χ z) hz (P.cutoffTest_mem_zeroBoundary χ z hχ)
    (fun e _=>by unfold cutoffField; ring) hK (show 0≤3*δ/2 by positivity) hκ
    (U.edgeAvg_face_variation (P.glue χ) hδ hgrad)
  convert hh using 1; ring

end OrientedLines.Discrete.Partition
