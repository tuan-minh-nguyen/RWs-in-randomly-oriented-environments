module

public import OrientedLines.Discrete.Dual
public import OrientedLines.Discrete.FreeDirection
public import OrientedLines.Discrete.Gluing
public import OrientedLines.Discrete.TrialBound

/-! # Local adjoint estimates for Proposition 4.1

We prove the restriction of the adjoint equation to a subcell, the local
mean-gradient and mean-flux bound, the partition formula for the flux
pairing, and the variance and face-average identities used in the
anisotropic Poincaré inequality.
-/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (U B : Box d)

theorem interior_subset_of_vertices_subset (hBU : B.vertices⊆U.vertices) :
    B.interior⊆U.interior := by
  intro x hx
  apply U.mem_interior.mpr
  intro i
  have h₁ := (U.mem_vertices.mp (hBU (B.sub_unit_mem_vertices hx i))) i
  have h₂ := (U.mem_vertices.mp (hBU (B.add_unit_mem_vertices hx i))) i
  simp only [Pi.sub_apply,Pi.add_apply,unit_self] at h₁ h₂
  omega

/-- The adjoint flux in a cell, with the sign convention of Proposition 4.1. -/
noncomputable def adjointFlux (ν : ℝ) (κ : Site d→Fin d→Fin d→ℝ) (h : Site d→ℝ) :
    Site d→Fin d→ℝ :=
  -(ν • grad h)+U.streamOp κ (grad h)

/-- The adjoint equation restricts to every subcell, without any assumption on the
curl of the plaquette coefficients. -/
theorem adjDiv_adjointFlux_subcell {κ : Site d→Fin d→Fin d→ℝ}
    (hκ : ∀ x i j,κ x i j= -κ x j i) (hBU : B.vertices⊆U.vertices)
    (ν : ℝ) (h : Site d→ℝ) {x : Site d} (hx : x∈B.interior) :
    B.adjDiv (B.adjointFlux ν κ h) x=U.adjDiv (U.adjointFlux ν κ h) x := by
  have hxU := U.interior_subset_of_vertices_subset B hBU hx
  rw [B.adjDiv_interior hx,U.adjDiv_interior hxU]
  apply Finset.sum_congr rfl
  intro i _
  simp only [adjointFlux,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  rw [B.streamOp_eq_streamFull_of_interior hx i (Or.inr rfl) κ hκ,
    B.streamOp_eq_streamFull_of_interior hx i (Or.inl rfl) κ hκ,
    U.streamOp_eq_streamFull_of_interior hxU i (Or.inr rfl) κ hκ,
    U.streamOp_eq_streamFull_of_interior hxU i (Or.inl rfl) κ hκ]

theorem dualForm_lower_of_coarseForm_weighted_upper (hsize : ∀ i,0<U.size i)
    (hU : 0<U.volume) {ν C : ℝ} (hν : 0<ν) (hC : 0<C)
    (κ : Site d→Fin d→Fin d→ℝ) (s : Fin d→ℝ) (hs : ∀ i,0<s i)
    (hupper : ∀ p q : Fin d→ℝ,U.coarseForm (fun _ _=>ν) κ p q≤
      C*(∑ i,(s i*p i^2+ (s i)⁻¹*q i^2)))
    (p q : Fin d→ℝ) :
    C⁻¹*(∑ i,(s i*p i^2+(s i)⁻¹*q i^2))≤
      U.dualForm hsize hU (fun _ _=>hν) κ (p,q) (p,q) := by
  let P : Datum d := (p,q)
  let R : Datum d := (fun i=>C⁻¹*(s i)⁻¹*q i,fun i=>C⁻¹*s i*p i)
  have h := U.le_invForm hsize hU (fun _ _=>hν) κ (swapPair P) R
  have hup := hupper R.1 R.2
  rw [U.coarseForm_eq_coarseBil hU (fun _ _=>hν) κ R] at hup
  have hdot : datumDot (swapPair P) R=C⁻¹*(∑ i,(s i*p i^2+(s i)⁻¹*q i^2)) := by
    unfold datumDot dotProduct
    simp only [P,R,swapPair]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hnorm : C*(∑ i,(s i*R.1 i^2+(s i)⁻¹*R.2 i^2))=C⁻¹*(∑ i,(s i*p i^2+(s i)⁻¹*q i^2)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [R]
    field_simp [hC.ne',(hs i).ne']
    ring
  rw [hdot] at h
  rw [hnorm] at hup
  change _≤U.invForm hsize hU (fun _ _=>hν) κ (swapPair P) (swapPair P)
  linarith

/-- The local mean-gradient and mean-flux bound (contract.cell). -/
theorem adjointFlux_mean_bound (hsize : ∀ i,0<U.size i)
    (hU : 0<U.volume) {ν C : ℝ} (hν : 0<ν) (hC : 0<C)
    (κ : Site d→Fin d→Fin d→ℝ) (s : Fin d→ℝ) (hs : ∀ i,0<s i)
    (hupper : ∀ p q : Fin d→ℝ,U.coarseForm (fun _ _=>ν) κ p q≤
      C*(∑ i,(s i*p i^2+(s i)⁻¹*q i^2)))
    (h : Site d→ℝ) (hh : ∀ x∈U.interior,U.adjDiv (U.adjointFlux ν κ h) x=0) :
    (∑ i,(s i*(U.edgeMean (grad h) i)^2+(s i)⁻¹*(U.edgeMean (U.adjointFlux ν κ h) i)^2))≤
      2*C*ν*U.edgeInner (grad h) (grad h) := by
  let p := U.edgeMean (grad h)
  let q := U.edgeMean (U.adjointFlux ν κ h)
  let z : EdgePair d := (grad h,U.adjointFlux ν κ h)
  have hz : U.IsAdmissibleDual p q z :=
    ⟨⟨h,fun _ _=>rfl⟩,fun _=>rfl,hh,fun _=>rfl⟩
  obtain ⟨W,hW,hmin,hvalue⟩ := U.exists_isMin_isAdmissibleDual hsize hU (fun _ _=>hν) κ (p,q)
  have hl := U.dualForm_lower_of_coarseForm_weighted_upper hsize hU hν hC κ s hs hupper p q
  have hu := hmin z hz
  rw [hvalue] at hu
  have he : U.energy (fun _ _=>ν) κ z=2*ν*U.edgeInner (grad h) (grad h) := by
    rw [U.energy_eq]
    change U.edgeInner (grad h) (mulHom (fun _ _=>ν) (grad h))+
      U.edgeInner (U.adjointFlux ν κ h-U.streamOp κ (grad h))
        (mulHom (fun _ _=>ν⁻¹) (U.adjointFlux ν κ h-U.streamOp κ (grad h)))=_
    have hdiff : U.adjointFlux ν κ h-U.streamOp κ (grad h)= -(ν • grad h) := by
      unfold adjointFlux
      abel
    rw [hdiff,← neg_smul,U.edgeInner_mulHom_const,U.edgeInner_mulHom_const,U.edgeInner_smul_left,U.edgeInner_smul_right]
    field_simp [hν.ne']
    ring
  rw [he] at hu
  have hh' := (hl.trans hu)
  rw [← div_eq_inv_mul,div_le_iff₀ hC] at hh'
  exact hh'.trans_eq (by ring)

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (U : Box d)

theorem edgeInner_split_mean (V J : Site d→Fin d→ℝ) :
    U.edgeInner V J=(∑ i,U.edgeMean V i*U.edgeMean J i)+
      U.edgeInner (V-constField (U.edgeMean V)) J := by
  have he : V=constField (U.edgeMean V)+(V-constField (U.edgeMean V)) := by abel
  conv_lhs => rw [he]
  rw [U.edgeInner_add_left,U.edgeInner_comm (constField _) J,U.edgeInner_constField]

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Partition
open Finset
variable {d : ℕ} {U : Box d} (P : Partition U)

/-- The adjoint flux has the same partition identity as the stream operator. -/
theorem adjointFlux_glue (hU : 0<U.volume) (ν : ℝ) (κ : Site d→Fin d→Fin d→ℝ)
    (h : Site d→ℝ) {e : Site d × Fin d} (he : e∈U.edges) :
    P.glueEdge (fun k=>(P.cell k).adjointFlux ν κ h) e.1 e.2=U.adjointFlux ν κ h e.1 e.2 := by
  unfold Box.adjointFlux
  rw [P.glueEdge_add]
  simp only [Pi.add_apply]
  rw [P.glueEdge_const _ he,← P.streamOp_glue hU]

/-- The exact cutoff-flux pairing on a partition, including the centered edge fields. -/
theorem edgeInner_adjointFlux_eq_sum (hU : 0<U.volume) (ν : ℝ) (κ : Site d→Fin d→Fin d→ℝ)
    (h : Site d→ℝ) (V : Site d→Fin d→ℝ) :
    U.edgeInner V (U.adjointFlux ν κ h)=
      ∑ k : P.Index,((P.cell k).volume:ℝ)/U.volume*
        ((∑ i,(P.cell k).edgeMean V i*(P.cell k).edgeMean ((P.cell k).adjointFlux ν κ h) i)+
          (P.cell k).edgeInner (V-constField ((P.cell k).edgeMean V)) ((P.cell k).adjointFlux ν κ h)) := by
  have he : U.edgeInner V (U.adjointFlux ν κ h)=U.edgeInner V (P.glueEdge (fun k=>(P.cell k).adjointFlux ν κ h)) := by
    unfold Box.edgeInner
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    rw [P.adjointFlux_glue hU ν κ h he]
  rw [he,P.edgeInner_glueEdge]
  exact Finset.sum_congr rfl fun k _=>by rw [(P.cell k).edgeInner_split_mean]

end OrientedLines.Discrete.Partition

namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (U : Box d)

/-- The variance under the vertex weights, decomposed about any constant. -/
theorem inner_sub_const_eq_variance (hsize : ∀ i,0<U.size i) (h : Site d→ℝ) (c : ℝ) :
    U.inner (fun x=>h x-c) (fun x=>h x-c)=
      U.inner (fun x=>h x-U.inner h 1) (fun x=>h x-U.inner h 1)+(U.inner h 1-c)^2 := by
  have hvol : (U.volume:ℝ)≠0 := by exact_mod_cast (U.volume_pos_iff.mpr hsize).ne'
  let m := U.inner h 1
  have hm : ∑ x ∈ U.vertices,U.vertexWeight x*h x=(U.volume:ℝ)*m := by
    dsimp [m,inner]
    simp only [mul_one]
    field_simp
  change U.inner (fun x=>h x-c) (fun x=>h x-c)=
    U.inner (fun x=>h x-m) (fun x=>h x-m)+(m-c)^2
  have hsum (b : ℝ) : U.inner (fun x=>h x-b) (fun x=>h x-b)=
      U.inner h h-2*b*m+b^2 := by
    unfold inner
    have hs : (∑ x ∈ U.vertices,U.vertexWeight x*(h x-b)*(h x-b))=
      (∑ x ∈ U.vertices,U.vertexWeight x*h x*h x) -
        2*b*(∑ x ∈ U.vertices,U.vertexWeight x*h x)+b^2*(∑ x ∈ U.vertices,U.vertexWeight x) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _=>by ring
    rw [hs,hm,U.sum_vertexWeight_vertices hsize]
    field_simp
  rw [hsum c,hsum m]
  ring

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Partition
open Finset
variable {d : ℕ} {U : Box d} (P : Partition U)

/-- The exact variance decomposition over the cells, with their volume weights. -/
theorem inner_sub_mean_eq_sum (h : Site d→ℝ) :
    U.inner (fun x=>h x-U.inner h 1) (fun x=>h x-U.inner h 1)=
      ∑ k : P.Index,((P.cell k).volume:ℝ)/U.volume*
        ((P.cell k).inner (fun x=>h x-(P.cell k).inner h 1) (fun x=>h x-(P.cell k).inner h 1)+
          ((P.cell k).inner h 1-U.inner h 1)^2) := by
  rw [← P.sum_cells_inner (fun x=>h x-U.inner h 1) (fun x=>h x-U.inner h 1)]
  apply Finset.sum_congr rfl
  intro k _
  rw [(P.cell k).inner_sub_const_eq_variance (P.cell_size_pos k)]

end OrientedLines.Discrete.Partition

namespace OrientedLines.Discrete
open Finset

private theorem sum_trapezoid (f : ℕ→ℝ) {n : ℕ} (hn : 0<n) :
    (∑ t ∈ range (n+1),(if t=0 ∨ t=n then (1:ℝ)/2 else 1)*f t)=
      ∑ t ∈ range n,(f t+f (t+1))/2 := by
  have he : ∀ t : ℕ,(if t=0 ∨ t=n then (1:ℝ)/2 else 1)*f t=
      f t-(if t=0 then f 0/2 else 0)-(if t=n then f n/2 else 0) := by
    intro t
    by_cases h0 : t=0 <;> by_cases hN : t=n <;> simp_all <;> ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq',
    if_pos (mem_range.mpr (by omega)),if_pos (mem_range.mpr (by omega))]
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  have hs := Finset.sum_range_succ f n
  have hs' := Finset.sum_range_succ' f n
  linarith

namespace Box
variable {d : ℕ} (U : Box d)

private theorem liftAt_eq_add_zsmul (i : Fin d) {y : Site d} (hy : y∈U.lowerFace i) (t : ℕ) :
    U.liftAt i y t=y+(t:ℤ) • unit i := by
  have hyi := (Finset.mem_filter.mp hy).2
  funext j
  by_cases hj : j=i
  · subst j; simp [liftAt_self,hyi]
  · simp [U.liftAt_of_ne hj,unit_of_ne hj]

private theorem vertexWeight_liftAt (i : Fin d) (y : Site d) (t : ℕ) :
    U.vertexWeight (U.liftAt i y t)=
      (if t=0 ∨ t=U.size i then (1:ℝ)/2 else 1)*U.edgeWeight y i := by
  unfold vertexWeight edgeWeight
  rw [Finset.compl_singleton] at *
  have he : U.faceWeight (U.liftAt i y t) i=(if t=0 ∨ t=U.size i then (1:ℝ)/2 else 1) := by
    unfold faceWeight
    rw [U.liftAt_self]
    have ht : U.corner i+(t:ℤ)=U.corner i ∨ U.corner i+(t:ℤ)=U.corner i+U.size i ↔ t=0 ∨ t=U.size i := by omega
    simp only [ht]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),he]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hji := Finset.ne_of_mem_erase hj
  rw [faceWeight_eq_axisWeight,faceWeight_eq_axisWeight,U.liftAt_of_ne hji]

/-- The edge midpoint average has the same mean as the vertex function. -/
theorem edgeMean_edgeAvg_eq_inner (hsize : ∀ i,0<U.size i) (h : Site d→ℝ) (i : Fin d) :
    U.edgeMean (edgeAvg h) i=U.inner h 1 := by
  unfold edgeMean inner
  congr 1
  rw [U.sum_edgeSet_line i,U.sum_vertices_eq_sum_lowerFace i]
  change (∑ y ∈ U.lowerFace i,∑ t ∈ range (U.size i),
    U.edgeWeight (y+(t:ℤ) • unit i) i*edgeAvg h (y+(t:ℤ) • unit i) i)=_
  apply Finset.sum_congr rfl
  intro y hy
  simp_rw [U.edgeWeight_add_zsmul,U.vertexWeight_liftAt]
  simp only [Pi.one_apply,mul_one]
  rw [← Finset.mul_sum]
  have he : ∑ t ∈ range (U.size i+1),
    (if t=0 ∨ t=U.size i then (1:ℝ)/2 else 1)*U.edgeWeight y i*h (U.liftAt i y t)=
      U.edgeWeight y i*∑ t ∈ range (U.size i+1),
        (if t=0 ∨ t=U.size i then (1:ℝ)/2 else 1)*h (U.liftAt i y t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _=>by ring
  rw [he,sum_trapezoid _ (hsize i)]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  unfold edgeAvg
  rw [← U.liftAt_eq_add_zsmul i hy t,U.liftAt_succ]

end Box
end OrientedLines.Discrete

namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (U : Box d)

/-- The mean on the section at height t perpendicular to the i-th axis.
For a cube of side a the normalization is 1/a². -/
noncomputable def faceMean (h : Site d→ℝ) (i : Fin d) (t : ℕ) : ℝ :=
    ((U.size i:ℝ)/U.volume)*∑ y ∈ U.lowerFace i,U.edgeWeight y i*h (U.liftAt i y t)

theorem sum_faceWeight_eq (hsize : ∀ i,0<U.size i) (i : Fin d) :
    (U.size i:ℝ)*(∑ y ∈ U.lowerFace i,U.edgeWeight y i)=(U.volume:ℝ) := by
  have he := U.sum_edgeWeight_edgeSet i hsize
  rw [U.sum_edgeSet_line i] at he
  change (∑ y ∈ U.lowerFace i,∑ t ∈ range (U.size i),U.edgeWeight (y+(t:ℤ) • unit i) i)=_ at he
  simp_rw [U.edgeWeight_add_zsmul,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  rwa [← Finset.mul_sum] at he

/-- Opposite face means differ by the side length times the mean gradient. -/
theorem faceMean_top_sub_bottom (h : Site d→ℝ) (i : Fin d) :
    U.faceMean h i (U.size i)-U.faceMean h i 0=(U.size i:ℝ)*U.edgeMean (grad h) i := by
  unfold faceMean edgeMean
  rw [← mul_sub,← Finset.sum_sub_distrib,U.sum_edgeSet_line i]
  rw [show (U.size i:ℝ)*((∑ y ∈ U.base i,∑ t ∈ range (U.size i),
    U.edgeWeight (y+(t:ℤ) • unit i) i*grad h (y+(t:ℤ) • unit i) i)/U.volume) =
    ((U.size i:ℝ)/U.volume)*(∑ y ∈ U.base i,∑ t ∈ range (U.size i),
    U.edgeWeight (y+(t:ℤ) • unit i) i*grad h (y+(t:ℤ) • unit i) i) by ring]
  apply congrArg (fun x : ℝ => ((U.size i:ℝ)/U.volume)*x)
  change _=∑ y ∈ U.lowerFace i,_
  apply Finset.sum_congr rfl
  intro y hy
  simp_rw [U.edgeWeight_add_zsmul,← U.liftAt_eq_add_zsmul i hy]
  rw [← Finset.mul_sum]
  simp only [grad,U.liftAt_succ]
  rw [Finset.sum_range_sub (fun t=>h (U.liftAt i y t)) (U.size i)]
  ring

end OrientedLines.Discrete.Box
