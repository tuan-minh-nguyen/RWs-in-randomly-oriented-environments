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

namespace OrientedLines.Discrete
open Finset

private theorem sq_weighted_sum_le {ι : Type*} (S : Finset ι) (w f : ι→ℝ)
    (hw : ∀ x∈S,0≤w x) :
    (∑ x∈S,w x*f x)^2≤(∑ x∈S,w x)*(∑ x∈S,w x*(f x)^2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S hw
  · exact fun x hx=>mul_nonneg (hw x hx) (sq_nonneg _)
  · intro x _
    ring_nf
    rfl

namespace Box
variable {d : ℕ} (U : Box d)

theorem faceMean_sub_bottom_sq_le (hsize : ∀ j,0<U.size j) (h : Site d→ℝ)
    (i : Fin d) {t : ℕ} (ht : t≤U.size i) :
    (U.faceMean h i t-U.faceMean h i 0)^2≤(U.size i:ℝ)^2*U.edgeInner (grad h) (grad h) := by
  have hV : 0<(U.volume:ℝ) := by exact_mod_cast U.volume_pos_iff.mpr hsize
  have hn : 0<(U.size i:ℝ) := by exact_mod_cast hsize i
  let n : ℝ := U.size i
  let V : ℝ := U.volume
  let w := fun y => U.edgeWeight y i
  let f := fun y => h (U.liftAt i y t)-h (U.liftAt i y 0)
  let E := ∑ x∈U.edgeSet i,U.edgeWeight x i*(grad h x i)^2
  have hsum : (∑ y∈U.lowerFace i,w y)=V/n := by
    apply (eq_div_iff hn.ne').mpr
    simpa [n,V,w,mul_comm] using U.sum_faceWeight_eq hsize i
  have hcs := sq_weighted_sum_le (U.lowerFace i) w f (fun y _=>(U.edgeWeight_pos y i).le)
  rw [hsum] at hcs
  have hE : ∑ y∈U.lowerFace i,w y*(f y)^2≤n*E := by
    have hline (y : Site d) (hy : y∈U.lowerFace i) :
        (f y)^2≤n*∑ k∈range (U.size i),(grad h (U.liftAt i y k) i)^2 := by
      have hh := sq_le_mul_sum_sq (f:=fun k=>h (U.liftAt i y k)-h (U.liftAt i y 0))
        (sub_self _) ht
      have he (k : ℕ) : (h (U.liftAt i y (k+1))-h (U.liftAt i y 0))-
          (h (U.liftAt i y k)-h (U.liftAt i y 0))=grad h (U.liftAt i y k) i := by
        rw [grad,U.liftAt_succ]; ring
      simp_rw [he] at hh
      exact hh
    calc
      _ ≤ ∑ y∈U.lowerFace i,w y*(n*∑ k∈range (U.size i),(grad h (U.liftAt i y k) i)^2) :=
        Finset.sum_le_sum fun y hy=>mul_le_mul_of_nonneg_left (hline y hy) (U.edgeWeight_pos y i).le
      _ = n*E := by
        dsimp [E]
        rw [U.sum_edgeSet_line i,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y hy
        have hy' : y∈U.lowerFace i := hy
        simp_rw [U.edgeWeight_add_zsmul,← U.liftAt_eq_add_zsmul i hy',← Finset.mul_sum]
        ring
  have hcs' := hcs.trans (mul_le_mul_of_nonneg_left hE (div_nonneg hV.le hn.le))
  have hcancel : V/n*(n*E)=V*E := by field_simp [show n≠0 from hn.ne',show V≠0 from hV.ne']
  rw [hcancel] at hcs'
  have hface : U.faceMean h i t-U.faceMean h i 0=n/V*∑ y∈U.lowerFace i,w y*f y := by
    simp only [faceMean,← mul_sub,← Finset.sum_sub_distrib,n,V,w,f]
  rw [hface,mul_pow]
  have hdir : E/V≤U.edgeInner (grad h) (grad h) := by
    unfold edgeInner
    apply div_le_div_of_nonneg_right _ hV.le
    dsimp [E]
    rw [U.sum_edges (fun x j=>U.edgeWeight x j*grad h x j*grad h x j)]
    have hl (j : Fin d) : 0≤∑ x∈U.edgeSet j,U.edgeWeight x j*grad h x j*grad h x j := by
      apply Finset.sum_nonneg; intro x _
      rw [show U.edgeWeight x j*grad h x j*grad h x j=U.edgeWeight x j*(grad h x j)^2 by ring]
      exact mul_nonneg (U.edgeWeight_pos x j).le (sq_nonneg _)
    calc
      _ = ∑ x∈U.edgeSet i,U.edgeWeight x i*grad h x i*grad h x i :=
        Finset.sum_congr rfl fun x _=>by ring
      _ ≤ _ := Finset.single_le_sum (fun j _=>hl j) (Finset.mem_univ i)
  calc
    _ ≤ (n/V)^2*(V*E) := mul_le_mul_of_nonneg_left hcs' (sq_nonneg _)
    _ = n^2*(E/V) := by field_simp [show n≠0 from hn.ne',show V≠0 from hV.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hdir (sq_nonneg _)

end Box
end OrientedLines.Discrete

namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (U : Box d)

/-- The vertex mean is the mean of the adjacent section averages. -/
theorem inner_one_eq_faceMean_sum (hsize : ∀ j,0<U.size j) (h : Site d→ℝ) (i : Fin d) :
    U.inner h 1=(∑ t∈range (U.size i),(U.faceMean h i t+U.faceMean h i (t+1))/2)/(U.size i:ℝ) := by
  rw [← U.edgeMean_edgeAvg_eq_inner hsize h i]
  unfold edgeMean faceMean
  rw [U.sum_edgeSet_line i]
  have hn : (U.size i:ℝ)≠0 := by exact_mod_cast (hsize i).ne'
  have hv : (U.volume:ℝ)≠0 := by exact_mod_cast (U.volume_pos_iff.mpr hsize).ne'
  simp_rw [U.edgeWeight_add_zsmul,← Finset.mul_sum]
  have he : (∑ y∈U.base i,U.edgeWeight y i*∑ t∈range (U.size i),edgeAvg h (y+(t:ℤ) • unit i) i)=
    ∑ t∈range (U.size i),∑ y∈U.lowerFace i,U.edgeWeight y i*(h (U.liftAt i y t)+h (U.liftAt i y (t+1)))/2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    change (∑ y∈U.lowerFace i,_)=_
    apply Finset.sum_congr rfl
    intro y hy
    unfold edgeAvg
    rw [← U.liftAt_eq_add_zsmul i hy t,U.liftAt_succ]
    ring
  rw [he]
  have he' : ∀ t : ℕ, ((U.size i:ℝ)/U.volume*(∑ y∈U.lowerFace i,U.edgeWeight y i*h (U.liftAt i y t))+
      (U.size i:ℝ)/U.volume*(∑ y∈U.lowerFace i,U.edgeWeight y i*h (U.liftAt i y (t+1))))/2 =
      (U.size i:ℝ)/U.volume*∑ y∈U.lowerFace i,U.edgeWeight y i*(h (U.liftAt i y t)+h (U.liftAt i y (t+1)))/2 := by
    intro t
    rw [← mul_add,← Finset.sum_add_distrib]
    have hs : (∑ y∈U.lowerFace i,(U.edgeWeight y i*h (U.liftAt i y t)+U.edgeWeight y i*h (U.liftAt i y (t+1))))=
        ∑ y∈U.lowerFace i,U.edgeWeight y i*(h (U.liftAt i y t)+h (U.liftAt i y (t+1))) :=
      Finset.sum_congr rfl fun y _=>by ring
    rw [hs]
    rw [← Finset.sum_div]
    ring
  simp_rw [he',← Finset.mul_sum]
  field_simp [hn,hv]

/-- The face-mean oscillation term in (face.means). -/
theorem inner_one_sub_faceMean_sq_le (hsize : ∀ j,0<U.size j) (h : Site d→ℝ) (i : Fin d) :
    (U.inner h 1-U.faceMean h i 0)^2≤(U.size i:ℝ)^2*U.edgeInner (grad h) (grad h) := by
  let n : ℝ := U.size i
  let f := fun t=>U.faceMean h i t-U.faceMean h i 0
  have hn : 0<n := by dsimp [n]; exact_mod_cast hsize i
  have he : U.inner h 1-U.faceMean h i 0=(∑ t∈range (U.size i),(f t+f (t+1))/2)/n := by
    rw [U.inner_one_eq_faceMean_sum hsize h i]
    have he' : ∑ t∈range (U.size i),(f t+f (t+1))/2 =
      (∑ t∈range (U.size i),(U.faceMean h i t+U.faceMean h i (t+1))/2)-n*U.faceMean h i 0 := by
      have ht : n*U.faceMean h i 0=∑ _t∈range (U.size i),U.faceMean h i 0 := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rw [ht,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _=>by dsimp [f]; ring
    rw [he']
    change _/n - _ = _/n
    field_simp [hn.ne']
  rw [he,div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  have hcs := sq_sum_le_card_mul_sum_sq (s:=range (U.size i)) (f:=fun t=>(f t+f (t+1))/2)
  rw [Finset.card_range] at hcs
  calc
    _ ≤ n*∑ t∈range (U.size i),((f t+f (t+1))/2)^2 := hcs
    _ ≤ n*∑ t∈range (U.size i),n^2*U.edgeInner (grad h) (grad h) := by
      apply mul_le_mul_of_nonneg_left _ hn.le
      apply Finset.sum_le_sum
      intro t ht
      have h₁ := U.faceMean_sub_bottom_sq_le hsize h i (Nat.le_of_lt (mem_range.mp ht))
      have h₂ := U.faceMean_sub_bottom_sq_le hsize h i (Nat.succ_le_of_lt (mem_range.mp ht))
      change (f t)^2≤_ at h₁
      change (f (t+1))^2≤_ at h₂
      nlinarith [sq_nonneg (f t-f (t+1))]
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (B C : Box d)

/-- The two cells on either side of a common face have the same mean there. -/
theorem faceMean_top_eq_bottom_of_adjacent (i : Fin d)
    (hcorner : C.corner=B.corner+(B.size i:ℤ) • unit i)
    (hsize : C.size=B.size) (h : Site d→ℝ) :
    B.faceMean h i (B.size i)=C.faceMean h i 0 := by
  have hV : C.volume=B.volume := by unfold volume; rw [hsize]
  unfold faceMean
  rw [hV,hsize]
  congr 1
  let v := (B.size i:ℤ) • unit i
  have hv (j : Fin d) (hj : j≠i) : v j=0 := by simp [v,unit_of_ne hj]
  have hvi : v i=B.size i := by simp [v]
  have hmem (y : Site d) : y∈B.lowerFace i ↔ y+v∈C.lowerFace i := by
    simp only [lowerFace,Finset.mem_filter,mem_vertices,hcorner,hsize,Pi.add_apply]
    have h0 : (∀ j,B.corner j≤y j ∧ y j≤B.corner j+B.size j) ↔
        ∀ j,B.corner j+v j≤y j+v j ∧ y j+v j≤B.corner j+v j+B.size j := by
      constructor <;> intro ha j <;> have hh:=ha j <;> omega
    rw [h0]
    change ((_ : Prop) ∧ y i=B.corner i) ↔ ((_ : Prop) ∧ y i+v i=B.corner i+v i)
    constructor
    · intro hy; exact ⟨hy.1,by omega⟩
    · intro hy; exact ⟨hy.1,by omega⟩
  refine Finset.sum_nbij' (fun y=>y+v) (fun y=>y-v) (fun y hy=>(hmem y).mp hy) ?_ ?_ ?_ ?_
  · intro y hy
    apply (hmem (y-v)).mpr
    rwa [sub_add_cancel]
  · intro y _; exact add_sub_cancel_right y v
  · intro y _; exact sub_add_cancel y v
  · intro y hy
    have hy' := (hmem y).mp hy
    have hw : B.edgeWeight y i=C.edgeWeight (y+v) i := by
      unfold edgeWeight
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j≠i := by simpa using hj
      unfold faceWeight
      rw [hcorner,hsize]
      simp [Pi.add_apply,unit_of_ne hji,hv j hji]
    rw [hw,B.liftAt_eq_add_zsmul i hy,C.liftAt_eq_add_zsmul i hy' 0]
    simp [v]

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Partition
open Finset
variable {d : ℕ} {U : Box d} (P : Partition U)

/-- The cells on a line, with the i-th component of the cell index replaced. -/
def along (k : P.Index) (i : Fin d) (t : Fin (P.grid i).m) : P.Index :=
  fun j=>if h : j=i then h.symm ▸ t else k j

private theorem along_self (k : P.Index) (i : Fin d) (t : Fin (P.grid i).m) :
    P.along k i t i=t := by simp [along]

private theorem along_of_ne (k : P.Index) (i j : Fin d) (t : Fin (P.grid i).m) (hj : j≠i) :
    P.along k i t j=k j := by simp [along,hj]

private theorem along_cell_corner_succ (k : P.Index) (i : Fin d) (t : ℕ)
    (ht : t+1<(P.grid i).m) :
    (P.cell (P.along k i ⟨t+1,ht⟩)).corner=
      (P.cell (P.along k i ⟨t,by omega⟩)).corner+
        ((P.cell (P.along k i ⟨t,by omega⟩)).size i:ℤ) • unit i := by
  funext j
  by_cases hj : j=i
  · subst j
    have h := P.cell_top (P.along k i ⟨t,by omega⟩) i
    rw [P.cell_corner] 
    simp only [P.along_self,Fin.val_mk,Pi.add_apply,Pi.smul_apply,unit_self,smul_eq_mul,mul_one] at h ⊢
    exact h.symm
  · simp only [Pi.add_apply,Pi.smul_apply,unit_of_ne hj,smul_eq_mul,mul_zero,add_zero]
    rw [P.cell_corner,P.cell_corner]
    simp only [P.along_of_ne k i j _ hj]

/-- The difference of consecutive left-face means along a partition line. -/
theorem faceMean_along_succ {a : ℕ} (hsize : ∀ k j,(P.cell k).size j=a)
    (h : Site d→ℝ) (i : Fin d) (k : P.Index) (t : ℕ) (ht : t+1<(P.grid i).m) :
    (P.cell (P.along k i ⟨t+1,ht⟩)).faceMean h i 0-
      (P.cell (P.along k i ⟨t,by omega⟩)).faceMean h i 0=
      (a:ℝ)*(P.cell (P.along k i ⟨t,by omega⟩)).edgeMean (grad h) i := by
  let B := P.cell (P.along k i ⟨t,by omega⟩)
  let C := P.cell (P.along k i ⟨t+1,ht⟩)
  have hs : C.size=B.size := by funext j; simp [B,C,hsize]
  have hc : C.corner=B.corner+(B.size i:ℤ) • unit i :=
    P.along_cell_corner_succ k i t ht
  change C.faceMean h i 0-B.faceMean h i 0=(a:ℝ)*B.edgeMean (grad h) i
  rw [← B.faceMean_top_eq_bottom_of_adjacent C i hc hs,B.faceMean_top_sub_bottom]
  rw [show B.size i=a from hsize _ _]

end OrientedLines.Discrete.Partition

namespace OrientedLines.Discrete.Partition
open Finset
variable {d : ℕ} {U : Box d} (P : Partition U)

/-- A squared face-mean difference along one line of equal cubes is bounded
by the squared length times the mean of the squared mean gradients. -/
theorem faceMean_along_sub_sq_le {a : ℕ} (hsize : ∀ k j,(P.cell k).size j=a)
    (h : Site d→ℝ) (i : Fin d) (k : P.Index) (s t : Fin (P.grid i).m) :
    ((P.cell (P.along k i s)).faceMean h i 0-
      (P.cell (P.along k i t)).faceMean h i 0)^2≤
      4*(a:ℝ)^2*((P.grid i).m:ℝ)*
        ∑ l : Fin (P.grid i).m,((P.cell (P.along k i l)).edgeMean (grad h) i)^2 := by
  let N := (P.grid i).m
  let F := fun l : ℕ => if hl : l<N then (P.cell (P.along k i ⟨l,hl⟩)).faceMean h i 0 else 0
  let G := fun l : ℕ => if hl : l<N then (P.cell (P.along k i ⟨l,hl⟩)).edgeMean (grad h) i else 0
  have hn : 0<N := P.pos i
  have hstep (l : ℕ) (hl : l+1<N) : F (l+1)-F l=(a:ℝ)*G l := by
    simp only [F,G,dif_pos hl,dif_pos (show l<N by omega)]
    exact P.faceMean_along_succ hsize h i k l hl
  have hsum : (∑ l∈range N,(G l)^2)=
      ∑ l : Fin N,((P.cell (P.along k i l)).edgeMean (grad h) i)^2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun l : ℕ=>(G l)^2) N]
    exact Finset.sum_congr rfl fun l _=>by simp [G,l.isLt]
  have hbound (j : Fin N) : (F j-F 0)^2≤(a:ℝ)^2*(N:ℝ)*
      ∑ l : Fin N,((P.cell (P.along k i l)).edgeMean (grad h) i)^2 := by
    have hb := sq_le_mul_sum_sq (f:=fun l=>F l-F 0) (sub_self _) (show (j:ℕ)≤N-1 by omega)
    have he : (∑ l∈range (N-1),((F (l+1)-F 0)-(F l-F 0))^2)=
        (a:ℝ)^2*∑ l∈range (N-1),(G l)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      have hh : l+1<N := by have := mem_range.mp hl; omega
      rw [show (F (l+1)-F 0)-(F l-F 0)=F (l+1)-F l by ring,hstep l hh,mul_pow]
    rw [he] at hb
    have hm : (∑ l∈range (N-1),(G l)^2)≤∑ l∈range N,(G l)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) (fun _ _ _=>sq_nonneg _)
    rw [hsum] at hm
    have hc : ((N-1:ℕ):ℝ)≤N := by exact_mod_cast Nat.sub_le N 1
    calc
      _ ≤ _ := hb
      _ ≤ (N:ℝ)*((a:ℝ)^2*∑ l : Fin N,((P.cell (P.along k i l)).edgeMean (grad h) i)^2) := by
        gcongr
      _ = _ := by ring
  have hs := hbound s
  have ht := hbound t
  have hst : (F s-F t)^2≤4*(a:ℝ)^2*(N:ℝ)*
        ∑ l : Fin N,((P.cell (P.along k i l)).edgeMean (grad h) i)^2 := by
    nlinarith only [hs,ht,sq_nonneg (F s+F t-2*F 0)]
  have hsN : s.val<N := s.isLt
  have htN : t.val<N := t.isLt
  have hFs : F s=(P.cell (P.along k i s)).faceMean h i 0 := by dsimp [F]; rw [if_pos hsN]
  have hFt : F t=(P.cell (P.along k i t)).faceMean h i 0 := by dsimp [F]; rw [if_pos htN]
  rw [hFs,hFt] at hst
  exact hst

end OrientedLines.Discrete.Partition
