module

public import OrientedLines.Discrete.AdjointCutoff
public import OrientedLines.Discrete.AnisotropicPoincare
/-! # Weighted norms of the slab cutoff field

The inequalities (cutoff.norm) and (cutoff.variance) follow from the midpoint
identity, the weighted mean minimization, and the cell and slab Poincaré bounds.
-/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (U : Box d)

/-- Squared weighted edge norm for a positive diagonal form. -/
noncomputable def weightedEdgeSq (s : Fin d→ℝ) (F : Site d→Fin d→ℝ) : ℝ :=
  U.edgeInner F (mulHom (fun _ i=>s i) F)

theorem weightedEdgeSq_eq_sum (s : Fin d→ℝ) (F : Site d→Fin d→ℝ) :
    U.weightedEdgeSq s F=∑ i,s i*U.edgeMean (fun x i=>(F x i)^2) i := by
  unfold weightedEdgeSq edgeInner edgeMean
  rw [U.sum_edges (fun x i=>U.edgeWeight x i*F x i*mulHom (fun _ j=>s j) F x i),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [mulHom_apply]
  ring

theorem edgeMean_mono {F G : Site d→Fin d→ℝ} (i : Fin d)
    (h : ∀ x∈U.edgeSet i,F x i≤G x i) :
    U.edgeMean F i≤U.edgeMean G i := by
  unfold edgeMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun x hx=>mul_le_mul_of_nonneg_left (h x hx) (U.edgeWeight_pos x i).le

theorem edgeMean_const_mul (F : Site d→Fin d→ℝ) (c : ℝ) (i : Fin d) :
    U.edgeMean (fun x j=>c*F x j) i=c*U.edgeMean F i := by
  unfold edgeMean
  rw [←mul_div_assoc,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun x _=>by ring

theorem edgeMean_sq_midpoint_le (hsize : ∀ i,0<U.size i) (h : Site d→ℝ) (i : Fin d) :
    U.edgeMean (fun x j=>(edgeAvg h x j)^2) i≤U.inner h h := by
  have hm : U.edgeMean (fun x j=>(edgeAvg h x j)^2) i≤U.edgeMean (edgeAvg (fun x=>h x^2)) i := by
    apply U.edgeMean_mono
    intro x _
    unfold edgeAvg
    nlinarith [sq_nonneg (h x-h (x+unit i))]
  rw [U.edgeMean_edgeAvg_eq_inner hsize] at hm
  convert hm using 1
  unfold inner
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  change _*h x*h x=_*h x^2*1
  ring

theorem weightedEdgeSq_cutoff_le (hsize : ∀ i,0<U.size i)
    (s : Fin d→ℝ) (z χ : Site d→ℝ)
    (c B : ℝ) (hB : 0≤B)
    (hgrad : ∀ e∈U.edges,s e.2*(grad χ e.1 e.2)^2≤B) :
    U.weightedEdgeSq s (fun x i=>edgeAvg (fun y=>z y-c) x i*grad χ x i)≤
      d*B*U.inner (fun y=>z y-c) (fun y=>z y-c) := by
  rw [U.weightedEdgeSq_eq_sum]
  calc
    _ ≤ ∑ i : Fin d,B*U.inner (fun y=>z y-c) (fun y=>z y-c) := by
      apply Finset.sum_le_sum
      intro i _
      have hh : s i*U.edgeMean (fun x j=>(edgeAvg (fun y=>z y-c) x j*grad χ x j)^2) i≤
          B*U.edgeMean (fun x j=>(edgeAvg (fun y=>z y-c) x j)^2) i := by
        rw [←U.edgeMean_const_mul,←U.edgeMean_const_mul]
        apply U.edgeMean_mono
        intro x hx
        have he : (x,i)∈U.edges := U.mem_edges.mpr (U.mem_edgeSet_iff.mp hx)
        have h := mul_le_mul_of_nonneg_right (hgrad (x,i) he)
          (sq_nonneg (edgeAvg (fun y=>z y-c) x i))
        change s i*(edgeAvg (fun y=>z y-c) x i*grad χ x i)^2≤
          B*(edgeAvg (fun y=>z y-c) x i)^2
        calc
          _ = (s i*(grad χ x i)^2)*(edgeAvg (fun y=>z y-c) x i)^2 := by ring
          _ ≤ _ := h
      exact hh.trans (mul_le_mul_of_nonneg_left (U.edgeMean_sq_midpoint_le hsize _ i) hB)
    _ = _ := by simp; ring

theorem weightedEdgeSq_congr (s : Fin d→ℝ) {F G : Site d→Fin d→ℝ}
    (hFG : ∀ e∈U.edges,F e.1 e.2=G e.1 e.2) :
    U.weightedEdgeSq s F=U.weightedEdgeSq s G := by
  unfold weightedEdgeSq
  rw [U.edgeInner_congr_left hFG]
  apply U.edgeInner_congr_right
  intro e he
  rw [mulHom_apply,mulHom_apply,hFG e he]

theorem weightedEdgeSq_add_le (s : Fin d→ℝ) (hs : ∀ i,0≤s i) (F G : Site d→Fin d→ℝ) :
    U.weightedEdgeSq s (F+G)≤2*U.weightedEdgeSq s F+2*U.weightedEdgeSq s G := by
  simp only [U.weightedEdgeSq_eq_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ s i*(2*U.edgeMean (fun x j=>(F x j)^2) i+2*U.edgeMean (fun x j=>(G x j)^2) i) := by
      apply mul_le_mul_of_nonneg_left _ (hs i)
      rw [←U.edgeMean_const_mul,←U.edgeMean_const_mul,←U.edgeMean_add]
      apply U.edgeMean_mono
      intro x _
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (F x i-G x i)]
    _ = _ := by ring

theorem edgeMean_sq_sub_const_eq_variance (hsize : ∀ i,0<U.size i)
    (F : Site d→Fin d→ℝ) (i : Fin d) (c : ℝ) :
    U.edgeMean (fun x j=>(F x j-c)^2) i=
      U.edgeMean (fun x j=>(F x j-U.edgeMean F i)^2) i+(U.edgeMean F i-c)^2 := by
  have hvol : (U.volume:ℝ)≠0 := by exact_mod_cast (U.volume_pos_iff.mpr hsize).ne'
  let m := U.edgeMean F i
  have hm : ∑ x∈U.edgeSet i,U.edgeWeight x i*F x i=U.volume*m := by
    dsimp [m,edgeMean]
    field_simp
  have hdecomp (b : ℝ) : U.edgeMean (fun x j=>(F x j-b)^2) i=
      U.edgeMean (fun x j=>(F x j)^2) i-2*b*m+b^2 := by
    unfold edgeMean
    have he : (∑ x∈U.edgeSet i,U.edgeWeight x i*(F x i-b)^2)=
        (∑ x∈U.edgeSet i,U.edgeWeight x i*(F x i)^2)-
        2*b*(∑ x∈U.edgeSet i,U.edgeWeight x i*F x i)+b^2*(∑ x∈U.edgeSet i,U.edgeWeight x i) := by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _=>by ring
    rw [he,hm,U.sum_edgeWeight_edgeSet i hsize]
    field_simp
  change _=U.edgeMean (fun x j=>(F x j-m)^2) i+(m-c)^2
  rw [hdecomp c,hdecomp m]
  ring

/-- The weighted edge mean minimizes squared distance to constant fields. -/
theorem weightedEdgeSq_center_le (hsize : ∀ i,0<U.size i)
    (s : Fin d→ℝ) (hs : ∀ i,0≤s i) (F : Site d→Fin d→ℝ) (q : Fin d→ℝ) :
    U.weightedEdgeSq s (F-constField (U.edgeMean F))≤
      U.weightedEdgeSq s (F-constField q) := by
  rw [U.weightedEdgeSq_eq_sum,U.weightedEdgeSq_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hs i)
  have he := U.edgeMean_sq_sub_const_eq_variance hsize F i (q i)
  have h₁ : U.edgeMean (fun x j=>((F-constField q) x j)^2) i=
      U.edgeMean (fun x j=>(F x j-q i)^2) i := rfl
  have h₂ : U.edgeMean (fun x j=>((F-constField (U.edgeMean F)) x j)^2) i=
      U.edgeMean (fun x j=>(F x j-U.edgeMean F i)^2) i := rfl
  rw [h₁,h₂,he]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem weightedEdgeSq_const_le (hsize : ∀ i,0<U.size i)
    (s : Fin d→ℝ) (F : Site d→Fin d→ℝ)
    {B : ℝ} (hB : ∀ e∈U.edges,s e.2*(F e.1 e.2)^2≤B) :
    U.weightedEdgeSq s F≤d*B := by
  rw [U.weightedEdgeSq_eq_sum]
  calc
    _ ≤ ∑ i : Fin d,B := by
      apply Finset.sum_le_sum
      intro i _
      rw [←U.edgeMean_const_mul,←U.edgeMean_of_const hsize (F:=fun _ _=>B) i (fun _=>rfl)]
      apply U.edgeMean_mono
      intro x hx
      exact hB (x,i) (U.mem_edges.mpr (U.mem_edgeSet_iff.mp hx))
    _ = _ := by simp

theorem weightedEdgeSq_center_congr (s : Fin d→ℝ) {F G : Site d→Fin d→ℝ}
    (hFG : ∀ e∈U.edges,F e.1 e.2=G e.1 e.2) :
    U.weightedEdgeSq s (F-constField (U.edgeMean F))=
      U.weightedEdgeSq s (G-constField (U.edgeMean G)) := by
  apply U.weightedEdgeSq_congr
  intro e he
  simp only [Pi.sub_apply,constField,hFG e he,U.edgeMean_congr e.2 hFG]

theorem weightedEdgeSq_cutoff_center_le (hsize : ∀ i,0<U.size i)
    (s : Fin d→ℝ) (hs : ∀ i,0≤s i) (z χ : Site d→ℝ)
    (c : ℝ) {B D : ℝ} (hB : 0≤B) (hD0 : 0≤D)
    (hgrad : ∀ e∈U.edges,s e.2*(grad χ e.1 e.2)^2≤B)
    (hosc : ∀ e∈U.edges,s e.2*(grad χ e.1 e.2-U.edgeMean (grad χ) e.2)^2≤D) :
    let V := fun x i=>edgeAvg (fun y=>z y-c) x i*grad χ x i
    U.weightedEdgeSq s (V-constField (U.edgeMean V))≤
      2*d*B*U.inner (fun y=>z y-U.inner z 1) (fun y=>z y-U.inner z 1)+
        2*d*D*U.inner (fun y=>z y-c) (fun y=>z y-c) := by
  dsimp only
  let m := U.inner z 1
  let V := fun x i=>edgeAvg (fun y=>z y-c) x i*grad χ x i
  let F := fun x i=>edgeAvg (fun y=>z y-m) x i*grad χ x i
  let G := fun x i=>(m-c)*(grad χ x i-U.edgeMean (grad χ) i)
  let q := fun i=>(m-c)*U.edgeMean (grad χ) i
  change U.weightedEdgeSq s (V-constField (U.edgeMean V))≤_
  have he : V-constField q=F+G := by
    funext x i
    dsimp [V,F,G,q,constField,edgeAvg]
    ring
  have hf := U.weightedEdgeSq_cutoff_le hsize s z χ m B hB hgrad
  have hg : U.weightedEdgeSq s G≤d*(D*(m-c)^2) := by
    apply U.weightedEdgeSq_const_le hsize
    intro e he
    have hh := mul_le_mul_of_nonneg_right (hosc e he) (sq_nonneg (m-c))
    calc
      _ = (s e.2*(grad χ e.1 e.2-U.edgeMean (grad χ) e.2)^2)*(m-c)^2 := by dsimp [G]; ring
      _ ≤ _ := hh
  have hv := U.inner_sub_const_eq_variance hsize z c
  have hv' : (m-c)^2≤U.inner (fun y=>z y-c) (fun y=>z y-c) := by
    rw [hv]
    exact le_add_of_nonneg_left (U.inner_self_nonneg _)
  calc
    _ ≤ U.weightedEdgeSq s (V-constField q) := U.weightedEdgeSq_center_le hsize s hs V q
    _ = U.weightedEdgeSq s (F+G) := by rw [he]
    _ ≤ 2*U.weightedEdgeSq s F+2*U.weightedEdgeSq s G := U.weightedEdgeSq_add_le s hs F G
    _ ≤ 2*(d*B*U.inner (fun y=>z y-m) (fun y=>z y-m))+2*(d*(D*(m-c)^2)) := by gcongr
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hv' (show 0≤2*(d:ℝ)*D by positivity)
      dsimp [m] at h ⊢
      linarith

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Partition
open Finset
variable {d : ℕ} {U : Box d} (P : Partition U)

theorem weightedEdgeSq_eq_cells (s : Fin d→ℝ) (F : Site d→Fin d→ℝ) :
    U.weightedEdgeSq s F=∑ k : P.Index,P.cellFraction k*(P.cell k).weightedEdgeSq s F := by
  exact (P.sum_cells_edgeInner F (Box.mulHom (fun _ i=>s i) F)).symm

/-- The first inequality of (cutoff.norm), with the actual glued cutoff field. -/
theorem cutoffField_weightedEdgeSq_le (χ : P.Index→Site d→ℝ) (z : Site d→ℝ)
    (hχ : ∀ k,χ k∈(P.cell k).zeroBoundary) (s : Fin d→ℝ)
    {B : ℝ} (hB : 0≤B)
    (hgrad : ∀ k,∀ e∈(P.cell k).edges,s e.2*(grad (χ k) e.1 e.2)^2≤B) :
    U.weightedEdgeSq s (P.cutoffField χ z)≤
      d*B*∑ k : P.Index,P.cellFraction k*
        (P.cell k).inner (fun y=>z y-(P.cell k).inner z 1) (fun y=>z y-(P.cell k).inner z 1) := by
  rw [P.weightedEdgeSq_eq_cells]
  calc
    _ ≤ ∑ k : P.Index,P.cellFraction k*(d*B*
      (P.cell k).inner (fun y=>z y-(P.cell k).inner z 1) (fun y=>z y-(P.cell k).inner z 1)) := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [(P.cell k).weightedEdgeSq_congr s (G:=fun x i=>edgeAvg (fun y=>z y-(P.cell k).inner z 1) x i*grad (χ k) x i) (fun e he=>P.cutoffField_eq_of_mem_edges χ z hχ he)]
      exact (P.cell k).weightedEdgeSq_cutoff_le (P.cell_size_pos k) s z (χ k) _ B hB (hgrad k)
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _=>by ring

/-- The second inequality of (cutoff.norm). The local variance bounds can be
provided by the anisotropic Poincaré theorem. -/
theorem cutoffField_weightedEdgeSq_le_energy (χ : P.Index→Site d→ℝ) (z : Site d→ℝ)
    (hχ : ∀ k,χ k∈(P.cell k).zeroBoundary) (s : Fin d→ℝ)
    {B T : ℝ} (hB : 0≤B)
    (hgrad : ∀ k,∀ e∈(P.cell k).edges,s e.2*(grad (χ k) e.1 e.2)^2≤B)
    (hvar : ∀ k,(P.cell k).inner (fun y=>z y-(P.cell k).inner z 1) (fun y=>z y-(P.cell k).inner z 1)≤
      T*(P.cell k).edgeInner (grad z) (grad z)) :
    U.weightedEdgeSq s (P.cutoffField χ z)≤d*B*T*U.edgeInner (grad z) (grad z) := by
  refine (P.cutoffField_weightedEdgeSq_le χ z hχ s hB hgrad).trans ?_
  calc
    _ ≤ d*B*∑ k : P.Index,P.cellFraction k*(T*(P.cell k).edgeInner (grad z) (grad z)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (hvar k)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by
      rw [← P.sum_cells_edgeInner (grad z) (grad z),Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _=>by unfold cellFraction; ring

/-- The fine-cell variance estimate within a slab. Summing the vertex
variances relative to the slab mean gives its full vertex variance. -/
theorem cutoffField_weightedEdgeSq_center_le_slab
    (S : Partition U) (χ : S.Index→Site d→ℝ) (z : Site d→ℝ)
    (hχ : ∀ k,χ k∈(S.cell k).zeroBoundary) (k : S.Index)
    (Q : Partition (S.cell k)) (s : Fin d→ℝ) (hs : ∀ i,0≤s i)
    {B D : ℝ} (hB : 0≤B) (hD : 0≤D)
    (hgrad : ∀ e∈(S.cell k).edges,s e.2*(grad (χ k) e.1 e.2)^2≤B)
    (hosc : ∀ j,∀ e∈(Q.cell j).edges,
      s e.2*(grad (χ k) e.1 e.2-(Q.cell j).edgeMean (grad (χ k)) e.2)^2≤D) :
    (∑ j : Q.Index,Q.cellFraction j*(Q.cell j).weightedEdgeSq s
      (S.cutoffField χ z-constField ((Q.cell j).edgeMean (S.cutoffField χ z))))≤
      2*d*B*(∑ j : Q.Index,Q.cellFraction j*(Q.cell j).inner
        (fun y=>z y-(Q.cell j).inner z 1) (fun y=>z y-(Q.cell j).inner z 1))+
      2*d*D*(S.cell k).inner (fun y=>z y-(S.cell k).inner z 1) (fun y=>z y-(S.cell k).inner z 1) := by
  let F := fun x i=>edgeAvg (fun y=>z y-(S.cell k).inner z 1) x i*grad (χ k) x i
  calc
    _ ≤ ∑ j : Q.Index,Q.cellFraction j*(2*d*B*(Q.cell j).inner
        (fun y=>z y-(Q.cell j).inner z 1) (fun y=>z y-(Q.cell j).inner z 1)+
      2*d*D*(Q.cell j).inner (fun y=>z y-(S.cell k).inner z 1) (fun y=>z y-(S.cell k).inner z 1)) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have he : ∀ e∈(Q.cell j).edges,S.cutoffField χ z e.1 e.2=F e.1 e.2 :=
        fun e he=>S.cutoffField_eq_of_mem_edges χ z hχ (Q.cell_edges_subset j he)
      rw [(Q.cell j).weightedEdgeSq_center_congr s he]
      exact (Q.cell j).weightedEdgeSq_cutoff_center_le (Q.cell_size_pos j) s hs z (χ k) _
        hB hD (fun e he=>hgrad e (Q.cell_edges_subset j he)) (hosc j)
    _ = _ := by
      rw [← Q.sum_cells_inner (fun y=>z y-(S.cell k).inner z 1) (fun y=>z y-(S.cell k).inner z 1),
        Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change _=2*d*B*(Q.cellFraction j*_)+2*d*D*(Q.cellFraction j*_)
      ring

/-- The slab and fine cells may have distinct Poincaré constants. This is
the second inequality of (cutoff.variance) on one slab. -/
theorem cutoffField_weightedEdgeSq_center_le_energy
    (S : Partition U) (χ : S.Index→Site d→ℝ) (z : Site d→ℝ)
    (hχ : ∀ k,χ k∈(S.cell k).zeroBoundary) (k : S.Index)
    (Q : Partition (S.cell k)) (s : Fin d→ℝ) (hs : ∀ i,0≤s i)
    {B D T₁ T₂ : ℝ} (hB : 0≤B) (hD : 0≤D)
    (hgrad : ∀ e∈(S.cell k).edges,s e.2*(grad (χ k) e.1 e.2)^2≤B)
    (hosc : ∀ j,∀ e∈(Q.cell j).edges,
      s e.2*(grad (χ k) e.1 e.2-(Q.cell j).edgeMean (grad (χ k)) e.2)^2≤D)
    (hvar₁ : ∀ j,(Q.cell j).inner (fun y=>z y-(Q.cell j).inner z 1) (fun y=>z y-(Q.cell j).inner z 1)≤
      T₁*(Q.cell j).edgeInner (grad z) (grad z))
    (hvar₂ : (S.cell k).inner (fun y=>z y-(S.cell k).inner z 1) (fun y=>z y-(S.cell k).inner z 1)≤
      T₂*(S.cell k).edgeInner (grad z) (grad z)) :
    (∑ j : Q.Index,Q.cellFraction j*(Q.cell j).weightedEdgeSq s
      (S.cutoffField χ z-constField ((Q.cell j).edgeMean (S.cutoffField χ z))))≤
        (2*d*B*T₁+2*d*D*T₂)*(S.cell k).edgeInner (grad z) (grad z) := by
  refine (cutoffField_weightedEdgeSq_center_le_slab S χ z hχ k Q s hs hB hD hgrad hosc).trans ?_
  have hsum : (∑ j : Q.Index,Q.cellFraction j*(Q.cell j).inner
        (fun y=>z y-(Q.cell j).inner z 1) (fun y=>z y-(Q.cell j).inner z 1))≤
      T₁*(S.cell k).edgeInner (grad z) (grad z) := by
    calc
      _ ≤ ∑ j : Q.Index,Q.cellFraction j*(T₁*(Q.cell j).edgeInner (grad z) (grad z)) :=
        Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hvar₁ j)
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = _ := by
        rw [←Q.sum_cells_edgeInner (grad z) (grad z),Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _=>by unfold cellFraction; ring
  calc
    _ ≤ 2*d*B*(T₁*(S.cell k).edgeInner (grad z) (grad z))+
        2*d*D*(T₂*(S.cell k).edgeInner (grad z) (grad z)) :=
      add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity))
        (mul_le_mul_of_nonneg_left hvar₂ (by positivity))
    _ = _ := by ring

end OrientedLines.Discrete.Partition