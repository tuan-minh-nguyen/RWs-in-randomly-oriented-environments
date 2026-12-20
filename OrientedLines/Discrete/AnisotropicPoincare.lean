module

public import OrientedLines.Discrete.AdjointContraction
public import OrientedLines.Discrete.MeanZeroPoincare

/-! # Anisotropic Poincaré inequality

The product structure of an aligned partition controls the variance of
cube means by the squared mean gradients. Together with the local
adjoint bound and the weighted Poincaré inequality within the cubes,
we obtain (anpoin) of Proposition 4.1.
-/

@[expose] public section

namespace OrientedLines.Discrete.Partition
open Finset
variable {d : ℕ} {U : Box d} (P : Partition U)

private theorem along_self' (k : P.Index) (i : Fin d) (t : Fin (P.grid i).m) :
    P.along k i t i=t := by simp [along]
private theorem along_of_ne' (k : P.Index) (i j : Fin d) (t : Fin (P.grid i).m) (hj : j≠i) :
    P.along k i t j=k j := by simp [along,hj]

private theorem along_along (k : P.Index) (i : Fin d) (t : Fin (P.grid i).m) :
    P.along (P.along k i t) i (k i)=k := by
  funext j
  by_cases hj : j=i
  · subst j; simp only [P.along_self']
  · simp only [P.along_of_ne' _ _ _ _ hj]

private theorem sum_along (i : Fin d) (f : P.Index→ℝ) :
    ∑ k : P.Index,∑ t : Fin (P.grid i).m,f (P.along k i t)=
      ((P.grid i).m:ℝ)*∑ k : P.Index,f k := by
  classical
  let e : P.Index × Fin (P.grid i).m → P.Index × Fin (P.grid i).m :=
    fun p=>(P.along p.1 i p.2,p.1 i)
  have he : Function.Involutive e := by
    intro p
    apply Prod.ext
    · exact P.along_along p.1 i p.2
    · exact P.along_self' p.1 i p.2
  have hp : (∑ p : P.Index × Fin (P.grid i).m,f (e p).1)=
      ∑ p : P.Index × Fin (P.grid i).m,f p.1 :=
    Fintype.sum_equiv ⟨e,e,he,he⟩ _ _ (fun _=>rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hp
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at hp
  exact hp

private def mixIndex (n : ℕ) (x y : P.Index) : P.Index :=
  fun j=>if j.val<n then y j else x j

private theorem mixIndex_invol (n : ℕ) (x y : P.Index) :
    P.mixIndex n (P.mixIndex n x y) (P.mixIndex n y x)=x := by
  funext j
  unfold mixIndex
  split <;> simp_all

private theorem sum_mixIndex (n : ℕ) (f : P.Index→ℝ) :
    ∑ x : P.Index,∑ y : P.Index,f (P.mixIndex n x y)=
      (Fintype.card P.Index:ℝ)*∑ x : P.Index,f x := by
  classical
  let e : P.Index × P.Index → P.Index × P.Index :=
    fun p=>(P.mixIndex n p.1 p.2,P.mixIndex n p.2 p.1)
  have he : Function.Involutive e := fun p=>Prod.ext
    (P.mixIndex_invol n p.1 p.2) (P.mixIndex_invol n p.2 p.1)
  have hp : (∑ p : P.Index × P.Index,f (e p).1)=∑ p : P.Index × P.Index,f p.1 :=
    Fintype.sum_equiv ⟨e,e,he,he⟩ _ _ (fun _=>rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hp
  simp only [e,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hp
  exact hp

private theorem mixIndex_succ (i : Fin d) (x y : P.Index) :
    P.mixIndex (i.val+1) x y=P.along (P.mixIndex i.val x y) i (y i) := by
  funext j
  by_cases hj : j=i
  · subst j
    rw [P.along_self']
    simp [mixIndex]
  · rw [P.along_of_ne' _ _ _ _ hj]
    have hv : j.val≠i.val := fun hh=>hj (Fin.ext hh)
    unfold mixIndex
    by_cases h : j.val < i.val
    · simp [h,show j.val < i.val+1 by omega]
    · simp [h,show ¬ (j.val < i.val+1) by omega]

private theorem along_self_index (k : P.Index) (i : Fin d) : P.along k i (k i)=k := by
  funext j
  by_cases hj : j=i
  · subst j; exact P.along_self' k i (k i)
  · exact P.along_of_ne' k i j (k i) hj

/-- Oscillation of cell averages on a single partition line. -/
private theorem cellMean_sub_sq_le {a : ℕ} (hsize : ∀ k j,(P.cell k).size j=a)
    (h : Site d→ℝ) (i : Fin d) (k : P.Index) (t : Fin (P.grid i).m) :
    ((P.cell k).inner h 1-(P.cell (P.along k i t)).inner h 1)^2≤
      3*(a:ℝ)^2*((P.cell k).edgeInner (grad h) (grad h)+(P.cell (P.along k i t)).edgeInner (grad h) (grad h))+
      12*(a:ℝ)^2*((P.grid i).m:ℝ)*
        ∑ l : Fin (P.grid i).m,((P.cell (P.along k i l)).edgeMean (grad h) i)^2 := by
  have h₁ := (P.cell k).inner_one_sub_faceMean_sq_le (P.cell_size_pos k) h i
  have h₂ := (P.cell (P.along k i t)).inner_one_sub_faceMean_sq_le (P.cell_size_pos _) h i
  have h₃ := P.faceMean_along_sub_sq_le hsize h i k (k i) t
  rw [P.along_self_index] at h₃
  rw [hsize] at h₁ h₂
  let A := (P.cell k).inner h 1-(P.cell k).faceMean h i 0
  let B := (P.cell k).faceMean h i 0-(P.cell (P.along k i t)).faceMean h i 0
  let C := (P.cell (P.along k i t)).faceMean h i 0-(P.cell (P.along k i t)).inner h 1
  have he : (P.cell k).inner h 1-(P.cell (P.along k i t)).inner h 1=A+B+C := by dsimp [A,B,C]; ring
  rw [he]
  change A^2≤_ at h₁
  change B^2≤_ at h₃
  have h₂' : C^2≤(a:ℝ)^2*(P.cell (P.along k i t)).edgeInner (grad h) (grad h) := by
    dsimp [C]
    rw [← neg_sub,neg_sq]
    exact h₂
  nlinarith only [h₁,h₃,h₂',sq_nonneg (A-B),sq_nonneg (A-C),sq_nonneg (B-C)]

end OrientedLines.Discrete.Partition

namespace OrientedLines.Discrete.Partition
open Finset
variable {d : ℕ} {U : Box d} (P : Partition U)

private theorem pair_sq_cellMean_le {a : ℕ} (hsize : ∀ k j,(P.cell k).size j=a)
    (h : Site d→ℝ) (x y : P.Index) :
    ((P.cell x).inner h 1-(P.cell y).inner h 1)^2≤
      (d:ℝ)*∑ i : Fin d,
        (3*(a:ℝ)^2*((P.cell (P.mixIndex i.val x y)).edgeInner (grad h) (grad h)+
            (P.cell (P.mixIndex (i.val+1) x y)).edgeInner (grad h) (grad h))+
         12*(a:ℝ)^2*((P.grid i).m:ℝ)*
           ∑ l : Fin (P.grid i).m,((P.cell (P.along (P.mixIndex i.val x y) i l)).edgeMean (grad h) i)^2) := by
  let f := fun n : ℕ=>(P.cell (P.mixIndex n x y)).inner h 1
  have h0 : P.mixIndex 0 x y=x := by funext j; simp [mixIndex]
  have hd : P.mixIndex d x y=y := by funext j; simp [mixIndex,j.isLt]
  have ht : (∑ n∈range d,(f n-f (n+1)))=(P.cell x).inner h 1-(P.cell y).inner h 1 := by
    rw [Finset.sum_range_sub']
    dsimp [f]
    rw [h0,hd]
  have hc := sq_sum_le_card_mul_sum_sq (s:=range d) (f:=fun n=>f n-f (n+1))
  rw [ht,Finset.card_range,← Fin.sum_univ_eq_sum_range] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _=>?_) (Nat.cast_nonneg _))
  dsimp [f]
  rw [P.mixIndex_succ i x y]
  exact P.cellMean_sub_sq_le hsize h i (P.mixIndex i.val x y) (y i)

/-- Summing the oscillation bound over two independent cells.
Only the average of the squared mean gradient appears at the macroscopic scale. -/
theorem sum_pair_sq_cellMean_le {a : ℕ} (hsize : ∀ k j,(P.cell k).size j=a)
    (h : Site d→ℝ) :
    (∑ x : P.Index,∑ y : P.Index,((P.cell x).inner h 1-(P.cell y).inner h 1)^2)≤
      (d:ℝ)*(Fintype.card P.Index:ℝ)*
        (6*(d:ℝ)*(a:ℝ)^2*(∑ k : P.Index,(P.cell k).edgeInner (grad h) (grad h))+
          12*(a:ℝ)^2*∑ i : Fin d,((P.grid i).m:ℝ)^2*
            ∑ k : P.Index,((P.cell k).edgeMean (grad h) i)^2) := by
  let E := fun k=>(P.cell k).edgeInner (grad h) (grad h)
  let G := fun (i : Fin d) k=>((P.cell k).edgeMean (grad h) i)^2
  let M : ℝ := Fintype.card P.Index
  let f (i : Fin d) (x y : P.Index) :=
    3*(a:ℝ)^2*(E (P.mixIndex i.val x y)+E (P.mixIndex (i.val+1) x y))+
      12*(a:ℝ)^2*((P.grid i).m:ℝ)*∑ l : Fin (P.grid i).m,G i (P.along (P.mixIndex i.val x y) i l)
  have hb : (∑ x : P.Index,∑ y : P.Index,((P.cell x).inner h 1-(P.cell y).inner h 1)^2)≤
      (d:ℝ)*∑ i : Fin d,∑ x : P.Index,∑ y : P.Index,f i x y := by
    calc
      _ ≤ ∑ x : P.Index,∑ y : P.Index,(d:ℝ)*∑ i : Fin d,f i x y :=
        Finset.sum_le_sum fun x _=>Finset.sum_le_sum fun y _=>P.pair_sq_cellMean_le hsize h x y
      _ = _ := by
        simp_rw [← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_comm (s:= (univ : Finset P.Index)) (t:= (univ : Finset (Fin d)))]
  have hf (i : Fin d) : ∑ x : P.Index,∑ y : P.Index,f i x y =
      6*(a:ℝ)^2*M*(∑ k : P.Index,E k)+
        12*(a:ℝ)^2*((P.grid i).m:ℝ)^2*M*∑ k : P.Index,G i k := by
    dsimp only [f]
    simp_rw [mul_add,Finset.sum_add_distrib,← Finset.mul_sum,P.sum_mixIndex]
    rw [P.sum_mixIndex i.val (fun k=>∑ l : Fin (P.grid i).m,G i (P.along k i l)),P.sum_along i (G i)]
    dsimp [M]
    ring
  rw [Finset.sum_congr rfl fun i _=>hf i] at hb
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  have hsum : (∑ i : Fin d,12*(a:ℝ)^2*((P.grid i).m:ℝ)^2*M*∑ k : P.Index,G i k)=
      12*(a:ℝ)^2*M*∑ i : Fin d,((P.grid i).m:ℝ)^2*∑ k : P.Index,G i k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _=>by ring
  rw [hsum] at hb
  exact hb.trans_eq (by dsimp [E,G,M]; ring)

end OrientedLines.Discrete.Partition

namespace OrientedLines.Discrete.Partition
open Finset
variable {d : ℕ} {U : Box d} (P : Partition U)

private theorem card_index_pos : 0<Fintype.card P.Index := by
  let k : P.Index := fun i=>⟨0,P.pos i⟩
  exact Fintype.card_pos_iff.mpr ⟨k⟩

private theorem size_eq_mul_count {a : ℕ} (hsize : ∀ k j,(P.cell k).size j=a) (i : Fin d) :
    U.size i=a*(P.grid i).m := by
  let k : P.Index := fun j=>⟨0,P.pos j⟩
  have hstep (t : ℕ) (ht : t∈range (P.grid i).m) :
      (P.grid i).c (t+1)-(P.grid i).c t=(a:ℤ) := by
    have ht' := mem_range.mp ht
    have hh := P.cell_top (P.along k i ⟨t,ht'⟩) i
    rw [P.cell_corner,hsize,P.along_self'] at hh
    change (P.grid i).c t+(a:ℤ)=(P.grid i).c (t+1) at hh
    omega
  have hh := Finset.sum_range_sub (P.grid i).c (P.grid i).m
  rw [Finset.sum_congr rfl hstep,Finset.sum_const,Finset.card_range,nsmul_eq_mul,P.base,P.top] at hh
  have h : (U.size i:ℤ)=(a:ℤ)*((P.grid i).m:ℤ) := by linarith
  exact_mod_cast h

private theorem inner_one_one (B : Box d) (hs : ∀ i,0<B.size i) : B.inner 1 1=1 := by
  have hv : (B.volume:ℝ)≠0 := by exact_mod_cast (B.volume_pos_iff.mpr hs).ne'
  unfold Box.inner
  simp only [Pi.one_apply,mul_one,B.sum_vertexWeight_vertices hs,div_self hv]

private theorem uniform_fraction {a : ℕ} (hU : ∀ i,0<U.size i)
    (hsize : ∀ k j,(P.cell k).size j=a) (k : P.Index) :
    ((P.cell k).volume:ℝ)/U.volume=(Fintype.card P.Index:ℝ)⁻¹ := by
  have hc : ∀ l : P.Index,(P.cell l).volume=a^d := by
    intro l
    unfold Box.volume
    simp [hsize]
  have hsum := P.sum_cells_inner 1 1
  simp_rw [inner_one_one _ (P.cell_size_pos _),inner_one_one U hU,mul_one,hc] at hsum
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  rw [hc]
  have hp : 0<(Fintype.card P.Index:ℝ) := by exact_mod_cast P.card_index_pos
  rw [← one_div]
  apply (eq_div_iff hp.ne').mpr
  simpa [mul_comm] using hsum

private theorem uniform_mean {a : ℕ} (hU : ∀ i,0<U.size i)
    (hsize : ∀ k j,(P.cell k).size j=a) (h : Site d→ℝ) :
    U.inner h 1=(∑ k : P.Index,(P.cell k).inner h 1)/(Fintype.card P.Index:ℝ) := by
  rw [← P.sum_cells_inner h 1]
  simp_rw [P.uniform_fraction hU hsize,← Finset.mul_sum,← div_eq_inv_mul]

private theorem sum_pair_sq_eq (h : P.Index→ℝ) :
    (∑ x : P.Index,∑ y : P.Index,(h x-h y)^2)=
      2*(Fintype.card P.Index:ℝ)*∑ k : P.Index,
        (h k-(∑ j : P.Index,h j)/(Fintype.card P.Index:ℝ))^2 := by
  let M : ℝ := Fintype.card P.Index
  let H := ∑ j : P.Index,h j
  have hM : M≠0 := by dsimp [M]; exact_mod_cast P.card_index_pos.ne'
  have hexp : ∀ b : ℝ,∑ k : P.Index,(h k-b)^2=
      (∑ k : P.Index,(h k)^2)-2*b*H+M*b^2 := by
    intro b
    dsimp [M,H]
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _=>by ring
  have hpair (x : P.Index) : (∑ y : P.Index,(h x-h y)^2)=∑ y : P.Index,(h y-h x)^2 :=
    Finset.sum_congr rfl fun y _=>by ring
  simp_rw [hpair,hexp]
  -- Sum the same expansion over the first cell.
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hh : (∑ x : P.Index,2*h x*H)=2*H*∑ x : P.Index,h x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _=>by ring
  rw [hh,← Finset.mul_sum]
  change M*(∑ k : P.Index,(h k)^2)-2*H*H+M*(∑ k : P.Index,(h k)^2)=
      2*M*((∑ k : P.Index,(h k)^2)-2*(H/M)*H+M*(H/M)^2)
  field_simp [hM]
  ring

end OrientedLines.Discrete.Partition

namespace OrientedLines.Discrete.Partition
open Finset
variable {d : ℕ} {U : Box d} (P : Partition U)

/-- Squared form of (anpoin). The side-length condition is
r_i² ≤ ρ s_i, where ρ = r² / s̄ in the manuscript. -/
theorem adjoint_anisotropic_poincare_sq {a : ℕ} (ha : 0<a)
    (hU : ∀ i,0<U.size i) (hsize : ∀ k j,(P.cell k).size j=a)
    {ν C ρ : ℝ} (hν : 0<ν) (hC : 0<C) (hρ : 0≤ρ)
    (κ : Site d→Fin d→Fin d→ℝ) (hκ : ∀ x i j,κ x i j= -κ x j i)
    (s : Fin d→ℝ) (hs : ∀ i,0<s i) (hside : ∀ i,(U.size i:ℝ)^2≤ρ*s i)
    (hupper : ∀ k (p q : Fin d→ℝ),(P.cell k).coarseForm (fun _ _=>ν) κ p q≤
      C*(∑ i,(s i*p i^2+(s i)⁻¹*q i^2)))
    (h : Site d→ℝ) (hh : ∀ x∈U.interior,U.adjDiv (U.adjointFlux ν κ h) x=0) :
    U.inner (fun x=>h x-U.inner h 1) (fun x=>h x-U.inner h 1)≤
      (7*(d:ℝ)^2*(a:ℝ)^2+12*(d:ℝ)*C*ν*ρ)*U.edgeInner (grad h) (grad h) := by
  let E := fun k : P.Index=>(P.cell k).edgeInner (grad h) (grad h)
  let H := fun k : P.Index=>(P.cell k).inner h 1
  let G := fun (i : Fin d) (k : P.Index)=>((P.cell k).edgeMean (grad h) i)^2
  let M : ℝ := Fintype.card P.Index
  have hM : 0<M := by dsimp [M]; exact_mod_cast P.card_index_pos
  have hlocal (k : P.Index) : (∑ i : Fin d,s i*G i k)≤2*C*ν*E k := by
    have hsub : ∀ x∈(P.cell k).interior,(P.cell k).adjDiv ((P.cell k).adjointFlux ν κ h) x=0 := by
      intro x hx
      rw [U.adjDiv_adjointFlux_subcell (P.cell k) hκ (P.cell_vertices_subset k) ν h hx]
      exact hh x (U.interior_subset_of_vertices_subset (P.cell k) (P.cell_vertices_subset k) hx)
    have hb := (P.cell k).adjointFlux_mean_bound (P.cell_size_pos k) (P.cell_volume_pos k) hν hC κ s hs (hupper k) h hsub
    refine le_trans (Finset.sum_le_sum fun i _=>?_) hb
    dsimp [G]
    exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (hs i).le) (sq_nonneg _))
  have hgrad : (∑ i : Fin d,(U.size i:ℝ)^2*∑ k : P.Index,G i k)≤
      ρ*(2*C*ν)*∑ k : P.Index,E k := by
    calc
      _ ≤ ∑ i : Fin d,ρ*s i*(∑ k : P.Index,G i k) := by
        exact Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (hside i)
          (Finset.sum_nonneg fun k _=>sq_nonneg _)
      _ = ρ*∑ k : P.Index,∑ i : Fin d,s i*G i k := by
        simp_rw [mul_assoc,Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ρ*∑ k : P.Index,(2*C*ν)*E k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _=>hlocal k) hρ
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hp := P.sum_pair_sq_cellMean_le hsize h
  change (∑ x : P.Index,∑ y : P.Index,(H x-H y)^2)≤
      (d:ℝ)*M*(6*(d:ℝ)*(a:ℝ)^2*(∑ k : P.Index,E k)+
        12*(a:ℝ)^2*∑ i : Fin d,((P.grid i).m:ℝ)^2*∑ k : P.Index,G i k) at hp
  have hsize' : ∀ i,(U.size i:ℝ)^2=(a:ℝ)^2*((P.grid i).m:ℝ)^2 := by
    intro i
    rw [P.size_eq_mul_count hsize i,Nat.cast_mul,mul_pow]
  have hsum : (a:ℝ)^2*(∑ i : Fin d,((P.grid i).m:ℝ)^2*∑ k : P.Index,G i k)=
      ∑ i : Fin d,(U.size i:ℝ)^2*∑ k : P.Index,G i k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _=>by rw [hsize' i]; ring
  rw [mul_assoc (12:ℝ),hsum,P.sum_pair_sq_eq H,← P.uniform_mean hU hsize h] at hp
  have hp' : (∑ k : P.Index,(H k-U.inner h 1)^2)≤
      (3*(d:ℝ)^2*(a:ℝ)^2+12*(d:ℝ)*C*ν*ρ)*∑ k : P.Index,E k := by
    have hb : 2*M*(∑ k : P.Index,(H k-U.inner h 1)^2)≤
        (d:ℝ)*M*(6*(d:ℝ)*(a:ℝ)^2*(∑ k : P.Index,E k)+12*(ρ*(2*C*ν)*∑ k : P.Index,E k)) :=
      hp.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hgrad (show 0≤(12:ℝ) by norm_num)))
        (mul_nonneg (Nat.cast_nonneg _) hM.le))
    apply le_of_mul_le_mul_left _ hM
    nlinarith only [hb]
  have hmicro (k : P.Index) :
      (P.cell k).inner (fun x=>h x-H k) (fun x=>h x-H k)≤4*(d:ℝ)^2*(a:ℝ)^2*E k := by
    have hmean : (P.cell k).inner (fun x=>h x-H k) 1=0 := by
      unfold Box.inner
      simp only [Pi.one_apply,mul_one,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
      rw [(P.cell k).sum_vertexWeight_vertices (P.cell_size_pos k)]
      have hp : ((P.cell k).volume:ℝ)≠0 := by exact_mod_cast (P.cell_volume_pos k).ne'
      dsimp [H,Box.inner]
      simp only [mul_one]
      field_simp [hp]
      ring
    have hgrad' : grad (fun x=>h x-H k)=grad h := by funext x i; simp only [grad]; ring
    have hb := (P.cell k).inner_self_le_meanZero_poincare (P.cell_size_pos k)
      (fun x=>h x-H k) hmean (show 1≤(a:ℝ) by exact_mod_cast ha)
      (fun i=>by rw [hsize])
    rw [hgrad'] at hb
    exact hb
  have he : M⁻¹*(∑ k : P.Index,E k)=U.edgeInner (grad h) (grad h) := by
    rw [← P.sum_cells_edgeInner (grad h) (grad h)]
    simp_rw [P.uniform_fraction hU hsize,← Finset.mul_sum]
    rfl
  rw [P.inner_sub_mean_eq_sum]
  simp_rw [P.uniform_fraction hU hsize,← Finset.mul_sum,Finset.sum_add_distrib]
  change M⁻¹*((∑ k : P.Index,(P.cell k).inner (fun x=>h x-H k) (fun x=>h x-H k))+
    ∑ k : P.Index,(H k-U.inner h 1)^2)≤_
  calc
    _ ≤ M⁻¹*((4*(d:ℝ)^2*(a:ℝ)^2)*(∑ k : P.Index,E k)+
      (3*(d:ℝ)^2*(a:ℝ)^2+12*(d:ℝ)*C*ν*ρ)*∑ k : P.Index,E k) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hM.le)
      rw [Finset.mul_sum]
      exact add_le_add (Finset.sum_le_sum fun k _=>hmicro k) hp'
    _ = _ := by rw [← he]; ring

end OrientedLines.Discrete.Partition
namespace OrientedLines.Discrete.Partition
open Finset
variable {d : ℕ} {U : Box d} (P : Partition U)

/-- The norm form of (anpoin), with ρ = r² / s̄. -/
theorem adjoint_anisotropic_poincare {a : ℕ} (ha : 0<a)
    (hU : ∀ i,0<U.size i) (hsize : ∀ k j,(P.cell k).size j=a)
    {ν C ρ : ℝ} (hν : 0<ν) (hC : 0<C) (hρ : 0≤ρ)
    (κ : Site d→Fin d→Fin d→ℝ) (hκ : ∀ x i j,κ x i j= -κ x j i)
    (s : Fin d→ℝ) (hs : ∀ i,0<s i) (hside : ∀ i,(U.size i:ℝ)^2≤ρ*s i)
    (hupper : ∀ k (p q : Fin d→ℝ),(P.cell k).coarseForm (fun _ _=>ν) κ p q≤
      C*(∑ i,(s i*p i^2+(s i)⁻¹*q i^2)))
    (h : Site d→ℝ) (hh : ∀ x∈U.interior,U.adjDiv (U.adjointFlux ν κ h) x=0) :
    Real.sqrt (U.inner (fun x=>h x-U.inner h 1) (fun x=>h x-U.inner h 1))≤
      Real.sqrt (7*(d:ℝ)^2+12*(d:ℝ)*C)*((a:ℝ)+Real.sqrt (ν*ρ))*
        Real.sqrt (U.edgeInner (grad h) (grad h)) := by
  have hb := P.adjoint_anisotropic_poincare_sq ha hU hsize hν hC hρ κ hκ s hs hside hupper h hh
  have hE := U.edgeInner_self_nonneg (grad h)
  have hK : 0≤7*(d:ℝ)^2+12*(d:ℝ)*C := by positivity
  have hνρ : 0≤ν*ρ := mul_nonneg hν.le hρ
  have hc : 7*(d:ℝ)^2*(a:ℝ)^2+12*(d:ℝ)*C*ν*ρ≤
      (7*(d:ℝ)^2+12*(d:ℝ)*C)*((a:ℝ)+Real.sqrt (ν*ρ))^2 := by
    calc
      _ ≤ (7*(d:ℝ)^2+12*(d:ℝ)*C)*((a:ℝ)^2+ν*ρ) := by
        nlinarith only [mul_nonneg (show 0≤7*(d:ℝ)^2 by positivity) hνρ,
          mul_nonneg (show 0≤12*(d:ℝ)*C by positivity) (sq_nonneg (a:ℝ))]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hK
        nlinarith only [Real.sq_sqrt hνρ,mul_nonneg (Nat.cast_nonneg a) (Real.sqrt_nonneg (ν*ρ))]
  refine (Real.sqrt_le_sqrt (hb.trans (mul_le_mul_of_nonneg_right hc hE))).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg hK (sq_nonneg _)),Real.sqrt_mul hK,Real.sqrt_sq (by positivity)]

end OrientedLines.Discrete.Partition
