module


public import OrientedLines.Discrete.SmoothSlabCutoff
public import OrientedLines.Discrete.UniformRefinement

/-! # Geometry of central cells in the slab cutoff. -/

@[expose] public section

namespace OrientedLines.Discrete.Partition
open Finset
variable {d : ℕ} {U : Box d} (S : Partition U)

/-- Every edge of the large rectangle belongs to a cell of its partition. -/
theorem exists_cell_of_mem_edges {e : Site d×Fin d} (he : e∈U.edges) :
    ∃ k : S.Index,e∈(S.cell k).edges := by
  classical
  by_contra h
  have hn : ∀ k : S.Index,e∉(S.cell k).edges := by simpa only [not_exists] using h
  have hh := S.sum_edgeWeight he
  simp only [if_neg (hn _),Finset.sum_const_zero] at hh
  exact (ne_of_gt (U.edgeWeight_pos e.1 e.2)) hh.symm

noncomputable def slabCutoffs (k : S.Index) : Site d→ℝ := (S.cell k).slabCutoff

theorem slabCutoffs_mem_zeroBoundary (k : S.Index) :
    S.slabCutoffs k∈(S.cell k).zeroBoundary :=
  (S.cell k).slabCutoff_mem_zeroBoundary (S.cell_size_pos k)

theorem slabCutoffs_edgeAvg_nonneg_le_one {e : Site d×Fin d} (he : e∈U.edges) :
    0≤edgeAvg (S.glue S.slabCutoffs) e.1 e.2 ∧
      edgeAvg (S.glue S.slabCutoffs) e.1 e.2≤1 := by
  obtain ⟨k,hk⟩ := S.exists_cell_of_mem_edges he
  rw [S.edgeAvg_glue_eq_of_mem_edges S.slabCutoffs S.slabCutoffs_mem_zeroBoundary hk]
  unfold slabCutoffs edgeAvg
  have h₁ := (S.cell k).slabCutoff_nonneg_le_one e.1
  have h₂ := (S.cell k).slabCutoff_nonneg_le_one (e.1+unit e.2)
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem abs_grad_glue_slabCutoffs_le {C δ : ℝ} (hC : 0≤C)
    (hder : ∀ x,|deriv slabProfile x|≤C)
    (hδ : ∀ k i,C/((S.cell k).size i:ℝ)≤δ)
    {e : Site d×Fin d} (he : e∈U.edges) :
    |grad (S.glue S.slabCutoffs) e.1 e.2|≤δ := by
  obtain ⟨k,hk⟩ := S.exists_cell_of_mem_edges he
  rw [S.grad_glue_eq_of_mem_edges S.slabCutoffs_mem_zeroBoundary hk]
  exact ((S.cell k).abs_grad_slabCutoff_le hC hder e.1 e.2 (S.cell_size_pos k e.2)).trans (hδ k e.2)

end OrientedLines.Discrete.Partition

namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (U : Box d)
variable (n b r : Fin d→ℕ) (hn : ∀ i,0<n i) (hb : ∀ i,0<b i) (hr : ∀ i,0<r i)
variable (hsize : ∀ i,U.size i=n i*(4*b i)*r i)

local notation "m" => (fun i=>4*b i)
local notation "hm" => (fun i=>Nat.mul_pos (by decide : 0<4) (hb i))
local notation "S" => U.coarseUniformPartition n m r hn hm hr hsize
local notation "P" => U.fineUniformPartition n m r hn hm hr hsize
local notation "E" => U.uniformRefinementIndex n m r hn hm hr hsize

/-- Indices of the fine cells in the central half of each slab in every axis. -/
def centralIndex : (S).Index × (∀ i : Fin d,Fin (2*b i)) → (P).Index :=
  fun v=>E (v.1,fun i=>⟨b i+v.2 i,by have h := (v.2 i).isLt; omega⟩)

theorem centralIndex_injective : Function.Injective (U.centralIndex n b r hn hb hr hsize) := by
  intro x y h
  have hh := (E).injective h
  apply Prod.ext
  · exact (Prod.mk.inj hh).1
  · funext i
    have hi := congrFun (congrArg Prod.snd hh) i
    apply Fin.ext
    have hi := congrArg Fin.val hi
    change b i+(x.2 i:ℕ)=b i+(y.2 i:ℕ) at hi
    omega

noncomputable def centralCells : Finset (P).Index :=
  Finset.univ.image (U.centralIndex n b r hn hb hr hsize)

theorem sum_centralCells_fraction :
    (∑ k∈U.centralCells n b r hn hb hr hsize,(P).cellFraction k)=(1/2:ℝ)^d := by
  classical
  unfold centralCells
  have hfrac (k : (P).Index) : (P).cellFraction k=(∏ i : Fin d,(n i*(4*b i):ℝ))⁻¹ := by
    unfold fineUniformPartition
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using Partition.uniform_cellFraction (fun i=>n i*(4*b i)) r
      (fun i=>Nat.mul_pos (hn i) (hm i)) hr hsize k
  simp_rw [hfrac,Finset.sum_const,Finset.card_image_of_injective _ (U.centralIndex_injective n b r hn hb hr hsize),
    Finset.card_univ,Fintype.card_prod,Fintype.card_pi,Fintype.card_fin,nsmul_eq_mul]
  rw [show Fintype.card (S).Index=∏ i,n i from by change Fintype.card (∀ i : Fin d,Fin (n i))=_; simp]
  push_cast
  simp_rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hn' : (∏ i : Fin d,(n i:ℝ))≠0 := ne_of_gt (Finset.prod_pos fun i _=>by exact_mod_cast hn i)
  have hb' : (∏ i : Fin d,(b i:ℝ))≠0 := ne_of_gt (Finset.prod_pos fun i _=>by exact_mod_cast hb i)
  field_simp
  rw [←mul_pow]
  norm_num


theorem centralCells_edgeAvg_eq_one {k : (P).Index}
    (hk : k∈U.centralCells n b r hn hb hr hsize)
    {e : Site d×Fin d} (he : e∈((P).cell k).edges) :
    edgeAvg ((S).glue (S).slabCutoffs) e.1 e.2=1 := by
  classical
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hk
  subst k
  let j : ∀ i : Fin d,Fin (4*b i) := fun i=>⟨b i+v.2 i,by have h := (v.2 i).isLt; omega⟩
  let Q := U.subUniformPartition n m r hn hm hr hsize v.1
  let W := (S).cell v.1
  have hcell : (P).cell (U.centralIndex n b r hn hb hr hsize v)=Q.cell j :=
    U.uniformRefinement_cell n m r hn hm hr hsize v.1 j
  rw [hcell] at he
  rw [(S).edgeAvg_glue_eq_of_mem_edges (S).slabCutoffs (S).slabCutoffs_mem_zeroBoundary (Q.cell_edges_subset j he)]
  have hW (i : Fin d) : W.size i=4*b i*r i :=
    Partition.uniform_cell_size n (fun i=>4*b i*r i) hn
      (fun i=>Nat.mul_pos (hm i) (hr i)) (fun i=>by rw [hsize i,Nat.mul_assoc]) v.1 i
  have h1 (x : Site d) (hx : x∈(Q.cell j).vertices) : W.slabCutoff x=1 := by
    apply W.slabCutoff_eq_one
    intro i
    have hcorner : (Q.cell j).corner i=W.corner i+(b i+(v.2 i:ℕ):ℕ)*(r i:ℤ) := by
      rfl
    have hsz : (Q.cell j).size i=r i :=
      Partition.uniform_cell_size m r hm hr hW j i
    have hv := (Q.cell j).mem_vertices.mp hx i
    rw [hcorner,hsz] at hv
    have hL : (W.corner i:ℝ)+((b i:ℝ)+(v.2 i:ℕ))*(r i:ℝ)≤(x i:ℝ) := by exact_mod_cast hv.1
    have hR : (x i:ℝ)≤(W.corner i:ℝ)+((b i:ℝ)+(v.2 i:ℕ))*(r i:ℝ)+(r i:ℝ) := by exact_mod_cast hv.2
    have hh : ((v.2 i:ℕ):ℝ)+1≤2*(b i:ℝ) := by
      exact_mod_cast (show (v.2 i:ℕ)+1≤2*b i from (v.2 i).isLt)
    have hpos : (0:ℝ)<W.size i := by exact_mod_cast (S).cell_size_pos v.1 i
    constructor
    · rw [le_div_iff₀ hpos,hW]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (v.2 i:ℕ) : (0:ℝ)≤(v.2 i:ℕ)) (Nat.cast_nonneg (r i))]
    · rw [div_le_iff₀ hpos,hW]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (r i) : (0:ℝ)≤r i)]
  obtain ⟨hL,hR⟩ := (Q.cell j).mem_edges.mp he
  change (W.slabCutoff e.1+W.slabCutoff (e.1+unit e.2))/2=1
  rw [h1 _ hL,h1 _ hR]
  norm_num

end OrientedLines.Discrete.Box
