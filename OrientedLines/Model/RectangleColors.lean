module

public import OrientedLines.Model.LineRestriction
public import OrientedLines.Discrete.Partition

/-! # Independent classes of cubes

For Proposition 3.3, the sum of the three cube indices and two residues
define classes with disjoint retained line sets and the required count. -/

@[expose] public section
open Finset Set MeasureTheory ProbabilityTheory
namespace OrientedLines
open Discrete

private theorem eq_of_modEq_of_dist_lt {L x y : ℕ} (_hL : 0<L)
    (hm : x ≡ y [MOD L]) (h : |(x:ℝ)-(y:ℝ)|<L) : x=y := by
  change x%L=y%L at hm
  have hx := Nat.mod_add_div x L
  have hy := Nat.mod_add_div y L
  have hdist := abs_lt.mp h
  have hxy : x<y+L := by exact_mod_cast (show (x:ℝ)<(y:ℝ)+L by linarith)
  have hyx : y<x+L := by exact_mod_cast (show (y:ℝ)<(x:ℝ)+L by linarith)
  by_cases hq : x/L=y/L
  · rw [hq] at hx
    omega
  · rcases lt_or_gt_of_ne hq with hlt|hgt
    · have hh := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hh
      omega
    · have hh := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at hh
      omega

/-- A coloring of cube positions by the sum of their three indices and by
the residues of the first two. The third residue is then determined. -/
def rectangleColor (M L : ℕ) (hL : 0<L)
    (x : Axis→ℕ) (hx : ∀ j,x j<M) : Fin (3*M) × Fin L × Fin L :=
  (⟨x 0+x 1+x 2,by have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; omega⟩,
    ⟨x 0%L,Nat.mod_lt _ hL⟩,⟨x 1%L,Nat.mod_lt _ hL⟩)

theorem rectangleColor_eq_forces_eq {M L : ℕ} (hL : 0<L)
    (x y : Axis → ℕ) (hx : ∀ j,x j<M) (hy : ∀ j,y j<M)
    (he : rectangleColor M L hL x hx=rectangleColor M L hL y hy)
    (i : Axis) (hd : ∀ j, j≠i → |(x j:ℝ)-(y j:ℝ)|<L) : x=y := by
  have hs : x 0+x 1+x 2=y 0+y 1+y 2 :=
    congrArg (fun c : Fin (3*M)×Fin L×Fin L => c.1.val) he
  have h0 : x 0 ≡ y 0 [MOD L] :=
    congrArg (fun c : Fin (3*M)×Fin L×Fin L => c.2.1.val) he
  have h1 : x 1 ≡ y 1 [MOD L] :=
    congrArg (fun c : Fin (3*M)×Fin L×Fin L => c.2.2.val) he
  have h2 : x 2 ≡ y 2 [MOD L] := (h0.add h1).add_left_cancel (by rw [hs])
  have hm (j : Axis) : x j ≡ y j [MOD L] := by fin_cases j <;> assumption
  have he' j (hj : j≠i) : x j=y j := eq_of_modEq_of_dist_lt hL (hm j) (hd j hj)
  have hother : x i=y i := by
    fin_cases i
    · change x 0=y 0; have h1' := he' 1 (by decide); have h2' := he' 2 (by decide); omega
    · change x 1=y 1; have h0' := he' 0 (by decide); have h2' := he' 2 (by decide); omega
    · change x 2=y 2; have h0' := he' 0 (by decide); have h1' := he' 1 (by decide); omega
  funext j
  by_cases hj : j=i
  · subst j; exact hother
  · exact he' j hj

/-- For an aligned partition into cubes of side R, intersecting retained line sets
force the transverse cube indices to be within 2D/R+1 of one another. -/
theorem abs_cube_index_sub_le_of_retained_inter {dfix : ℕ} {U : Box 3}
    (P : Partition U) {R : ℕ} (hR : 0<R)
    (hsize : ∀ k j,(P.cell k).size j=R)
    (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
    {D : ℝ} (k l : P.Index) {b : LineIndex dfix}
    (hk : b∈retainedLines (P.cell k) D)
    (hl : b∈retainedLines (P.cell l) D)
    (j : Axis) (hj : j≠b.1.1) :
    |((k j).val:ℝ)-((l j).val:ℝ)|≤2*D/R+1 := by
  obtain ⟨x,hx,hkx⟩ := hk
  obtain ⟨y,hy,hly⟩ := hl
  have hxy : |(x j:ℝ)-(y j:ℝ)|≤2*D := by
    have h1 := abs_le.mp (hkx j hj)
    have h2 := abs_le.mp (hly j hj)
    exact abs_le.mpr ⟨by linarith [h1.2,h2.1],by linarith [h1.1,h2.2]⟩
  have hxj := ((P.cell k).mem_vertices.mp hx) j
  have hyj := ((P.cell l).mem_vertices.mp hy) j
  rw [hcorner k j,hsize k j] at hxj
  rw [hcorner l j,hsize l j] at hyj
  have hxj' : (U.corner j:ℝ)+(R:ℝ)*(k j).val≤x j ∧
      (x j:ℝ)≤(U.corner j:ℝ)+(R:ℝ)*(k j).val+R := by exact_mod_cast hxj
  have hyj' : (U.corner j:ℝ)+(R:ℝ)*(l j).val≤y j ∧
      (y j:ℝ)≤(U.corner j:ℝ)+(R:ℝ)*(l j).val+R := by exact_mod_cast hyj
  have hR0 : 0<(R:ℝ) := by exact_mod_cast hR
  have hB := abs_le.mp hxy
  apply abs_le.mpr
  constructor
  · have hh : -2*D-R≤((k j).val-(l j).val:ℝ)*R := by nlinarith only [hxj'.2,hyj'.1,hB.1]
    have hh' := (div_le_iff₀ hR0).2 hh
    rw [sub_div,div_self hR0.ne',show -2*D/(R:ℝ)=-(2*D/R) by ring] at hh'
    linarith
  · have hh : ((k j).val-(l j).val:ℝ)*R≤2*D+R := by nlinarith only [hxj'.1,hyj'.2,hB.2]
    have hh' := (le_div_iff₀ hR0).2 hh
    rwa [add_div,div_self hR0.ne'] at hh'

/-- Cubes of the same color have pairwise disjoint finite retained line sets. -/
theorem disjoint_retainedLines_of_same_rectangleColor {dfix : ℕ} {U : Box 3}
    (P : Partition U) {R M L : ℕ} (hR : 0<R) (hL : 0<L)
    (hsize : ∀ k j,(P.cell k).size j=R)
    (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
    (hM : ∀ j,(P.grid j).m≤M) {D : ℝ} (hD : 2*D/R+1<L)
    (k l : P.Index) (hne : k≠l)
    (he : rectangleColor M L hL (fun j => (k j).val) (fun j => (k j).isLt.trans_le (hM j)) =
      rectangleColor M L hL (fun j => (l j).val) (fun j => (l j).isLt.trans_le (hM j))) :
    Disjoint (retainedLines (dfix:=dfix) (P.cell k) D) (retainedLines (dfix:=dfix) (P.cell l) D) := by
  rw [Set.disjoint_left]
  intro b hb hb'
  have hh := rectangleColor_eq_forces_eq hL (fun j => (k j).val) (fun j => (l j).val)
    (fun j => (k j).isLt.trans_le (hM j)) (fun j => (l j).isLt.trans_le (hM j)) he b.1.1
    (fun j hj => (abs_cube_index_sub_le_of_retained_inter P hR hsize hcorner k l hb hb' j hj).trans_lt hD)
  exact hne (funext fun j => Fin.ext (congrFun hh j))

/-- The retained orientations in a single color class are independent. -/
theorem iIndepFun_rectangleColor_retained {dfix : ℕ} {U : Box 3}
    (P : Partition U) {R M L : ℕ} (hR : 0<R) (hL : 0<L)
    (hsize : ∀ k j,(P.cell k).size j=R)
    (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
    (hM : ∀ j,(P.grid j).m≤M) {D : ℝ} (hD : 2*D/R+1<L)
    (c : Fin (3*M)×Fin L×Fin L) :
    let J := {k : P.Index // rectangleColor M L hL (fun j => (k j).val)
      (fun j => (k j).isLt.trans_le (hM j))=c}
    let S := fun k : J => (finite_retainedLines (dfix:=dfix) (P.cell k.val) D).toFinset
    iIndepFun (fun k (ω : Environment dfix) (b : S k) => lineVar b.val ω) (environmentLaw dfix) := by
  dsimp only
  apply iIndepFun_retained_lineTuples
  intro k l hne
  have hne' : k.val≠l.val := fun h => hne (Subtype.ext h)
  have he := k.property.trans l.property.symm
  have hd := disjoint_retainedLines_of_same_rectangleColor (dfix:=dfix) P hR hL hsize hcorner hM hD k.val l.val hne' he
  rw [Finset.disjoint_left]
  intro b hb hb'
  exact Set.disjoint_left.mp hd ((finite_retainedLines _ _).mem_toFinset.mp hb)
    ((finite_retainedLines _ _).mem_toFinset.mp hb')

/-- There are at most 3ML² colors, independently of the number of cubes. -/
theorem card_rectangle_colors (M L : ℕ) :
    Fintype.card (Fin (3*M)×Fin L×Fin L)=3*M*L^2 := by
  simp [pow_two,mul_assoc]

/-- A choice of modulus with the required transverse separation and the
quadratic color-count bound from Proposition 3.3. -/
theorem exists_rectangleColor_modulus {R D : ℝ} (hR : 0<R) (hD : 4*R≤D) (M : ℕ) :
    ∃ L : ℕ, 0<L ∧ 2*D/R+1<L ∧ (L:ℝ)≤3*D/R ∧
      (Fintype.card (Fin (3*M)×Fin L×Fin L):ℝ)≤27*M*(D/R)^2 := by
  let L := ⌈2*D/R+1⌉₊+1
  have hD0 : 0≤D := by linarith
  have hratio : 4≤D/R := (le_div_iff₀ hR).2 hD
  have hX : 0≤2*D/R+1 := by positivity
  have hL : (2*D/R+1)<(L:ℝ) := by
    dsimp [L]
    push_cast
    linarith [Nat.le_ceil (2*D/R+1)]
  have hL' : (L:ℝ)≤3*(D/R) := by
    dsimp [L]
    push_cast
    have h := Nat.ceil_lt_add_one hX
    rw [mul_div_assoc] at h ⊢
    linarith
  refine ⟨L,by dsimp [L]; omega,hL,?_,?_⟩
  · simpa [mul_div_assoc] using hL'
  rw [card_rectangle_colors]
  push_cast
  calc
    _ ≤ 3*(M:ℝ)*(3*(D/R))^2 := by gcongr
    _ = _ := by ring

/-- For side lengths M,M,N in units of the cube side, with N=M/β, the
ratio of the number of colors to the number of cubes has order β D²/ℓ². -/
theorem rectangleColor_ratio_le {R D β : ℝ} {M N L : ℕ}
    (hR : 0<R) (_hD : 4*R≤D) (hM : 0<M) (hN : 0<N)
    (_hβ : 0<β) (hrel : (N:ℝ)*β=M)
    (hL : (L:ℝ)≤3*D/R) :
    (Fintype.card (Fin (3*M)×Fin L×Fin L):ℝ)/((M:ℝ)^2*N) ≤
      27*β*D^2/((M:ℝ)*R)^2 := by
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hN0 : 0<(N:ℝ) := by exact_mod_cast hN
  rw [card_rectangle_colors]
  push_cast
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hh : (L:ℝ)^2≤(3*D/R)^2 := pow_le_pow_left₀ (by positivity) hL 2
  have hh' : (L:ℝ)^2*R^2≤9*D^2 := by
    calc
      _ ≤ (3*D/R)^2*R^2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
      _ = _ := by field_simp; ring
  calc
    _ = (3*(M:ℝ)^3)*((L:ℝ)^2*R^2) := by ring
    _ ≤ (3*(M:ℝ)^3)*(9*D^2) := mul_le_mul_of_nonneg_left hh' (by positivity)
    _ = _ := by
      have hm : (M:ℝ)=N*β := hrel.symm
      rw [show (M:ℝ)^3=(M:ℝ)^2*(M:ℝ) by ring,hm]
      ring

end OrientedLines

namespace OrientedLines
open Discrete
/-- Exact number of cubes in an aligned rectangular partition. -/
theorem card_rectangle_partition {U : Box 3} (P : Partition U) (M N : ℕ)
    (h0 : (P.grid 0).m=M) (h1 : (P.grid 1).m=M) (h2 : (P.grid 2).m=N) :
    Fintype.card P.Index=M^2*N := by
  change Fintype.card (∀ i : Axis, Fin ((P.grid i).m))=_
  rw [Fintype.card_pi]
  simp [Fin.prod_univ_three,h0,h1,h2,pow_two]
end OrientedLines

namespace OrientedLines.Discrete.Box
/-- Every positive-sided three-dimensional box contains a plaquette. -/
theorem plaquettes_nonempty_of_size_pos (U : Box 3) (h : ∀ i, 0<U.size i) :
    U.plaquettes.Nonempty := by
  refine ⟨(U.corner,0,1), U.mem_plaquettes.mpr ?_⟩
  have h' (i : Fin 3) : (1:ℤ)≤U.size i := by exact_mod_cast h i
  refine ⟨U.mem_vertices.mpr (fun i => by change U.corner i ≤ U.corner i ∧ U.corner i ≤ U.corner i + U.size i; omega),by change (0:Fin 3)<1; decide,?_,?_,?_⟩
  all_goals
    rw [U.mem_vertices]
    intro i
    have hi := h' i
    fin_cases i <;> simp [unit,Pi.add_apply] at * <;> omega
end OrientedLines.Discrete.Box
