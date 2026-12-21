module

public import OrientedLines.Model.ShiftedDrift

/-! # Dirichlet problem for the actual oriented walk in a finite box -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


namespace Discrete.Box
variable (U : Box 3)

/-- The maximum principle for the actual, possibly directed, walk.  Among
maximizers on one line, choose the furthest in a direction of positive rate. -/
theorem auxLatticeGenerator_le_boundary (ω : Environment dfix) (h : Site 3→ℝ) (M : ℝ)
    (hL : ∀ x∈U.interior,auxLatticeGenerator 1 ω h x=0)
    (hbd : ∀ x∈U.boundary,h x≤M) (z : Site 3) (hz : z∈U.vertices) : h z≤M := by
  classical
  by_contra! hz'
  let V := U.vertices.sup' ⟨z,hz⟩ h
  obtain ⟨x,hx,hxV⟩ := Finset.exists_mem_eq_sup' ⟨z,hz⟩ h
  have hxV' : h x=V := hxV.symm
  have hmax (y : Site 3) (hy : y∈U.vertices) : h y≤V := Finset.le_sup' h hy
  have hVM : M<V := hz'.trans_le (hmax z hz)
  let i : Axis := 0
  have hb : ∃ b : Bool,0<jumpRate ω x (i,b) := by
    by_cases hb : 0<jumpRate ω x (i,true)
    · exact ⟨true,hb⟩
    · refine ⟨false,?_⟩
      have hh := jumpRate_add_flipChoice ω x (i,true)
      change jumpRate ω x (i,true)+jumpRate ω x (i,false)=1 at hh
      linarith
  obtain ⟨b,hb⟩ := hb
  let A := U.vertices.filter fun y=>h y=V ∧ ∀ j : Axis,j≠i→y j=x j
  have hxA : x∈A := Finset.mem_filter.mpr ⟨hx,hxV',fun _ _=>rfl⟩
  obtain ⟨y,hy,hymax⟩ := Finset.exists_mem_eq_sup' ⟨x,hxA⟩ (fun y=>sgn b*y i)
  obtain ⟨hyV,hyh,hline⟩ := Finset.mem_filter.mp hy
  have hyInt : y∈U.interior := by
    by_contra! hn
    have hbd' : y∈U.boundary := by
      have hv := U.mem_vertices.mp hyV
      have hn' : ∃ k : Axis,¬ (U.corner k<y k ∧ y k < U.corner k+U.size k) := by
        simpa only [U.mem_interior,not_forall] using hn
      obtain ⟨k,hk⟩ := hn'
      exact U.mem_boundary hyV ⟨k,by have := hv k; omega⟩
    exact (not_le_of_gt (hyh ▸ hVM)) (hbd _ hbd')
  have hstep (c : Choice) : y+spatialJump c∈U.vertices := by
    obtain ⟨j,c⟩ := c
    cases c
    · simpa [spatialJump,sgn,unitVec,unit,sub_eq_add_neg] using U.sub_unit_mem_vertices hyInt j
    · simpa [spatialJump,sgn,unitVec,unit] using U.add_unit_mem_vertices hyInt j
  have hrate : jumpRate ω y (i,b)=jumpRate ω x (i,b) := by
    have he : y=x+(y i-x i) • unitVec i := by
      funext j
      by_cases hji : j=i
      · subst j; simp [unitVec,Pi.single_apply]
      · simp [unitVec,Pi.single_apply,hji,Ne.symm hji,hline j hji]
    rw [he]
    simp only [jumpRate,drift_add_zsmul_unitVec]
  have hzero : (∑ c : Choice,-(jumpRate ω y c*(h (y+spatialJump c)-h y)))=0 := by
    have h := hL y hyInt
    simp only [auxLatticeGenerator,auxJumpRate,sub_self,zero_div,add_zero] at h
    rw [Finset.sum_neg_distrib,h,neg_zero]
  have hnonneg (c : Choice) : 0≤-(jumpRate ω y c*(h (y+spatialJump c)-h y)) := by
    apply neg_nonneg.mpr
    apply mul_nonpos_of_nonneg_of_nonpos (jumpRate_nonneg _ _ _)
    rw [hyh]
    exact sub_nonpos.mpr (hmax _ (hstep c))
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun c _=>hnonneg c)).mp hzero (i,b) (Finset.mem_univ _)
  have hnext : h (y+spatialJump (i,b))=V := by
    rw [neg_eq_zero,mul_eq_zero,hrate] at hterm
    exact (sub_eq_zero.mp (hterm.resolve_left hb.ne')).trans hyh
  have hnextA : y+spatialJump (i,b)∈A := by
    refine Finset.mem_filter.mpr ⟨hstep _,hnext,fun j hj=>?_⟩
    simpa [spatialJump,unitVec,Pi.single_apply,hj,Ne.symm hj] using hline j hj
  have hle := Finset.le_sup' (fun y : Site 3=>sgn b*y i) hnextA
  rw [hymax] at hle
  cases b <;> simp [spatialJump,sgn,unitVec,Pi.single_apply] at hle <;> omega

private theorem auxLatticeGenerator_neg (ω : Environment dfix) (h : Site 3→ℝ) (x : Site 3) :
    auxLatticeGenerator 1 ω (-h) x = -auxLatticeGenerator 1 ω h x := by
  unfold auxLatticeGenerator
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _=>by simp only [Pi.neg_apply]; ring

/-- The lower-bound counterpart of the maximum principle. -/
theorem auxLatticeGenerator_ge_boundary (ω : Environment dfix) (h : Site 3→ℝ) (M : ℝ)
    (hL : ∀ x∈U.interior,auxLatticeGenerator 1 ω h x=0)
    (hbd : ∀ x∈U.boundary,M≤h x) (z : Site 3) (hz : z∈U.vertices) : M≤h z := by
  have hh := U.auxLatticeGenerator_le_boundary ω (-h) (-M)
    (fun x hx=>by rw [auxLatticeGenerator_neg, hL x hx,neg_zero])
    (fun x hx=>by simpa using neg_le_neg (hbd x hx)) z hz
  simpa using hh

/-- Extension of interior values by zero, as a linear map. -/
noncomputable def extendInterior : (↥U.interior→ℝ)→ₗ[ℝ] Site 3→ℝ where
  toFun g x := if hx : x∈U.interior then g ⟨x,hx⟩ else 0
  map_add' g k := by funext x; by_cases hx : x∈U.interior <;> simp [hx]
  map_smul' a g := by funext x; by_cases hx : x∈U.interior <;> simp [hx]

theorem extendInterior_zeroBoundary (g : ↥U.interior→ℝ) : U.extendInterior g∈U.zeroBoundary := by
  intro x hx
  simp [extendInterior,hx]

/-- The finite-dimensional Dirichlet operator on the interior vertices. -/
noncomputable def interiorGenerator (ω : Environment dfix) :
    (↥U.interior→ℝ)→ₗ[ℝ] (↥U.interior→ℝ) where
  toFun g x := auxLatticeGenerator 1 ω (U.extendInterior g) x.val
  map_add' g k := by
    funext x
    simp only [map_add,auxLatticeGenerator,Pi.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _=>by ring
  map_smul' a g := by
    funext x
    simp only [map_smul,auxLatticeGenerator,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _=>by ring

theorem interiorGenerator_injective (ω : Environment dfix) : Function.Injective (U.interiorGenerator ω) := by
  rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  intro g hg
  rw [LinearMap.mem_ker] at hg
  have hL (x : Site 3) (hx : x∈U.interior) : auxLatticeGenerator 1 ω (U.extendInterior g) x=0 :=
    congrFun hg ⟨x,hx⟩
  have hb (x : Site 3) (hx : x∈U.boundary) : U.extendInterior g x=0 :=
    U.eq_zero_of_mem_boundary (U.extendInterior_zeroBoundary g) hx
  funext x
  have hu := U.auxLatticeGenerator_le_boundary ω (U.extendInterior g) 0 hL
    (fun y hy=>(hb y hy).le) x.val (U.interior_subset_vertices x.property)
  have hl := U.auxLatticeGenerator_ge_boundary ω (U.extendInterior g) 0 hL
    (fun y hy=>(hb y hy).ge) x.val (U.interior_subset_vertices x.property)
  simpa [extendInterior,x.property] using le_antisymm hu hl

/-- The actual Dirichlet problem with arbitrary prescribed boundary values. -/
theorem exists_dirichlet_solution (ω : Environment dfix) (ℓ : Site 3→ℝ) :
    ∃ h : Site 3→ℝ, h-ℓ∈U.zeroBoundary ∧ ∀ x∈U.interior, auxLatticeGenerator 1 ω h x=0 := by
  have hs : Function.Surjective (U.interiorGenerator ω) :=
    LinearMap.injective_iff_surjective.mp (U.interiorGenerator_injective ω)
  obtain ⟨g,hg⟩ := hs (fun x=>-auxLatticeGenerator 1 ω ℓ x.val)
  refine ⟨ℓ+U.extendInterior g,?_,?_⟩
  · have hh : ℓ+U.extendInterior g-ℓ=U.extendInterior g := by abel
    rw [hh]
    exact U.extendInterior_zeroBoundary g
  · intro x hx
    have he := congrFun hg ⟨x,hx⟩
    change auxLatticeGenerator 1 ω (U.extendInterior g) x=-auxLatticeGenerator 1 ω ℓ x at he
    have hsum : auxLatticeGenerator 1 ω (ℓ+U.extendInterior g) x =
        auxLatticeGenerator 1 ω ℓ x+auxLatticeGenerator 1 ω (U.extendInterior g) x := by
      unfold auxLatticeGenerator
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _=>by simp only [Pi.add_apply]; ring
    rw [hsum,he,add_neg_cancel]

end Discrete.Box
end OrientedLines

