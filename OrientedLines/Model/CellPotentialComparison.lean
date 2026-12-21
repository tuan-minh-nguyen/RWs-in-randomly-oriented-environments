module

public import OrientedLines.Model.CellDirichlet
public import OrientedLines.Discrete.TransportPairing

/-! # Comparison of the minimizing potential with the harmonic coordinate -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


namespace Discrete.Box

/-- The cutoff generator, expressed in weighted cell divergence form. -/
theorem cutoff_generator_cell (U : Box 3) (κ : Site 3→Axis→Axis→ℝ)
    (ω : Environment dfix) (v vFine : Site 3→Axis→ℝ)
    (hκ : ∀ x i j,κ x i j= -κ x j i)
    (hvFine : ∀ x i,vFine (x+unit i) i=vFine x i)
    (hc : ∀ x i,(∑ j,(κ x i j-κ (x-unit j) i j))= -4*vFine x i)
    (hv : ∀ x i,v x i=(drift ω x i:ℝ)-2*vFine x i)
    (h : Site 3→ℝ) (x : Site 3) (hx : x∈U.interior) :
    auxLatticeGenerator 1 ω h x=-(1/2)*U.adjDiv (grad h+U.streamOp κ (grad h)) x+
      (∑ j : Axis,v x j*(h (x+unit j)-h (x-unit j)))/2 := by
  have hh := U.adjDiv_alpha_interior hx κ hκ vFine hvFine hc 1 h
  rw [one_smul] at hh
  rw [auxLatticeGenerator_eq,hh]
  simp only [unitVec,unit]
  rw [Finset.sum_div,add_assoc,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _=>?_
  rw [hv]
  ring

/-- The deterministic comparison estimate (cellpot), with explicit constants.
The potential is the actual minimizer, and the defect is the sum of the paired
densities of the normalized data. -/
theorem corrector_potential_dirichlet_bound {R : ℕ} (hR : 0<R)
    (ω : Environment dfix) (κ : Site 3→Axis→Axis→ℝ) {S : ℝ} (hS : 0<S)
    (i : Axis) (hi : i.val<dfix) (v : Site 3→Axis→ℝ) (V : ℝ) (hV : 0≤V)
    (hv : ∀ x j,v (x+unit j) j=v x j)
    (hbound : ∀ x∈(Box.originCube R).vertices, ∀ j,|v x j|≤V)
    (hgen : ∀ h x,x∈(Box.originCube R).interior→
      auxLatticeGenerator 1 ω h x=-(1/2)*(Box.originCube R).adjDiv (grad h+(Box.originCube R).streamOp κ (grad h)) x+
        (∑ j : Axis,v x j*(h (x+unit j)-h (x-unit j)))/2) :
    let U := Box.originCube R
    let hU := U.volume_pos_iff.mpr fun _=>hR
    let P : Datum 3 := (Pi.single i 1,S • Pi.single i 1)
    let u := (U.minimisingPotential hU (fun _ _=>zero_lt_one) κ P : Site 3→ℝ)
    let Δ := U.edgeInner (fun _ _=>1) (U.localDefectDensity hU κ (lineWeights dfix S 1))
    U.inner u u≤(R:ℝ)^2*(2+16*S*Δ+96*((R:ℝ)*V)^2) := by
  dsimp only
  let U := Box.originCube R
  let hU := U.volume_pos_iff.mpr fun _=>hR
  let P : Datum 3 := (Pi.single i 1,S • Pi.single i 1)
  let u := (U.minimisingPotential hU (fun _ _=>zero_lt_one) κ P : Site 3→ℝ)
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ P
  let F := Z.1
  let r := U.correctorDifference hU κ P
  let Δ := U.edgeInner (fun _ _=>1) (U.localDefectDensity hU κ (lineWeights dfix S 1))
  let ℓ := fun x : Site 3=>(x i:ℝ)
  have hsize : ∀ j,0<U.size j := fun _=>hR
  obtain ⟨h,hbd,hL⟩ := U.exists_dirichlet_solution ω ℓ
  have hℓ (x : Site 3) (hx : x∈U.vertices) : 0≤ℓ x ∧ ℓ x≤(R:ℝ) := by
    have hh := U.mem_vertices.mp hx i
    simp only [U,Box.originCube,Pi.zero_apply,zero_add] at hh
    change 0≤(x i:ℝ) ∧ (x i:ℝ)≤(R:ℝ)
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
  have hbd' (x : Site 3) (hx : x∈U.boundary) : h x=ℓ x := by
    exact sub_eq_zero.mp (U.eq_zero_of_mem_boundary hbd hx)
  have hhr (x : Site 3) (hx : x∈U.vertices) : 0≤h x ∧ h x≤(R:ℝ) := by
    refine ⟨U.auxLatticeGenerator_ge_boundary ω h 0 hL (fun y hy=>?_ ) x hx,
      U.auxLatticeGenerator_le_boundary ω h (R:ℝ) hL (fun y hy=>?_) x hx⟩
    · rw [hbd' y hy]; exact (hℓ y (Finset.mem_filter.mp hy).1).1
    · rw [hbd' y hy]; exact (hℓ y (Finset.mem_filter.mp hy).1).2
  let w := ℓ+u-h
  let B := fun x j=>v x j*edgeAvg h x j
  have hw : w∈U.zeroBoundary := by
    have he : w=u-(h-ℓ) := by dsimp [w]; abel
    rw [he]
    exact U.zeroBoundary.sub_mem (U.minimisingPotential hU (fun _ _=>zero_lt_one) κ P).property hbd
  have hF : F=grad (ℓ+u) := by
    dsimp only [F,Z]
    rw [U.minimiser_fst_eq_potential 0 hU,grad_add]
    congr 1
    funext x j
    simp only [constField,P,ℓ,grad,Pi.add_apply,Int.cast_add,unit,Pi.single_apply]
    by_cases hji : j=i
    · subst j; simp
    · simp [hji,Ne.symm hji]
  have hFw : F=grad w+grad h := by
    rw [hF,←grad_add]
    congr 1
    dsimp only [w]; abel
  have hflux : U.edgeInner (grad w) Z.2=0 := by
    have hz := (U.isAdmissible_minimiser hU (fun _ _=>zero_lt_one) κ P).2.2 w
    have hc := U.edgeInner_grad_eq_zero_of_const_along (G:=constField P.2)
      (fun _ _ _=>rfl) hw
    rw [U.edgeInner_sub_left,hc,sub_zero] at hz
    rw [U.edgeInner_comm]
    exact hz
  have hr : F+U.streamOp κ F=r+Z.2 := by
    dsimp only [r,Z,F]
    simp only [Box.correctorDifference,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.fst_apply,
      Box.residualHom_apply]
    abel
  have hh1 : U.edgeInner (grad w) (F+U.streamOp κ F)=U.edgeInner (grad w) r := by
    rw [hr,U.edgeInner_add_right,hflux,add_zero]
  have hh2 : U.edgeInner (grad w) (grad h+U.streamOp κ (grad h))=
      -2*U.edgeInner (grad w) B := by
    have hD (x : Site 3) (hx : x∈U.interior) :
        U.adjDiv (grad h+U.streamOp κ (grad h)) x=
          ∑ j : Axis,v x j*(h (x+unit j)-h (x-unit j)) := by
      have hh := hgen h x hx
      rw [hL x hx] at hh
      linarith only [hh]
    have hB (x : Site 3) (hx : x∈U.interior) :
        U.adjDiv B x= -(1/2)*(∑ j : Axis,v x j*(h (x+unit j)-h (x-unit j))) := by
      rw [U.adjDiv_interior hx]
      exact adjDivFull_edgeMeanFull v hv h x
    have hD' (x : Site 3) (hx : x∈U.interior) :
        U.adjDiv (grad h+U.streamOp κ (grad h)+(B+B)) x=0 := by
      rw [U.adjDiv_add (grad h+U.streamOp κ (grad h)) (B+B),U.adjDiv_add B B,hD x hx,hB x hx]
      ring
    have hh := U.edgeInner_grad_eq_zero_of_adjDiv_interior hD' hw
    rw [U.edgeInner_comm,U.edgeInner_add_right (grad w) (grad h+U.streamOp κ (grad h)) (B+B),
      U.edgeInner_add_right (grad w) B B] at hh
    linarith only [hh]
  have hE : U.edgeInner (grad w) (grad w)=U.edgeInner (grad w) (r+(2:ℝ) • B) := by
    rw [hFw,U.streamOp_add,U.edgeInner_add_right,U.edgeInner_add_right,U.edgeInner_add_right,
      U.edgeInner_streamOp_self,zero_add] at hh1
    rw [U.edgeInner_add_right] at hh2
    rw [U.edgeInner_add_right,U.edgeInner_smul_right]
    linarith only [hh1,hh2]
  have hEn : U.edgeInner (grad w) (grad w)≤U.edgeInner (r+(2:ℝ) • B) (r+(2:ℝ) • B) := by
    have hh := U.edgeInner_self_nonneg (grad w-(r+(2:ℝ) • B))
    rw [U.edgeInner_sub_left,U.edgeInner_sub_right,U.edgeInner_sub_right,
      U.edgeInner_comm (r+(2:ℝ) • B) (grad w),← hE] at hh
    linarith only [hh]
  have hr2 : U.edgeInner r r≤2*S*Δ := by
    have hp (j : Axis) (hj : dfix≤j.val) : P.1 j=0 := by
      have hji : j≠i := fun he=>by subst j; omega
      simp [P,Pi.single_apply,hji,Ne.symm hji]
    have hp2 : (∑ j : Axis,P.1 j^2)=1 := by simp [P,Pi.single_apply]
    have hh (e : Site 3×Axis) (he : e∈U.edges) := U.physical_corrector_difference_sq_le hsize hU κ hS P.1 hp he
    have hle (e : Site 3×Axis) (he : e∈U.edges) : r e.1 e.2^2≤
        2*S*U.localDefectDensity hU κ (lineWeights dfix S 1) e.1 e.2 := by
      have hh' := hh e he
      rw [hp2,mul_one] at hh'
      exact hh'
    dsimp only [Δ]
    unfold Box.edgeInner
    rw [← mul_div_assoc,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun e he=>?_
    have h := mul_le_mul_of_nonneg_left (hle e he) (U.edgeWeight_pos e.1 e.2).le
    nlinarith only [h]
  have hB2 : U.edgeInner B B≤3*((R:ℝ)*V)^2 := by
    let C := constField (fun _ : Axis=>(R:ℝ)*V)
    have hle (e : Site 3×Axis) (he : e∈U.edges) : |B e.1 e.2|≤(R:ℝ)*V := by
      obtain ⟨h0,h1⟩ := U.mem_edges.mp he
      rw [show B e.1 e.2=v e.1 e.2*edgeAvg h e.1 e.2 from rfl,abs_mul,mul_comm]
      have hh : |edgeAvg h e.1 e.2|≤(R:ℝ) := by
        have hl := hhr _ h0
        have hu := hhr _ h1
        rw [edgeAvg,abs_of_nonneg (div_nonneg (add_nonneg hl.1 hu.1) (by norm_num : 0≤(2:ℝ)))]
        linarith only [hl.2,hu.2]
      exact mul_le_mul hh (hbound _ h0 _) (abs_nonneg _) (Nat.cast_nonneg _)
    calc
      _ ≤ U.edgeInner C C := by
        unfold Box.edgeInner
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        refine Finset.sum_le_sum fun e he=>?_
        have hh := pow_le_pow_left₀ (abs_nonneg _) (hle e he) 2
        rw [sq_abs] at hh
        have hh' := mul_le_mul_of_nonneg_left hh (U.edgeWeight_pos e.1 e.2).le
        change U.edgeWeight e.1 e.2*B e.1 e.2*B e.1 e.2≤U.edgeWeight e.1 e.2*((R:ℝ)*V)*((R:ℝ)*V)
        nlinarith only [hh']
      _ = _ := by rw [show C=constField (fun _ : Axis=>(R:ℝ)*V) from rfl,U.edgeInner_constField_self hsize]; simp [Axis]
  have hE2 : U.edgeInner (grad w) (grad w)≤4*S*Δ+24*((R:ℝ)*V)^2 := by
    have hh := U.edgeInner_add_self_young 1 zero_lt_one r ((2:ℝ) • B)
    rw [U.edgeInner_smul_left,U.edgeInner_smul_right] at hh
    norm_num at hh
    linarith only [hEn,hh,hr2,hB2]
  have hp := U.inner_self_le_poincare i hw
  have hR1 : (1:ℝ)≤(R:ℝ) := by exact_mod_cast hR
  have hp' : U.inner w w≤2*(R:ℝ)^2*U.edgeInner (grad w) (grad w) := by
    refine hp.trans ?_
    change (R:ℝ)*((R:ℝ)+1)*U.edgeInner (grad w) (grad w)≤_
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hR1,mul_le_mul_of_nonneg_left hR1 (Nat.cast_nonneg R)])
      (U.edgeInner_self_nonneg _)
  have hdist : U.inner (h-ℓ) (h-ℓ)≤(R:ℝ)^2 := U.inner_self_le_of_abs_le hsize (fun x hx=>by
    have h0 := hℓ x hx
    have h1 := hhr x hx
    rw [Pi.sub_apply,abs_le]
    constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2])
  have hsum := U.inner_add_self_le w (h-ℓ)
  have he : w+(h-ℓ)=u := by dsimp only [w]; abel
  rw [he] at hsum
  calc
    U.inner u u ≤ 2*(2*(R:ℝ)^2*(4*S*Δ+24*((R:ℝ)*V)^2))+2*(R:ℝ)^2 := by
      refine hsum.trans ?_
      gcongr
      exact hp'.trans (mul_le_mul_of_nonneg_left hE2 (by positivity))
    _ = _ := by ring

end Discrete.Box
end OrientedLines

