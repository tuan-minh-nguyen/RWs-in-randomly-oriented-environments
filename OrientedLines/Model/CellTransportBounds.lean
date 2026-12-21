module

public import OrientedLines.Model.ShiftedTransport
public import OrientedLines.Model.DyadicPotentialMoment

/-! # Cell moment bounds for the low-frequency correction current -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


namespace Discrete.Box
variable (U : Box 3)

/-- The average of the fourth power of an endpoint average is bounded by
the corresponding vertex average. -/
theorem edgeMean_four_midpoint_le (hsize : ∀ j,0<U.size j) (u : Site 3→ℝ) (j : Axis) :
    U.edgeMean (fun x i=>edgeAvg u x i ^ 4) j≤U.inner (fun x=>u x^2) (fun x=>u x^2) := by
  have hh : U.edgeMean (fun x i=>edgeAvg u x i ^ 4) j≤U.edgeMean (edgeAvg (fun x=>u x^4)) j := by
    apply U.edgeMean_mono
    intro x hx
    unfold edgeAvg
    have h1 : ((u x+u (x+unit j))/2)^2≤(u x^2+u (x+unit j)^2)/2 := by
      nlinarith only [sq_nonneg (u x-u (x+unit j))]
    have h2 : ((u x^2+u (x+unit j)^2)/2)^2≤(u x^4+u (x+unit j)^4)/2 := by
      nlinarith only [sq_nonneg (u x^2-u (x+unit j)^2)]
    have h := (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans h2
    simpa only [←pow_mul,show (2*2:ℕ)=4 by decide] using h
  rw [U.edgeMean_edgeAvg_eq_inner hsize] at hh
  refine hh.trans_eq ?_
  unfold inner
  congr 1
  exact sum_congr rfl fun x _=>by simp only [Pi.one_apply,mul_one]; ring

/-- The cell transport square is bounded by the potential square times the
uniform squared drift. -/
theorem cellTransport_sq_le (hsize : ∀ j,0<U.size j)
    (u : Site 3→ℝ) (v : Site 3→Axis→ℝ) (V : ℝ) (hV : 0≤V)
    (hv : ∀ x∈U.vertices,∀ j,|v x j|≤V) :
    U.edgeInner (fun _ _=>1) (fun x j=>(-v x j*edgeAvg u x j)^2)≤3*V^2*U.inner u u := by
  let F := fun x j=>(-v x j*edgeAvg u x j)^2
  change U.edgeInner (constField 1) F≤_
  rw [U.edgeInner_comm,U.edgeInner_constField]
  simp only [Pi.one_apply,one_mul]
  have h (j : Axis) : U.edgeMean F j≤V^2*U.inner u u := by
    have hh : U.edgeMean F j≤U.edgeMean (fun x i=>V^2*(edgeAvg u x i)^2) j := by
      apply U.edgeMean_mono
      intro x hx
      dsimp only [F]
      rw [mul_pow,neg_sq]
      exact mul_le_mul_of_nonneg_right
        (by rw [←sq_abs (v x j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hv x (U.mem_edgeSet_iff.mp hx).1 j) 2) (sq_nonneg _)
    rw [U.edgeMean_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (U.edgeMean_sq_midpoint_le hsize u j) (sq_nonneg V))
  refine (sum_le_sum fun j _=>h j).trans_eq ?_
  simp [Axis]
  ring

/-- The fourth-power analogue. -/
theorem cellTransport_four_le (hsize : ∀ j,0<U.size j)
    (u : Site 3→ℝ) (v : Site 3→Axis→ℝ) (V : ℝ) (hV : 0≤V)
    (hv : ∀ x∈U.vertices,∀ j,|v x j|≤V) :
    U.edgeInner (fun _ _=>1) (fun x j=>(-v x j*edgeAvg u x j)^4)≤
      3*V^4*U.inner (fun x=>u x^2) (fun x=>u x^2) := by
  let F := fun x j=>(-v x j*edgeAvg u x j)^4
  change U.edgeInner (constField 1) F≤_
  rw [U.edgeInner_comm,U.edgeInner_constField]
  simp only [Pi.one_apply,one_mul]
  have h (j : Axis) : U.edgeMean F j≤V^4*U.inner (fun x=>u x^2) (fun x=>u x^2) := by
    have hh : U.edgeMean F j≤U.edgeMean (fun x i=>V^4*(edgeAvg u x i)^4) j := by
      apply U.edgeMean_mono
      intro x hx
      dsimp only [F]
      rw [mul_pow,show (-v x j)^4=|v x j|^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,neg_sq,sq_abs]]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hv x (U.mem_edgeSet_iff.mp hx).1 j) 4) (by positivity)
    rw [U.edgeMean_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (U.edgeMean_four_midpoint_le hsize u j) (by positivity))
  refine (sum_le_sum fun j _=>h j).trans_eq ?_
  simp [Axis]
  ring

/-- The fourth moment in a cube follows from the zero-boundary Poincaré
and Sobolev inequalities, with a constant independent of its side length. -/
theorem cube_zeroBoundary_four_le (R : ℕ) (hR : 0<R) (hs : ∀ i,U.size i=R)
    (u : Site 3→ℝ) (hu : u∈U.zeroBoundary) :
    U.inner (fun x=>u x^2) (fun x=>u x^2)≤
      20000*(R:ℝ)^4*(U.edgeInner (grad u) (grad u))^2 := by
  let E := U.edgeInner (grad u) (grad u)
  let A := U.inner u u
  let B := U.inner (fun x=>u x^3) (fun x=>u x^3)
  let Q := U.inner (fun x=>u x^2) (fun x=>u x^2)
  have hE : 0≤E := U.edgeInner_self_nonneg _
  have hA : 0≤A := U.inner_self_nonneg _
  have hB : 0≤B := U.inner_self_nonneg _
  have hQ : 0≤Q := U.inner_self_nonneg _
  have hR1 : 1≤(R:ℝ) := by exact_mod_cast (show 1≤R by omega)
  have hP : A≤2*(R:ℝ)^2*E := by
    have h := U.inner_self_le_poincare 0 hu
    rw [hs 0] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hR1,sq_nonneg ((R:ℝ)-1)]) hE)
  have hB' : B≤(544*(R:ℝ)^2*E)^3 := by
    have h := U.cube_sobolev R hR hs u
    have he : B=U.inner (fun x=>u x^6) (fun _=>1) := by
      unfold B inner
      congr 1
      exact sum_congr rfl fun x _=>by ring
    rw [←he] at h
    refine h.trans (pow_le_pow_left₀ (add_nonneg (mul_nonneg (by norm_num) hA) (mul_nonneg (by positivity) hE)) ?_ 3)
    change 16*A+512*(R:ℝ)^2*E≤_
    linarith only [mul_le_mul_of_nonneg_left hP (by norm_num : 0≤(16:ℝ))]
  have hQ' : Q≤Real.sqrt A*Real.sqrt B := by
    have h := U.abs_inner_le_sqrt u (fun x=>u x^3)
    have he : U.inner u (fun x=>u x^3)=Q := by
      unfold Q inner
      congr 1
      exact sum_congr rfl fun x _=>by ring
    rw [he,abs_of_nonneg hQ] at h
    exact h
  have hQs : Q^2≤A*B := by
    have hh := pow_le_pow_left₀ hQ hQ' 2
    rwa [mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB] at hh
  have hh := hQs.trans (mul_le_mul hP hB' hB (by positivity : 0≤2*(R:ℝ)^2*E))
  have hbound : Q^2≤(20000*(R:ℝ)^4*E^2)^2 := by
    refine hh.trans ?_
    have hc : (2:ℝ)*544^3≤20000^2 := by norm_num
    calc
      _ = (2*544^3)*((R:ℝ)^8*E^4) := by ring
      _ ≤ 20000^2*((R:ℝ)^8*E^4) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  exact (sq_le_sq₀ hQ (by positivity)).mp hbound

end Discrete.Box
end OrientedLines

