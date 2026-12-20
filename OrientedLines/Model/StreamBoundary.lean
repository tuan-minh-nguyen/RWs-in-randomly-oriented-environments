module

public import OrientedLines.Discrete.FreeDirection
public import OrientedLines.Model.StationaryBoundary

/-!
# The boundary error for a finite-cell stream

We retain the plaquettes belonging to the cell, compare their weights to the
edge weights, and bound the expected squared difference from the full-lattice
stream on constant fields. We then combine this comparison with (bdry) to bound
the gradient projection for each band represented by transverse multipliers.
-/

@[expose] public section

namespace OrientedLines.Discrete
open Finset MeasureTheory Filter
open scoped ENNReal NNReal

variable {d : ℕ}

theorem streamFull_constField_eq_sum (κ : Site d → Fin d → Fin d → ℝ)
    (p : Fin d → ℝ) (x : Site d) (i : Fin d) :
    streamFull κ (constField p) x i =
      ∑ j, (κ x i j+κ (x-unit j) i j)*p j/2 := by
  rw [streamFull,Finset.sum_div]
  exact Finset.sum_congr rfl fun j _=>by simp [constField]; ring

namespace Box
variable (U : Box d)

theorem plaquetteWeight_swap (x : Site d) (i j : Fin d) :
    U.plaquetteWeight x j i = U.plaquetteWeight x i j := by
  unfold plaquetteWeight
  rw [Finset.pair_comm]

/-- The plaquette weight when the plaquette belongs to the cube, and zero otherwise. -/
noncomputable def retainedPlaquetteWeight (x : Site d) (i j : Fin d) : ℝ :=
  if (x,i,j) ∈ U.plaquettes ∨ (x,j,i) ∈ U.plaquettes then U.plaquetteWeight x i j else 0

theorem retainedPlaquetteWeight_nonneg (x : Site d) (i j : Fin d) :
    0≤U.retainedPlaquetteWeight x i j := by
  unfold retainedPlaquetteWeight
  split
  · exact prod_nonneg fun k _=>(U.faceWeight_pos x k).le
  · exact le_rfl

theorem retainedPlaquetteWeight_le (x : Site d) (i j : Fin d) :
    U.retainedPlaquetteWeight x i j ≤ 2*U.edgeWeight x i := by
  unfold retainedPlaquetteWeight
  split
  · rename_i h
    have hij : i≠j := by
      rcases h with h|h
      · exact ne_of_lt (U.mem_plaquettes.1 h).2.1
      · exact ne_of_gt (U.mem_plaquettes.1 h).2.1
    exact U.plaquetteWeight_le hij
  · positivity [U.edgeWeight_pos x i]

theorem retainedPlaquetteWeight_sub_le (x : Site d) (i j : Fin d) :
    U.retainedPlaquetteWeight (x-unit j) i j ≤ 2*U.edgeWeight x i := by
  unfold retainedPlaquetteWeight
  split
  · rename_i h
    have hij : i≠j := by
      rcases h with h|h
      · exact ne_of_lt (U.mem_plaquettes.1 h).2.1
      · exact ne_of_gt (U.mem_plaquettes.1 h).2.1
    rw [U.plaquetteWeight_sub_unit x (Or.inr rfl)]
    exact U.plaquetteWeight_le hij
  · positivity [U.edgeWeight_pos x i]

theorem streamOp_constField_eq_weighted_sum (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ x i j,κ x i j = -κ x j i) (p : Fin d → ℝ) (x : Site d) (i : Fin d) :
    U.streamOp κ (constField p) x i =
      ∑ j, (U.retainedPlaquetteWeight x i j*κ x i j+
        U.retainedPlaquetteWeight (x-unit j) i j*κ (x-unit j) i j)*p j/(2*U.edgeWeight x i) := by
  classical
  rw [streamOp,U.streamNum_eq_sum]
  simp only [faceA_constField,faceB_constField,Finset.sum_filter]
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hh (z : Site d) :
      (if (z,i,j)∈U.plaquettes then U.plaquetteWeight z i j*κ z i j*p j/2 else 0)-
      (if (z,j,i)∈U.plaquettes then U.plaquetteWeight z j i*κ z j i*p j/2 else 0) =
      U.retainedPlaquetteWeight z i j*κ z i j*p j/2 := by
    rw [U.plaquetteWeight_swap z i j,hκ z j i,retainedPlaquetteWeight]
    by_cases ha : (z,i,j)∈U.plaquettes
    · have hb : (z,j,i)∉U.plaquettes := fun hb =>
        (not_lt_of_gt (U.mem_plaquettes.1 ha).2.1) (U.mem_plaquettes.1 hb).2.1
      simp [ha,hb]
    · by_cases hb : (z,j,i)∈U.plaquettes
      · simp [ha,hb]; ring
      · simp [ha,hb]
  have hregroup (a b c e : ℝ) : a+b-c-e = (a-c)+(b-e) := by ring
  rw [hregroup,hh x,hh (x-unit j)]
  ring

/-- The two weights multiplying a plaquette entry in the constant-field stream. -/
noncomputable def streamWeight (x y : Site d) (i j : Fin d) : ℝ :=
  U.retainedPlaquetteWeight y i j/(2*U.edgeWeight x i)

theorem streamWeight_self_mem_Icc (x : Site d) (i j : Fin d) :
    U.streamWeight x x i j ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨div_nonneg (U.retainedPlaquetteWeight_nonneg x i j) (by positivity [U.edgeWeight_pos x i]),
    (div_le_one (by positivity [U.edgeWeight_pos x i])).2 (U.retainedPlaquetteWeight_le x i j)⟩

theorem streamWeight_sub_mem_Icc (x : Site d) (i j : Fin d) :
    U.streamWeight x (x-unit j) i j ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨div_nonneg (U.retainedPlaquetteWeight_nonneg _ _ _) (by positivity [U.edgeWeight_pos x i]),
    (div_le_one (by positivity [U.edgeWeight_pos x i])).2 (U.retainedPlaquetteWeight_sub_le x i j)⟩

theorem streamOp_constField_sub_streamFull (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ x i j,κ x i j = -κ x j i) (p : Fin d → ℝ) (x : Site d) (i : Fin d) :
    U.streamOp κ (constField p) x i-streamFull κ (constField p) x i =
      ∑ j, ((U.streamWeight x x i j-1/2)*κ x i j*p j+
        (U.streamWeight x (x-unit j) i j-1/2)*κ (x-unit j) i j*p j) := by
  rw [U.streamOp_constField_eq_weighted_sum κ hκ,streamFull_constField_eq_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold streamWeight
  ring

theorem sq_streamOp_constField_sub_streamFull_le (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ x i j,κ x i j = -κ x j i) (p : Fin d → ℝ) (x : Site d) (i : Fin d) :
    (U.streamOp κ (constField p) x i-streamFull κ (constField p) x i)^2 ≤
      2*d * ∑ j,(p j)^2*((κ x i j)^2+(κ (x-unit j) i j)^2) := by
  rw [U.streamOp_constField_sub_streamFull κ hκ]
  let a := fun j => (U.streamWeight x x i j-1/2)*κ x i j*p j
  let b := fun j => (U.streamWeight x (x-unit j) i j-1/2)*κ (x-unit j) i j*p j
  have hcs := sq_sum_le_card_mul_sum_sq (s:= (univ : Finset (Fin d))) (f:=fun j=>a j+b j)
  simp only [card_univ,Fintype.card_fin] at hcs
  change (∑ j,(a j+b j))^2≤_
  refine hcs.trans ?_
  have hterm (j : Fin d) : (a j+b j)^2≤2*(p j)^2*((κ x i j)^2+(κ (x-unit j) i j)^2) := by
    have hwa := U.streamWeight_self_mem_Icc x i j
    have hwb := U.streamWeight_sub_mem_Icc x i j
    have ha : (U.streamWeight x x i j-1/2)^2≤1 := by
      nlinarith only [mul_nonneg hwa.1 (sub_nonneg.mpr hwa.2)]
    have hb : (U.streamWeight x (x-unit j) i j-1/2)^2≤1 := by
      nlinarith only [mul_nonneg hwb.1 (sub_nonneg.mpr hwb.2)]
    have ha' : (a j)^2≤(p j)^2*(κ x i j)^2 := by
      dsimp [a]
      rw [mul_pow,mul_pow]
      calc
        _ ≤ 1*(κ x i j)^2*(p j)^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (sq_nonneg _)) (sq_nonneg _)
        _ = _ := by ring
    have hb' : (b j)^2≤(p j)^2*(κ (x-unit j) i j)^2 := by
      dsimp [b]
      rw [mul_pow,mul_pow]
      calc
        _ ≤ 1*(κ (x-unit j) i j)^2*(p j)^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) (sq_nonneg _)
        _ = _ := by ring
    nlinarith [sq_nonneg (a j-b j)]
  calc
    _ ≤ (d:ℝ)*(∑ j,2*(p j)^2*((κ x i j)^2+(κ (x-unit j) i j)^2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _=>hterm j) (by positivity)
    _ = _ := by simp_rw [mul_assoc (2:ℝ)]; rw [←Finset.mul_sum]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem memLp_streamOp_constField_sub_streamFull (κ : Ω → Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ ω x i j,κ ω x i j = -κ ω x j i)
    (hK : ∀ x i j, MemLp (fun ω=>κ ω x i j) 2 μ)
    (p : Fin d → ℝ) (x : Site d) (i : Fin d) :
    MemLp (fun ω=> U.streamOp (κ ω) (constField p) x i-streamFull (κ ω) (constField p) x i) 2 μ := by
  simp_rw [fun ω=>U.streamOp_constField_sub_streamFull (κ ω) (hκ ω) p x i]
  exact memLp_finsetSum _ fun j _=>
    (((hK x i j).const_mul _).mul_const _).add (((hK (x-unit j) i j).const_mul _).mul_const _)

theorem integral_sq_streamOp_constField_sub_streamFull_le
    (κ : Ω → Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ ω x i j,κ ω x i j = -κ ω x j i)
    (hK : ∀ x i j, MemLp (fun ω=>κ ω x i j) 2 μ)
    (hstat : ∀ x i j, (∫ ω,(κ ω x i j)^2 ∂μ)=(∫ ω,(κ ω 0 i j)^2 ∂μ))
    (p : Fin d → ℝ) (x : Site d) (i : Fin d) :
    (∫ ω, (U.streamOp (κ ω) (constField p) x i-streamFull (κ ω) (constField p) x i)^2 ∂μ)≤
      4*d*∑ j,(p j)^2*(∫ ω,(κ ω 0 i j)^2 ∂μ) := by
  have hK2 (x : Site d) (i j : Fin d) : Integrable (fun ω=>(κ ω x i j)^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using (hK x i j).integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hI : Integrable (fun ω=>(U.streamOp (κ ω) (constField p) x i-
      streamFull (κ ω) (constField p) x i)^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (U.memLp_streamOp_constField_sub_streamFull κ hκ hK p x i).integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hJ (j : Fin d) : Integrable (fun ω=>(p j)^2*((κ ω x i j)^2+(κ ω (x-unit j) i j)^2)) μ :=
    ((hK2 x i j).add (hK2 (x-unit j) i j)).const_mul _
  refine (integral_mono hI ((integrable_finsetSum _ fun j _=>hJ j).const_mul (2*d))
    (fun ω=>U.sq_streamOp_constField_sub_streamFull_le (κ ω) (hκ ω) p x i)).trans_eq ?_
  rw [integral_const_mul,integral_finsetSum _ (fun j _=>hJ j)]
  have hj (j : Fin d) :
      (∫ ω, (p j)^2*((κ ω x i j)^2+(κ ω (x-unit j) i j)^2) ∂μ)=
        2*((p j)^2*(∫ ω,(κ ω 0 i j)^2 ∂μ)) := by
    rw [integral_const_mul,integral_add (hK2 x i j) (hK2 (x-unit j) i j),hstat x i j,hstat (x-unit j) i j]
    ring
  rw [Finset.sum_congr rfl (fun j _=>hj j),← Finset.mul_sum]
  ring


theorem memLp_streamFull_constField (κ : Ω → Site d → Fin d → Fin d → ℝ)
    (hK : ∀ x i j, MemLp (fun ω=>κ ω x i j) 2 μ)
    (p : Fin d → ℝ) (x : Site d) (i : Fin d) :
    MemLp (fun ω=>streamFull (κ ω) (constField p) x i) 2 μ := by
  simp_rw [streamFull_constField_eq_sum]
  apply memLp_finsetSum
  intro j _
  simpa only [div_eq_mul_inv,Pi.add_apply] using
    ((((hK x i j).add (hK (x-unit j) i j)).mul_const (p j)).mul_const ((2:ℝ)⁻¹))

theorem integral_sq_streamFull_constField_le
    (κ : Ω → Site d → Fin d → Fin d → ℝ)
    (hK : ∀ x i j, MemLp (fun ω=>κ ω x i j) 2 μ)
    (hstat : ∀ x i j,(∫ ω,(κ ω x i j)^2 ∂μ)=(∫ ω,(κ ω 0 i j)^2 ∂μ))
    (p : Fin d → ℝ) (x : Site d) (i : Fin d) :
    (∫ ω,(streamFull (κ ω) (constField p) x i)^2 ∂μ)≤
      d*∑ j,(p j)^2*(∫ ω,(κ ω 0 i j)^2 ∂μ) := by
  have hK2 (x : Site d) (i j : Fin d) : Integrable (fun ω=>(κ ω x i j)^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using (hK x i j).integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hI : Integrable (fun ω=>(streamFull (κ ω) (constField p) x i)^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (memLp_streamFull_constField κ hK p x i).integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hJ (j : Fin d) : Integrable (fun ω=>(p j)^2*((κ ω x i j)^2+(κ ω (x-unit j) i j)^2)/2) μ :=
    (((hK2 x i j).add (hK2 (x-unit j) i j)).const_mul _).div_const _
  refine (integral_mono hI ((integrable_finsetSum (univ : Finset (Fin d)) fun j _=>hJ j).const_mul (d:ℝ)) (fun ω=>?_)).trans_eq ?_
  · rw [streamFull_constField_eq_sum]
    have hh := sq_sum_le_card_mul_sum_sq (s:= (univ : Finset (Fin d)))
      (f:=fun j=>(κ ω x i j+κ ω (x-unit j) i j)*p j/2)
    simp only [card_univ,Fintype.card_fin] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _=>?_) (by positivity))
    nlinarith [sq_nonneg ((κ ω x i j-κ ω (x-unit j) i j)*p j)]
  · rw [integral_const_mul,integral_finsetSum _ (fun j _=>hJ j)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_div,integral_const_mul,integral_add (hK2 x i j) (hK2 (x-unit j) i j),
      hstat x i j,hstat (x-unit j) i j]
    ring

end Box

namespace Box
variable (U : Box 3) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem streamOp_constField_sub_streamFull_eq_zero_of_notMem_boundaryStrip
    (κ : Site 3 → Fin 3 → Fin 3 → ℝ) (hκ : ∀ x i j,κ x i j = -κ x j i)
    (p : Fin 3 → ℝ) (e : Site 3 × Fin 3) (he : e∈U.edges) (hne : e∉U.boundaryStripEdges 1) :
    U.streamOp κ (constField p) e.1 e.2-streamFull κ (constField p) e.1 e.2=0 := by
  apply sub_eq_zero.mpr
  have hx : e.1 ∈ U.interior := by
    rw [U.mem_interior]
    intro i
    constructor
    · by_contra! h
      exact hne (mem_filter.2 ⟨he,⟨i,Or.inl (by omega)⟩⟩)
    · by_contra! h
      exact hne (mem_filter.2 ⟨he,⟨i,Or.inr (by omega)⟩⟩)
  exact U.streamOp_eq_streamFull_of_interior hx e.2 (Or.inl rfl) κ hκ _

/-- The weighted cell stream differs from the full-lattice stream by an expected
squared norm of order the reciprocal side length. -/
theorem integral_edgeInner_streamOp_constField_sub_streamFull_le (n : ℕ)
    (hn : ∀ i,U.size i=n) (hn₀ : 0<n)
    (κ : Ω → Site 3 → Fin 3 → Fin 3 → ℝ)
    (hκ : ∀ ω x i j,κ ω x i j = -κ ω x j i)
    (hK : ∀ x i j, MemLp (fun ω=>κ ω x i j) 2 μ)
    (hstat : ∀ x i j,(∫ ω,(κ ω x i j)^2 ∂μ)=(∫ ω,(κ ω 0 i j)^2 ∂μ))
    (p : Fin 3 → ℝ) :
    let F := fun ω=> U.streamOp (κ ω) (constField p)-streamFull (κ ω) (constField p)
    (∫ ω,U.edgeInner (F ω) (F ω) ∂μ)≤
      1728/(n:ℝ)*∑ i,∑ j,(p j)^2*(∫ ω,(κ ω 0 i j)^2 ∂μ) := by
  dsimp only
  let F := fun ω=> U.streamOp (κ ω) (constField p)-streamFull (κ ω) (constField p)
  let S := ∑ i,∑ j,(p j)^2*(∫ ω,(κ ω 0 i j)^2 ∂μ)
  have hS (i : Fin 3) : 0≤∑ j,(p j)^2*(∫ ω,(κ ω 0 i j)^2 ∂μ) :=
    Finset.sum_nonneg fun j _=>mul_nonneg (sq_nonneg _) (integral_nonneg fun _=>sq_nonneg _)
  have hS₀ : 0≤S := Finset.sum_nonneg fun i _=>hS i
  have hI (e : Site 3 × Fin 3) : Integrable (fun ω=>(F ω e.1 e.2)^2) μ := by
    simpa only [F,Pi.sub_apply,Real.norm_eq_abs,sq_abs] using
      (U.memLp_streamOp_constField_sub_streamFull κ hκ hK p e.1 e.2).integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hzero (e : Site 3 × Fin 3) (he : e∈U.edges) (hne : e∉U.boundaryStripEdges 1) :
      ∀ᵐ ω ∂μ,F ω e.1 e.2=0 :=
    Eventually.of_forall fun ω=>U.streamOp_constField_sub_streamFull_eq_zero_of_notMem_boundaryStrip (κ ω) (hκ ω) p e he hne
  have hbd (e : Site 3 × Fin 3) : (∫ ω,(F ω e.1 e.2)^2 ∂μ)≤(Real.sqrt (12*S))^2 := by
    rw [Real.sq_sqrt (by positivity)]
    have hh := U.integral_sq_streamOp_constField_sub_streamFull_le κ hκ hK hstat p e.1 e.2
    norm_num at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _=>hS i) (mem_univ e.2)) (by norm_num : (0:ℝ)≤12))
  have hh := (U.integral_edgeInner_boundaryStrip_le n 1 hn hn₀ F (Real.sqrt (12*S))
    (fun e _=>hI e) hzero (fun e _=>hbd e)).2
  rw [Real.sq_sqrt (by positivity)] at hh
  change (∫ ω,U.edgeInner (F ω) (F ω) ∂μ)≤1728/(n:ℝ)*S
  refine hh.trans_eq ?_
  ring

end Box
end OrientedLines.Discrete

namespace OrientedLines
open Discrete MeasureTheory Filter Finset Analysis
open scoped ENNReal NNReal
variable {dfix : ℕ}
local notation "μ" => environmentLaw dfix
local notation "L" => EnvL2 dfix
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem integral_projected_streamOp_le_of_streamFull (U : Box 3)
    (κ : Environment dfix → Site 3 → Axis → Axis → ℝ)
    (hκ : ∀ ω x i j,κ ω x i j = -κ ω x j i)
    (hK : ∀ x i j, MemLp (fun ω=>κ ω x i j) 2 μ)
    (p : Axis → ℝ) (V : Axis → L)
    (hV : ∀ x i, ∀ᵐ ω ∂μ,streamFull (κ ω) (constField p) x i = V i (translate x ω))
    (n : ℕ) (hn : ∀ i,U.size i=n) (hn₀ : 0<n)
    (hstat : ∀ x i j,(∫ ω,(κ ω x i j)^2 ∂μ)=(∫ ω,(κ ω 0 i j)^2 ∂μ)) :
    (∫ ω, ‖U.gradientProjection (U.weightedEdgeRestrict (U.streamOp (κ ω) (constField p)))‖^2 ∂μ)≤
      2*(∫ ω,‖U.gradientProjection (U.weightedEdgeRestrict (fun x i=>V i (translate x ω)))‖^2 ∂μ)+
      3456/(n:ℝ)*∑ i,∑ j,(p j)^2*(∫ ω,(κ ω 0 i j)^2 ∂μ) := by
  let F := fun ω=>U.streamOp (κ ω) (constField p)
  let G := fun ω=>streamFull (κ ω) (constField p)
  let P := fun H : Environment dfix → Site 3 → Axis → ℝ =>
    fun ω=>‖U.gradientProjection (U.weightedEdgeRestrict (H ω))‖^2
  let E := fun ω=>U.edgeInner (F ω-G ω) (F ω-G ω)
  have hM (x : Site 3) (i : Axis) : MemLp (fun ω=>G ω x i) 2 μ :=
    Box.memLp_streamFull_constField κ hK p x i
  have hF (x : Site 3) (i : Axis) : MemLp (fun ω=>F ω x i) 2 μ := by
    have hh := (U.memLp_streamOp_constField_sub_streamFull κ hκ hK p x i).add (hM x i)
    apply (memLp_congr_ae ?_).mp hh
    exact Eventually.of_forall fun ω=>by simp [F,G,Pi.add_apply]
  have hP (H : Environment dfix → Site 3 → Axis → ℝ)
      (hH : ∀ x i, MemLp (fun ω=>H ω x i) 2 μ) : Integrable (P H) μ := by
    have hI (e : Site 3 × Axis) : Integrable (fun ω=>U.edgeWeight e.1 e.2*(H ω e.1 e.2)^2) μ :=
      (by simpa only [Real.norm_eq_abs,sq_abs] using
        (hH e.1 e.2).integrable_norm_pow (by decide : (2:ℕ)≠0) : Integrable (fun ω=>(H ω e.1 e.2)^2) μ).const_mul _
    have hE : Integrable (fun ω=>U.edgeInner (H ω) (H ω)) μ := by
      have hh := (integrable_finsetSum U.edges (fun e _=>hI e)).div_const (U.volume:ℝ)
      apply hh.congr
      exact Eventually.of_forall fun ω=>by
        simp only [Box.edgeInner]
        congr 1
        exact Finset.sum_congr rfl fun e _=>by ring
    have hme := aestronglyMeasurable_weightedEdgeRestrict U H (fun x i=>(hH x i).1)
    apply hE.mono' ((U.gradientProjection.continuous.comp_aestronglyMeasurable hme).norm.pow 2)
    exact Eventually.of_forall fun ω=>by
      dsimp [P]
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa using U.norm_gradientProjection_le_of_solZero (H ω) 0 U.solZero.zero_mem
  have hEint : Integrable E μ := by
    have hI (e : Site 3 × Axis) : Integrable (fun ω=>(F ω e.1 e.2-G ω e.1 e.2)^2) μ := by
      simpa only [Real.norm_eq_abs,sq_abs] using
        (U.memLp_streamOp_constField_sub_streamFull κ hκ hK p e.1 e.2).integrable_norm_pow (by decide : (2:ℕ)≠0)
    have hJ (e : Site 3 × Axis) : Integrable (fun ω=>U.edgeWeight e.1 e.2*(F ω e.1 e.2-G ω e.1 e.2)^2) μ :=
      (hI e).const_mul _
    apply ((integrable_finsetSum U.edges (fun e _=>hJ e)).div_const (U.volume:ℝ)).congr
    exact Eventually.of_forall fun ω=>by
      dsimp [E]
      unfold Box.edgeInner
      congr 1
      exact Finset.sum_congr rfl fun e _=>by simp only [Pi.sub_apply]; ring
  have hlo (ω : Environment dfix) : P F ω≤2*P G ω+2*E ω := by
    have hnorm := norm_add_le (U.gradientProjection (U.weightedEdgeRestrict (G ω)))
      (U.gradientProjection (U.weightedEdgeRestrict (F ω-G ω)))
    have he : U.gradientProjection (U.weightedEdgeRestrict (G ω))+
      U.gradientProjection (U.weightedEdgeRestrict (F ω-G ω)) =
      U.gradientProjection (U.weightedEdgeRestrict (F ω)) := by rw [map_sub,map_sub,add_sub_cancel]
    rw [he] at hnorm
    dsimp [P,E]
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm
    have hproj := U.norm_gradientProjection_le_of_solZero (F ω-G ω) 0 U.solZero.zero_mem
    simp only [sub_zero] at hproj
    nlinarith only [hsq,hproj,sq_nonneg (‖U.gradientProjection (U.weightedEdgeRestrict (G ω))‖-
      ‖U.gradientProjection (U.weightedEdgeRestrict (F ω-G ω))‖)]
  have hi := integral_mono (hP F hF) (((hP G hM).const_mul 2).add (hEint.const_mul 2)) hlo
  change (∫ ω,P F ω ∂μ)≤∫ ω,2*P G ω+2*E ω ∂μ at hi
  rw [integral_add ((hP G hM).const_mul 2) (hEint.const_mul 2),integral_const_mul,integral_const_mul] at hi
  have heq := ae_weightedEdgeRestrict_eq U G (fun ω x i=>V i (translate x ω)) hV
  have hPG : (∫ ω,P G ω ∂μ)=∫ ω,‖U.gradientProjection (U.weightedEdgeRestrict (fun x i=>V i (translate x ω)))‖^2 ∂μ :=
    integral_congr_ae (heq.fun_comp fun v=>‖U.gradientProjection v‖^2)
  rw [hPG] at hi
  refine hi.trans ?_
  have hE := U.integral_edgeInner_streamOp_constField_sub_streamFull_le n hn hn₀ κ hκ hK hstat p
  have hE' : ∫ ω,E ω ∂μ≤1728/(n:ℝ)*∑ i,∑ j,(p j)^2*(∫ ω,(κ ω 0 i j)^2 ∂μ) := hE
  linarith only [hE',show 2*(1728/(n:ℝ)*∑ i,∑ j,(p j)^2*(∫ ω,(κ ω 0 i j)^2 ∂μ))=
    3456/(n:ℝ)*∑ i,∑ j,(p j)^2*(∫ ω,(κ ω 0 i j)^2 ∂μ) by ring]

/-- The projection bound for one band of the finite-cell stream. The representation
of the full-lattice stream is given by its transverse multipliers. -/
theorem exists_streamOp_band_projection_constant :
    ∃ C : ℝ, 0≤C ∧ ∀ (U : Box 3) (n ρ : ℕ), (∀ i,U.size i=n) → 0<n → 0<ρ →
      ∀ (κ : Environment dfix → Site 3 → Axis → Axis → ℝ)
      (_hκ : ∀ ω x i j,κ ω x i j = -κ ω x j i)
      (_hK : ∀ x i j, MemLp (fun ω=>κ ω x i j) 2 μ)
      (_hstat : ∀ x i j,(∫ ω,(κ ω x i j)^2 ∂μ)=(∫ ω,(κ ω 0 i j)^2 ∂μ))
      (p : Axis → ℝ) (V : Axis → L)
      (_hV : ∀ x i, ∀ᵐ ω ∂μ,streamFull (κ ω) (constField p) x i=V i (translate x ω))
      (m : Axis → ∀ i : OrientedAxis dfix, TransverseLp i)
      (_hm : ∀ j i, ∀ᵐ θ ∂torusMeasure {l : Axis // l≠i.1} (2*Real.pi),
        m j i θ≠0 → (ρ:ℝ)⁻¹≤torusRadius θ ∧ (ρ=1 ∨ torusRadius θ≤2/(ρ:ℝ)))
      (_hreal : ∀ j, ∀ᵐ ω ∂μ, ((∑ i,multiplierField i (m j i)) ω).im=0),
      (∀ j,V j=realPartLp (∑ i,multiplierField i (m j i))) →
      (∑ j,adjGradientLp j (V j))=0 →
      (∫ ω, ‖U.gradientProjection (U.weightedEdgeRestrict (U.streamOp (κ ω) (constField p)))‖^2 ∂μ)≤
        C*(ρ:ℝ)/(n:ℝ)*∑ i,∑ j,(p j)^2*(∫ ω,(κ ω 0 i j)^2 ∂μ) := by
  obtain ⟨C₀,hC₀,hproj⟩ := exists_stationary_band_projection_constant (dfix:=dfix)
  let C := 6*C₀+3456
  refine ⟨C,by positivity,fun U n ρ hn hn₀ hρ κ hκ hK hstat p V hV m hm hreal hVm hdiv=>?_⟩
  let S := ∑ i,∑ j,(p j)^2*(∫ ω,(κ ω 0 i j)^2 ∂μ)
  have hS : 0≤S := Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _=>sq_nonneg _)
  have hVn : ∑ i,‖V i‖^2 ≤ 3*S := by
    calc
      _ ≤ ∑ i,3*∑ j,(p j)^2*(∫ ω,(κ ω 0 i j)^2 ∂μ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [l2_norm_sq_eq_integral]
        have heq : (∫ ω,‖V i ω‖^2 ∂μ)=(∫ ω,(streamFull (κ ω) (constField p) 0 i)^2 ∂μ) := by
          apply integral_congr_ae
          filter_upwards [hV 0 i] with ω hω
          rw [translate_zero] at hω
          rw [hω,Real.norm_eq_abs,sq_abs]
        rw [heq]
        simpa using Box.integral_sq_streamFull_constField_le κ hK hstat p 0 i
      _ = _ := by rw [Finset.mul_sum]
  let σ := Real.sqrt (3*S)
  have hσ : 0≤σ := Real.sqrt_nonneg _
  have hσsq : σ^2=3*S := Real.sq_sqrt (by positivity)
  have h₁ := hproj U n ρ hn hn₀ hρ σ hσ m hm hreal V hVm hdiv (hVn.trans_eq hσsq.symm)
  have h₂ := integral_projected_streamOp_le_of_streamFull U κ hκ hK p V hV n hn hn₀ hstat
  change _≤C*(ρ:ℝ)/(n:ℝ)*S
  rw [hσsq] at h₁
  refine h₂.trans ?_
  have hr : (1:ℝ)≤ρ := by exact_mod_cast hρ
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn₀
  have hb : 3456/(n:ℝ)*S≤3456*(ρ:ℝ)/(n:ℝ)*S := by
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hnr.le) hS
  calc
    _ ≤ 2*(C₀*(ρ:ℝ)/(n:ℝ)*(3*S))+3456/(n:ℝ)*S := by linarith only [h₁]
    _ ≤ 2*(C₀*(ρ:ℝ)/(n:ℝ)*(3*S))+3456*(ρ:ℝ)/(n:ℝ)*S := add_le_add le_rfl hb
    _ = _ := by dsimp [C]; ring


end OrientedLines
