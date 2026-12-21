module

public import OrientedLines.Model.ShiftedCorrector
public import OrientedLines.Model.ConditionalApproximation

/-! # Positive stationary averaging and its Cauchy--Schwarz inequality -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

variable {R : ℕ} [NeZero R]

theorem shiftedEdgeField_mono (a b : Environment dfix→Site 3→Axis→ℝ)
    (h : ∀ ω x i,(x,i)∈(Box.originCube R).edges → a ω x i≤b ω x i)
    (w : ShiftedEnvironment dfix R) (i : Axis) :
    shiftedEdgeField a w i≤shiftedEdgeField b w i := by
  unfold shiftedEdgeField
  refine Finset.sum_le_sum fun x hx=>mul_le_mul_of_nonneg_left (h _ _ _ ?_) (Box.edgeWeight_pos _ _ _).le
  exact (Box.originCube R).mem_edges.mpr ((Box.originCube R).mem_edgeSet_iff.mp (Finset.mem_filter.mp hx).1)

theorem shiftedVertexDensity_mono (a b : Environment dfix→Site 3→Axis→ℝ)
    (h : ∀ ω x i,(x,i)∈(Box.originCube R).edges → a ω x i≤b ω x i)
    (w : ShiftedEnvironment dfix R) :
    shiftedVertexDensity a w≤shiftedVertexDensity b w := by
  unfold shiftedVertexDensity
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _=>add_le_add
    (shiftedEdgeField_mono a b h w i) (shiftedEdgeField_mono a b h (shiftedTranslate (-unit i) w) i)) (by norm_num)

theorem shiftedEdgeField_nonneg (a : Environment dfix→Site 3→Axis→ℝ)
    (h : ∀ ω x i,(x,i)∈(Box.originCube R).edges → 0≤a ω x i)
    (w : ShiftedEnvironment dfix R) (i : Axis) :
    0≤shiftedEdgeField a w i := by
  unfold shiftedEdgeField
  exact Finset.sum_nonneg fun x hx=>mul_nonneg (Box.edgeWeight_pos _ _ _).le
    (h _ _ _ ((Box.originCube R).mem_edges.mpr ((Box.originCube R).mem_edgeSet_iff.mp (Finset.mem_filter.mp hx).1)))

theorem shiftedVertexDensity_nonneg (a : Environment dfix→Site 3→Axis→ℝ)
    (h : ∀ ω x i,(x,i)∈(Box.originCube R).edges → 0≤a ω x i)
    (w : ShiftedEnvironment dfix R) :
    0≤shiftedVertexDensity a w := by
  unfold shiftedVertexDensity
  exact div_nonneg (Finset.sum_nonneg fun i _=>add_nonneg
    (shiftedEdgeField_nonneg a h w i) (shiftedEdgeField_nonneg a h (shiftedTranslate (-unit i) w) i)) (by norm_num)

theorem shiftedEdgeField_add (a b : Environment dfix→Site 3→Axis→ℝ)
    (w : ShiftedEnvironment dfix R) (i : Axis) :
    shiftedEdgeField (fun ω=>a ω+b ω) w i=shiftedEdgeField a w i+shiftedEdgeField b w i := by
  simp only [shiftedEdgeField,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem shiftedVertexDensity_add (a b : Environment dfix→Site 3→Axis→ℝ)
    (w : ShiftedEnvironment dfix R) :
    shiftedVertexDensity (fun ω=>a ω+b ω) w=shiftedVertexDensity a w+shiftedVertexDensity b w := by
  unfold shiftedVertexDensity
  simp_rw [shiftedEdgeField_add]
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _=>by ring

theorem shiftedEdgeField_smul (c : ℝ) (a : Environment dfix→Site 3→Axis→ℝ)
    (w : ShiftedEnvironment dfix R) (i : Axis) :
    shiftedEdgeField (fun ω=>c • a ω) w i=c*shiftedEdgeField a w i := by
  unfold shiftedEdgeField
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _=>by simp only [Pi.smul_apply,smul_eq_mul]; ring

theorem shiftedVertexDensity_smul (c : ℝ) (a : Environment dfix→Site 3→Axis→ℝ)
    (w : ShiftedEnvironment dfix R) :
    shiftedVertexDensity (fun ω=>c • a ω) w=c*shiftedVertexDensity a w := by
  unfold shiftedVertexDensity
  simp only [shiftedEdgeField_smul,← mul_add,← Finset.mul_sum,mul_div_assoc]

theorem shiftedEdgeField_abs_mul_le (a b : Environment dfix→Site 3→Axis→ℝ)
    (w : ShiftedEnvironment dfix R) (i : Axis) :
    |shiftedEdgeField (fun ω=>a ω*b ω) w i|≤
      Real.sqrt (shiftedEdgeField (fun ω x i=>a ω x i^2) w i)*
        Real.sqrt (shiftedEdgeField (fun ω x i=>b ω x i^2) w i) := by
  exact abs_sum_weighted_le (shiftEdgeSet R w.2 i) (fun x=>(Box.originCube R).edgeWeight x i)
    (fun x=>a (translate (-x) w.1) x i) (fun x=>b (translate (-x) w.1) x i)
    (fun x _=>(Box.originCube R).edgeWeight_pos x i |>.le)

private def incidentShift (w : ShiftedEnvironment dfix R) (i : Axis×Bool) :
    ShiftedEnvironment dfix R := if i.2 then w else shiftedTranslate (-unit i.1) w

private theorem shiftedVertexDensity_eq_sum (a : Environment dfix→Site 3→Axis→ℝ)
    (w : ShiftedEnvironment dfix R) :
    shiftedVertexDensity a w =
      (∑ i : Axis×Bool,shiftedEdgeField a (incidentShift w i) i.1)/2 := by
  rw [shiftedVertexDensity,Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _=>?_
  simp [incidentShift,add_comm]

theorem shiftedVertexDensity_abs_mul_le (a b : Environment dfix→Site 3→Axis→ℝ)
    (w : ShiftedEnvironment dfix R) :
    |shiftedVertexDensity (fun ω=>a ω*b ω) w|≤
      Real.sqrt (shiftedVertexDensity (fun ω x i=>a ω x i^2) w)*
        Real.sqrt (shiftedVertexDensity (fun ω x i=>b ω x i^2) w) := by
  let A := fun p : Axis×Bool=>shiftedEdgeField (fun ω x i=>a ω x i^2) (incidentShift w p) p.1
  let B := fun p : Axis×Bool=>shiftedEdgeField (fun ω x i=>b ω x i^2) (incidentShift w p) p.1
  have hA p : 0≤A p := shiftedEdgeField_nonneg _ (fun _ _ _ _=>sq_nonneg _) _ _
  have hB p : 0≤B p := shiftedEdgeField_nonneg _ (fun _ _ _ _=>sq_nonneg _) _ _
  rw [shiftedVertexDensity_eq_sum,abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
  refine div_le_iff₀ (by norm_num : 0<(2:ℝ)) |>.mpr ?_
  calc
    _ ≤ ∑ p : Axis×Bool, |shiftedEdgeField (fun ω=>a ω*b ω) (incidentShift w p) p.1| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Axis×Bool, Real.sqrt (A p)*Real.sqrt (B p) :=
      Finset.sum_le_sum fun p _=>shiftedEdgeField_abs_mul_le a b _ _
    _ ≤ Real.sqrt (∑ p : Axis×Bool,A p)*Real.sqrt (∑ p : Axis×Bool,B p) := by
      have h := OrientedLines.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p=>Real.sqrt (A p)) (fun p=>Real.sqrt (B p))
        (fun _ _=>Real.sqrt_nonneg _) (fun _ _=>Real.sqrt_nonneg _)
      simpa only [Real.sq_sqrt (hA _),Real.sq_sqrt (hB _)] using h
    _ = _ := by
      rw [shiftedVertexDensity_eq_sum,shiftedVertexDensity_eq_sum]
      change Real.sqrt (∑ p,A p)*Real.sqrt (∑ p,B p)=
        Real.sqrt ((∑ p,A p)/2)*Real.sqrt ((∑ p,B p)/2)*2
      rw [Real.sqrt_div (Finset.sum_nonneg fun p _=>hA p),Real.sqrt_div (Finset.sum_nonneg fun p _=>hB p)]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
      rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

end OrientedLines
