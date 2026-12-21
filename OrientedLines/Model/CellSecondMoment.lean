module

public import OrientedLines.Model.ReferencePartitionError

/-! # Jensen and Young inequalities for the volume-weighted cell energies -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix
variable {U : Box 3} (P : Partition U) (F G : Box 3 → Environment dfix → Box.EdgeField 3)

/-- The local datum consists of the two means of the normalized fields. -/
noncomputable def cellDatum (Q : Box 3) (ω : Environment dfix) : Axis ⊕ Axis → ℝ :=
  Sum.elim (Q.edgeMean (F Q ω)) (Q.edgeMean (G Q ω))

noncomputable def cellDatumMoment : ℝ :=
  ∑ k : P.Index, ((P.cell k).volume:ℝ)/U.volume *
    ∫ ω, ∑ i, (cellDatum F G (P.cell k) ω i)^2 ∂μ

variable (hF : ∀ Q x i, MemLp (fun ω => F Q ω x i) 2 (environmentLaw dfix))
  (hG : ∀ Q x i, MemLp (fun ω => G Q ω x i) 2 (environmentLaw dfix))

include hF hG in
theorem cellDatumMoment_le :
    cellDatumMoment P F G ≤ cellSecondMoment P F + cellSecondMoment P G := by
  unfold cellDatumMoment cellSecondMoment
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  let Q := P.cell k
  have hQ : ∀ i, 0 < Q.size i := Q.volume_pos_iff.mp (P.cell_volume_pos k)
  have hi := Q.integrable_edgeInner_self_of_memLp_two (F Q) (hF Q)
  have hj := Q.integrable_edgeInner_self_of_memLp_two (G Q) (hG Q)
  rw [← mul_add,← integral_add hi hj]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _) (hi.add hj) (ae_of_all _ fun ω => ?_)
  simp only [cellDatum,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  exact add_le_add (Q.sum_sq_edgeMean_le hQ (F Q ω)) (Q.sum_sq_edgeMean_le hQ (G Q ω))

include hF hG in
theorem cellSecondMoment_young {η : ℝ} (hη : 0 < η) :
    cellSecondMoment P (fun Q ω => F Q ω + G Q ω) ≤
      (1+η) * cellSecondMoment P F + (1+η⁻¹) * cellSecondMoment P G := by
  unfold cellSecondMoment
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  let Q := P.cell k
  have hi := Q.integrable_edgeInner_self_of_memLp_two (F Q) (hF Q)
  have hj := Q.integrable_edgeInner_self_of_memLp_two (G Q) (hG Q)
  rw [mul_left_comm (1+η),mul_left_comm (1+η⁻¹),← mul_add,← integral_const_mul (1+η),
    ← integral_const_mul (1+η⁻¹),← integral_add (hi.const_mul _) (hj.const_mul _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => Q.edgeInner_self_nonneg _)
    ((hi.const_mul _).add (hj.const_mul _))
    (ae_of_all _ fun ω => Q.edgeInner_add_self_young η hη _ _)

theorem sqrt_le_of_young {A B X : ℝ} (ha : 0 ≤ A) (hb : 0 < B)
    (h : ∀ η : ℝ, 0 < η → X ≤ (1+η)*A + (1+η⁻¹)*B) :
    Real.sqrt X ≤ Real.sqrt A + Real.sqrt B := by
  refine (Real.sqrt_le_iff).2 ⟨by positivity,?_⟩
  rcases ha.eq_or_lt with he | ha'
  · subst A
    rw [Real.sqrt_zero,zero_add,Real.sq_sqrt hb.le]
    by_contra! hx
    have he := h (2*B/(X-B)) (div_pos (by positivity) (sub_pos.mpr hx))
    rw [mul_zero,zero_add,inv_div,add_mul,one_mul,div_mul_eq_mul_div,
      mul_div_mul_right _ _ hb.ne'] at he
    linarith
  · refine (h (Real.sqrt B / Real.sqrt A) (by positivity)).trans_eq ?_
    have ha₀ : 0 < Real.sqrt A := by positivity
    have hb₀ : 0 < Real.sqrt B := by positivity
    rw [inv_div,add_mul,add_mul,one_mul,one_mul]
    conv_lhs =>
      rw [← Real.sq_sqrt ha,← Real.sq_sqrt hb.le]
      simp only [Real.sqrt_sq ha₀.le,Real.sqrt_sq hb₀.le]
    field_simp
    ring

include hF hG in
theorem cellSecondMoment_pair_le (D E : Box 3 → Environment dfix → Box.EdgeField 3)
    (hD : ∀ Q x i, MemLp (fun ω => D Q ω x i) 2 μ)
    (hE : ∀ Q x i, MemLp (fun ω => E Q ω x i) 2 μ)
    {A B : ℝ} (ha : cellSecondMoment P F + cellSecondMoment P G ≤ A)
    (hb : cellSecondMoment P D + cellSecondMoment P E ≤ B) (hb₀ : 0 < B) :
    let f := fun Q ω => F Q ω + D Q ω
    let g := fun Q ω => G Q ω + E Q ω
    Real.sqrt (cellDatumMoment P f g) ≤ Real.sqrt (cellSecondMoment P f + cellSecondMoment P g) ∧
    Real.sqrt (cellSecondMoment P f + cellSecondMoment P g) ≤ Real.sqrt A + Real.sqrt B := by
  intro f g
  refine ⟨Real.sqrt_le_sqrt (cellDatumMoment_le P f g (fun Q x i =>
    (hF Q x i).add (hD Q x i)) (fun Q x i => (hG Q x i).add (hE Q x i))),?_⟩
  have ha₀ := (add_nonneg (cellSecondMoment_nonneg P F) (cellSecondMoment_nonneg P G)).trans ha
  apply sqrt_le_of_young ha₀ hb₀
  intro η hη
  refine (add_le_add (cellSecondMoment_young P F D hF hD hη)
    (cellSecondMoment_young P G E hG hE hη)).trans ?_
  rw [add_add_add_comm,← mul_add,← mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hb (by positivity))

end OrientedLines
