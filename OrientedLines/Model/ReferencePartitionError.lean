module

public import OrientedLines.Model.ReferenceCellError

/-! # The total error in the local fields of Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix

variable {U : Box 3}

/-- The squared norms on the cells, averaged over the environment
and over the cells with weights |Q|/|U|. -/
noncomputable def cellSecondMoment (P : Partition U)
    (F : Box 3 → Environment dfix → Box.EdgeField 3) : ℝ :=
  ∑ k : P.Index, ((P.cell k).volume:ℝ)/U.volume *
    ∫ ω, (P.cell k).edgeInner (F (P.cell k) ω) (F (P.cell k) ω) ∂μ

theorem cellSecondMoment_nonneg (P : Partition U) (F : Box 3 → Environment dfix → Box.EdgeField 3) :
    0 ≤ cellSecondMoment P F :=
  Finset.sum_nonneg fun k _ => mul_nonneg (by positivity)
    (integral_nonneg fun _ => (P.cell k).edgeInner_self_nonneg _)

theorem cellSecondMoment_const (P : Partition U) (F : Environment dfix → Box.EdgeField 3)
    (hF : ∀ x i, MemLp (fun ω => F ω x i) 2 μ) :
    cellSecondMoment P (fun _ => F) = ∫ ω, U.edgeInner (F ω) (F ω) ∂μ := by
  unfold cellSecondMoment
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun k _ =>
    ((P.cell k).integrable_edgeInner_self_of_memLp_two F hF).const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun ω => P.sum_cells_edgeInner (F ω) (F ω))

theorem reference_partition_flux_le (d : ℕ) (hs : 0 < S) (hν : 0 < ν)
    (l n : ℕ) (P : Partition U) (p q : Axis → ℝ) (hS : ν ≤ S) (hd : d = 2 ∨ d = 3) :
    let E := referenceFluxError d hs hν l n U p q
    let B := referenceDeltaFlux d hs hν l n U p q
    let G := referenceLocalStreamError d hs hν l n U p q
    let D := fun Q => referenceCellDifference Q d hs hν l n p q
    cellSecondMoment P E ≤ 4 * (cellSecondMoment P (fun _ => B)/ν +
      cellSecondMoment P G + cellSecondMoment P D) := by
  intro E B G D
  unfold cellSecondMoment
  rw [Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_div_assoc,← mul_add,← mul_add,mul_left_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (reference_cell_error d hs hν l n U p q hS hd (P.cell k))
    (by positivity)

private theorem combine_reference_errors {x y z u e C A b t r : ℝ}
    (hx : 0 ≤ x) (hxy : x+y ≤ C*t) (he : e ≤ 4*(y+z+u))
    (hz : z ≤ A*b*t) (hu : u ≤ 124416*b/r) (hA : 0 ≤ A) (hb : b ≤ 1)
    (ht : 0 ≤ t) (hr : 0 < r) (hr' : r⁻¹ ≤ t) :
    x+e ≤ 4*(C+A+124416)*t := by
  have hz' := hz.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA hb) ht)
  have hu' : u ≤ 124416*t := by
    rw [div_eq_mul_inv] at hu
    exact hu.trans (mul_le_mul (mul_le_of_le_one_right (by norm_num) hb) hr'
      (by positivity) (by norm_num))
  linarith only [hx,hxy,he,hz',hu']

/-- The combined error in Step 3, before applying Jensen's inequality. -/
theorem reference_partition_error (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : Box 3) (P : Partition Q) (l n : ℕ),
      (∀ i, Q.size i = 2^(l+n)) → (∀ k i, (P.cell k).size i = 2^l) →
      ∀ {s v : ℝ} (hs : 0 < s) (hv : 0 < v),
      3 ≤ v → v ≤ s → (d = 2 ∨ d = 3) → meanStepB d s v n ≤ 1 →
      ((2:ℝ)^l)⁻¹ ≤ meanStepT d s v → ∀ p q : Axis → ℝ,
      (∑ j, p j^2) ≤ 1 → (∑ j, q j^2) ≤ 1 →
      let F := fun ω => Box.mulHom (fun _ j => Real.sqrt (lineWeights d s v j))
        (referenceDeltaF d hs hv l n Q p q ω)
      cellSecondMoment P (fun _ => F) +
        cellSecondMoment P (referenceFluxError d hs hv l n Q p q) ≤ K * meanStepT d s v := by
  obtain ⟨C,hC,h⟩ := reference_boundary d
  obtain ⟨A,hA,hg⟩ := reference_cells_stream_error d
  refine ⟨4*(C+A+124416),by positivity,?_⟩
  intro Q P l n hn hQ s v hs hv hv₃ hS hd hb hr p q hp hq F
  have hU := Q.volume_pos_iff.mpr fun i => by rw [hn]; positivity
  have hF (x : Lattice) (i : Axis) : MemLp (fun ω => F ω x i) 2 (environmentLaw d) :=
    ((isLineForm_referenceGradientDifference d hs hv p q Q l (l+n) x i).const_mul _).memLp_two
  have h' := h Q l (l+n) (Nat.le_add_right _ _) hn hs hv hS hd p q hp hq
  dsimp only at h'
  simp_rw [Q.norm_sq_weightedEdgeRestrict] at h'
  refine combine_reference_errors (cellSecondMoment_nonneg P _) ?_
    (reference_partition_flux_le d hs hv l n P p q hS hd)
    (hg Q P l n hn hs hv hv₃ hS hd p q hp hq)
    (reference_cells_strip_le d hs hv l n p q hd hv₃ hS hb hp hq P hU hQ)
    hA hb ((by positivity : 0 ≤ ((2:ℝ)^l)⁻¹).trans hr) (by positivity) hr
  rw [cellSecondMoment_const P F hF,cellSecondMoment_const P _
    (memLp_referenceDeltaFlux d hs hv l n Q p q)]
  exact h'

end OrientedLines
