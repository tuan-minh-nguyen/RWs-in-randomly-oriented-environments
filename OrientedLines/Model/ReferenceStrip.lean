module

public import OrientedLines.Model.ReferenceCellVariance
public import OrientedLines.Model.ReferenceCellSum

/-! # Boundary contribution of the local stream summed over the cells -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (p q : Axis → ℝ)
  (hd : d = 2 ∨ d = 3) (hv : 3 ≤ ν) (hS : ν ≤ S) (hb : meanStepB d S ν n ≤ 1)
  (hp : (∑ j, p j^2) ≤ 1) (hq : (∑ j, q j^2) ≤ 1)

include hd hv hS hb hp hq in
theorem reference_strip_le (Q : Box 3) (hQ : ∀ i, Q.size i = 2^l) :
    let D := referenceCellDifference Q d hs hν l n p q
    (∫ ω, Q.edgeInner (D ω) (D ω) ∂environmentLaw d) ≤
      124416 * meanStepB d S ν n / 2^l := by
  intro D
  let b := meanStepB d S ν n
  have hb₀ : 0 ≤ b := meanStepB_nonneg d n hv hS
  have hE : referenceGradEnergy d hs hν l n q ≤ 2 := by
    have h₁ := (referenceGradEnergy_error d hs hν l n q hd hv hS hq).2
    have h₂ : ((2:ℝ)^l)⁻¹^2 ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    have h₃ := mul_le_of_le_one_right hb₀ ((oriented_sum_sq_le d q).trans hq)
    unfold b at h₃
    linarith
  have hd₀ (x : Lattice) (i : Axis) := reference_cell_edge_estimate Q d hs hν l n p q hd x i
  have hD (x : Lattice) (i : Axis) :
      (∫ ω, (D ω x i)^2 ∂environmentLaw d) ≤ 864*b := by
    refine (hd₀ x i).2.trans ?_
    calc
      _ ≤ 18 * ((4:ℝ)^2*b) * 3 := by
        have hπ : Real.pi^2 ≤ 4^2 := by gcongr; exact Real.pi_lt_four.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hπ hb₀)
          (by norm_num)) (by linarith) (by
            apply add_nonneg (by positivity)
            exact Finset.sum_nonneg fun j _ => mul_nonneg (lineWeights_pos d hs hν j).le
              (sq_nonneg _)) (by positivity)
      _ = _ := by ring
  have hzero (e) (he : e ∈ Q.edges) (hne : e ∉ Q.boundaryStripEdges 1) (ω : Environment d) :
      D ω e.1 e.2 = 0 := by
    dsimp only [D,referenceCellDifference]
    rw [Q.streamFull_sub_streamOp_zero _ (multiplierPlaquette_antisymm _ ω) _ e he hne,mul_zero]
  have he : Real.sqrt (864*b)^2 = 864*b := Real.sq_sqrt (by positivity)
  have h := Q.integral_edgeInner_boundaryStrip_le (μ:=environmentLaw d) (2^l) 1 hQ
    (by positivity) D (Real.sqrt (864*b))
    (fun e _ => (hd₀ e.1 e.2).1.integrable_sq)
    (fun e he' hn => ae_of_all _ (hzero e he' hn))
    (fun e _ => (hD e.1 e.2).trans_eq he.symm)
  refine h.2.trans_eq ?_
  rw [he]
  push_cast
  unfold b
  ring

theorem partition_volume_ratios {U : Box 3} (P : Partition U) (hU : 0 < U.volume) :
    ∑ k : P.Index, ((P.cell k).volume:ℝ)/U.volume = 1 := by
  have h (Q : Box 3) (hv : 0 < Q.volume) : Q.inner 1 1 = 1 := by
    have hv' : (Q.volume:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    simp only [Box.inner,Pi.one_apply,mul_one,Q.sum_vertexWeight_vertices
      (Q.volume_pos_iff.mp hv),div_self hv']
  have hh := P.sum_cells_inner 1 1
  simpa only [h U hU,fun k => h (P.cell k) (P.cell_volume_pos k),mul_one] using hh

include hd hv hS hb hp hq in
theorem reference_cells_strip_le {U : Box 3} (P : Partition U) (hU : 0 < U.volume)
    (hQ : ∀ k i, (P.cell k).size i = 2^l) :
    let D := fun k => referenceCellDifference (P.cell k) d hs hν l n p q
    (∑ k : P.Index, ((P.cell k).volume:ℝ)/U.volume *
      ∫ ω, (P.cell k).edgeInner (D k ω) (D k ω) ∂environmentLaw d) ≤
      124416 * meanStepB d S ν n / 2^l := by
  intro D
  refine (Finset.sum_le_sum (s:=univ) (fun k _ => mul_le_mul_of_nonneg_left
    (reference_strip_le d hs hν l n p q hd hv hS hb hp hq (P.cell k) (hQ k))
    (by positivity : 0 ≤ ((P.cell k).volume:ℝ)/U.volume))).trans_eq ?_
  rw [← Finset.sum_mul,partition_volume_ratios P hU,one_mul]

end OrientedLines
