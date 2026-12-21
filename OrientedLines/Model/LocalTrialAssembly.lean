module

public import OrientedLines.Model.WideTrialError
public import OrientedLines.Model.RectangularTrial

/-! # Local corrections of an arbitrary admissible pair -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

namespace Discrete.Box

/-- Local fine minimization followed by the solenoidal correction of the
band applied to the potential. The error is exactly the one in (correct). -/
theorem exists_corrected_trial_energy (Q : Box 3) (hQ : 0 < Q.volume)
    {ν α : ℝ} (hv : 0 < ν) (hα : 0 < α)
    (κ₀ κ : Lattice → Axis → Axis → ℝ) (F G : Box.EdgeField 3) :
    let P : Datum 3 := (Q.edgeMean F,Q.edgeMean (G-Q.streamOp κ F))
    ∃ (u : Q.zeroBoundary) (j : Box.EdgeField 3), j ∈ Q.solZero ∧
      Q.energy (fun _ _=>ν) (κ₀+κ) (F+grad (u : Site 3→ℝ),G+j) ≤
        (1+α)*‖Q.fineResponse hQ hv κ₀ P‖^2+
        2*(1+α⁻¹)*(trialErrorSquare Q ν κ₀ κ F G+‖Q.projectedResponse hQ hv κ₀ κ P‖^2) := by
  intro P
  let Z := Q.minimiser hQ (fun _ _=>hv) κ₀ P
  let u := Q.minimisingPotential hQ (fun _ _=>hv) κ₀ P
  let V := Q.streamOp κ (grad (u : Site 3→ℝ))
  let v := Q.weightedEdgeRestrict V
  let g := Q.weightedEdgeExtend (v-Q.gradientProjection v)
  let j := Z.2-constField P.2
  let E := Q.responseRestrict ν
    (F-constField P.1,G-Q.streamOp κ F-constField P.2-Q.streamOp κ₀ (F-constField P.1))
  let Y := Q.fineResponse hQ hv κ₀ P
  let D := Q.projectedResponse hQ hv κ₀ κ P
  have hg : g∈Q.solZero := Q.weightedEdgeExtend_mem_solZero_of_orthogonal hQ _
    (Submodule.sub_starProjection_mem_orthogonal _)
  have hj : j∈Q.solZero := (Q.isAdmissible_minimiser hQ (fun _ _=>hv) κ₀ P).2
  refine ⟨u,j+g,Q.solZero.add_mem hj hg,?_⟩
  have hZfst : Z.1=constField P.1+grad (u : Site 3→ℝ) :=
    Q.minimiser_fst_eq_potential 0 hQ (fun _ _=>hv) κ₀ P
  have hG : Q.weightedEdgeRestrict g=v-Q.gradientProjection v :=
    Q.weightedEdgeRestrict_weightedEdgeExtend hQ _
  have hY : Y=Q.responseRestrict ν (Q.Ypair κ₀ Z) := by
    change (1+Q.responseCoefficient ν κ₀) (Q.responseRestrict ν Z) = _
    exact (Q.responseRestrict_Ypair hQ hv κ₀ Z).symm
  have hD : D=WithLp.toLp 2 (0,(Real.sqrt ν)⁻¹ • Q.gradientProjection v) := by
    unfold D
    rw [Q.projectedResponse_eq,Q.secondResponse_apply]
  have he : Q.responseRestrict ν (Q.Ypair (κ₀+κ)
      (F+grad (u : Site 3→ℝ),G+(j+g)))=Y+E-D := by
    rw [hY,hD]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change Real.sqrt ν • Q.weightedEdgeRestrict (F+grad (u : Site 3→ℝ)) =
        Real.sqrt ν • Q.weightedEdgeRestrict Z.1+
          Real.sqrt ν • Q.weightedEdgeRestrict (F-constField P.1)-0
      rw [hZfst]
      simp only [map_add,map_sub,smul_add,smul_sub]
      abel
    · change (Real.sqrt ν)⁻¹ • Q.weightedEdgeRestrict
        (G+(j+g)-Q.streamOp (κ₀+κ) (F+grad (u : Site 3→ℝ))) =
        (Real.sqrt ν)⁻¹ • Q.weightedEdgeRestrict (Z.2-Q.streamOp κ₀ Z.1)+
          (Real.sqrt ν)⁻¹ • Q.weightedEdgeRestrict
            (G-Q.streamOp κ F-constField P.2-Q.streamOp κ₀ (F-constField P.1))-
          (Real.sqrt ν)⁻¹ • Q.gradientProjection v
      rw [Q.streamOp_add_coeff,Q.streamOp_add,Q.streamOp_add,hZfst,Q.streamOp_add]
      rw [show Q.streamOp κ₀ (F-constField P.1)=Q.streamOp κ₀ F-Q.streamOp κ₀ (constField P.1) from
        (Q.streamHom κ₀).map_sub _ _]
      simp only [j,map_add,map_sub,smul_add,smul_sub]
      rw [hG,smul_sub]
      unfold v V
      abel
  have hE : ‖E‖^2=trialErrorSquare Q ν κ₀ κ F G := by
    unfold E trialErrorSquare
    rw [Q.responseRestrict_apply,WithLp.prod_norm_sq_eq_of_L2]
    change ‖Real.sqrt ν • Q.weightedEdgeRestrict (F-constField P.1)‖^2 +
      ‖(Real.sqrt ν)⁻¹ • Q.weightedEdgeRestrict
        (G-Q.streamOp κ F-constField P.2-Q.streamOp κ₀ (F-constField P.1))‖^2 = _
    simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hv.le,
      Q.norm_sq_weightedEdgeRestrict]
    unfold P
    ring
  rw [←Q.norm_sq_responseTransform hQ hv,←Q.responseRestrict_Ypair hQ hv,he,←hE]
  exact trial_norm_sq_le Y E D hα

end Discrete.Box

/-- Sum the local corrected trial energies for an admissible pair, before
taking expectations. -/
theorem coarseForm_le_corrected_trial_sum {U : Box 3} (P : Partition U) (hU : 0 < U.volume)
    {ν α : ℝ} (hv : 0 < ν) (hα : 0 < α) (κ₀ κ : Lattice→Axis→Axis→ℝ)
    (p q : Axis → ℝ) (z : EdgePair 3) (hz : U.IsAdmissible p q z) :
    let x := fun k : P.Index => ((P.cell k).edgeMean z.1,(P.cell k).edgeMean
      (z.2-(P.cell k).streamOp κ z.1))
    U.coarseForm (fun _ _=>ν) (κ₀+κ) p q ≤ ∑ k,P.cellFraction k *
      ((1+α)*‖(P.cell k).fineResponse (P.cell_volume_pos k) hv κ₀ (x k)‖^2+
        2*(1+α⁻¹)*(trialErrorSquare (P.cell k) ν κ₀ κ z.1 z.2+
          ‖(P.cell k).projectedResponse (P.cell_volume_pos k) hv κ₀ κ (x k)‖^2)) := by
  classical
  intro x
  have h (k : P.Index) := (P.cell k).exists_corrected_trial_energy (P.cell_volume_pos k)
    hv hα κ₀ κ z.1 z.2
  choose u j hj hE using h
  refine (P.coarseForm_le_sum_corrected hU (fun _ _=>hv.le) (κ₀+κ) hz
    (fun k=>u k) (fun k=>(u k).property) j hj).trans ?_
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hE k)
    (by unfold Partition.cellFraction; positivity)

end OrientedLines

