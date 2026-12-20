module

public import OrientedLines.Discrete.AdjointResponse
public import OrientedLines.Discrete.PotentialMoments
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Second moments of the adjoint corrector and its mean flux

The estimates (fluxmean) and (adjoint.second.moment) of Proposition 4.1.
-/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset MeasureTheory Matrix
open scoped Matrix ENNReal
variable {d : ℕ} (U : Box d)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem memLp_normalizedCoarseMatrix_sub_one_norm_two (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (hκ4 : ∀ x i j,MemLp (fun ω=>κ ω x i j) 4 μ) (s : Fin d→ℝ) :
    MemLp (fun ω=>‖(U.normalizedCoarseMatrix hU hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖) 2 μ := by
  classical
  let M : Ω→Matrix (Fin d⊕Fin d) (Fin d⊕Fin d) ℝ := fun ω=>U.normalizedCoarseMatrix hU hν (κ ω) s-1
  have hm (i j : Fin d⊕Fin d) : MemLp (fun ω=>M ω i j) 2 μ := by
    let P := datumEquiv d (Pi.single i 1)
    let Q := datumEquiv d (Pi.single j 1)
    have hc : MemLp (fun ω=>U.coarseBil hU (fun _ _=>hν) (κ ω) P Q) 2 μ := by
      have hp := ((U.memLp_coarseForm_two (fun _ _=>hν.le) hκm hκ4 (P+Q)).sub
        (U.memLp_coarseForm_two (fun _ _=>hν.le) hκm hκ4 P)).sub
        (U.memLp_coarseForm_two (fun _ _=>hν.le) hκm hκ4 Q)
      convert hp.const_mul (1/2:ℝ) using 1
      funext ω
      rw [U.coarseBil_polarization]
      simp only [Pi.sub_apply]
      ring
    have hv := ((hc.const_mul (normalizationWeight s i)).const_mul (normalizationWeight s j)).sub
      (memLp_const (μ:=μ) ((1 : Matrix (Fin d⊕Fin d) (Fin d⊕Fin d) ℝ) i j))
    convert hv using 1
    funext ω
    dsimp [M, normalizedCoarseMatrix]
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,coarseMatrix,
      LinearMap.BilinForm.toMatrix'_apply]
    change normalizationWeight s i * U.coarseBil hU (fun _ _=>hν) (κ ω) P Q * normalizationWeight s j - _ = _
    ring
  let T : (Fin d⊕Fin d → Fin d⊕Fin d → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d⊕Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d⊕Fin d)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  let L := T.toContinuousLinearMap
  have hM : MemLp (fun ω i j=>M ω i j) 2 μ :=
    memLp_pi_iff.mpr fun i=>memLp_pi_iff.mpr fun j=>hm i j
  exact (L.comp_memLp' hM).norm


theorem corrector_energy_eq_coarseDefect (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (κ : Site d→Fin d→Fin d→ℝ) (P : Datum d) (z : Site d→ℝ)
    (hz : let Z := U.minimiser hU (fun _ _=>hν) κ P
      ∀ e∈U.edges,grad z e.1 e.2=(U.residual (fun _ _=>ν) κ Z-Z.1) e.1 e.2) :
    ν*U.edgeInner (grad z) (grad z)=U.coarseForm (fun _ _=>ν) κ P.1 P.2-2*∑ i,P.1 i*P.2 i := by
  let Z := U.minimiser hU (fun _ _=>hν) κ P
  have ha := U.isAdmissible_minimiser hU (fun _ _=>hν) κ P
  have hm : ∀ W : EdgePair d,U.IsAdmissible P.1 P.2 W→U.energy (fun _ _=>ν) κ Z≤U.energy (fun _ _=>ν) κ W :=
    fun _ hW=>U.energy_minimiser_le hU (fun _ _=>hν) κ P hW
  have he := U.edgeInner_gradCorrector hsize (fun _ _=>hν) κ ha hm
  rw [U.edgeInner_mulHom_const] at he
  rw [U.edgeInner_congr_left hz,U.edgeInner_congr_right hz]
  exact he

/-- The energy of any choice of the adjoint corrector is square integrable
when the plaquette coefficients have fourth moments. -/
theorem memLp_corrector_energy_two (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (hκ4 : ∀ x i j,MemLp (fun ω=>κ ω x i j) 4 μ)
    (P : Datum d) (z : Ω→Site d→ℝ)
    (hz : ∀ ω,let Z := U.minimiser hU (fun _ _=>hν) (κ ω) P
      ∀ e∈U.edges,grad (z ω) e.1 e.2=(U.residual (fun _ _=>ν) (κ ω) Z-Z.1) e.1 e.2) :
    MemLp (fun ω=>ν*U.edgeInner (grad (z ω)) (grad (z ω))) 2 μ := by
  have he : (fun ω=>ν*U.edgeInner (grad (z ω)) (grad (z ω)))=
      fun ω=>U.coarseForm (fun _ _=>ν) (κ ω) P.1 P.2-2*∑ i,P.1 i*P.2 i :=
    funext fun ω=>U.corrector_energy_eq_coarseDefect hsize hU hν (κ ω) P (z ω) (hz ω)
  rw [he]
  exact (U.memLp_coarseForm_two (fun _ _=>hν.le) hκm hκ4 P).sub (memLp_const _)

theorem integrable_corrector_energy (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (hκ2 : ∀ x i j,MemLp (fun ω=>κ ω x i j) 2 μ)
    (P : Datum d) (z : Ω→Site d→ℝ)
    (hz : ∀ ω,let Z := U.minimiser hU (fun _ _=>hν) (κ ω) P
      ∀ e∈U.edges,grad (z ω) e.1 e.2=(U.residual (fun _ _=>ν) (κ ω) Z-Z.1) e.1 e.2) :
    Integrable (fun ω=>ν*U.edgeInner (grad (z ω)) (grad (z ω))) μ := by
  have he : (fun ω=>ν*U.edgeInner (grad (z ω)) (grad (z ω)))=
      fun ω=>U.coarseForm (fun _ _=>ν) (κ ω) P.1 P.2-2*∑ i,P.1 i*P.2 i :=
    funext fun ω=>U.corrector_energy_eq_coarseDefect hsize hU hν (κ ω) P (z ω) (hz ω)
  rw [he]
  exact (U.integrable_coarseForm (fun _ _=>hν.le) hκm hκ2 P).sub (integrable_const _)

/-- The restriction of the gradient of an arbitrary choice of corrector is
measurable on actual cell edges; no measurable choice of constants is needed. -/
theorem measurable_corrector_grad_apply (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    {κ : Ω→Site d→Fin d→Fin d→ℝ} (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (P : Datum d) (z : Ω→Site d→ℝ)
    (hz : ∀ ω,let Z := U.minimiser hU (fun _ _=>hν) (κ ω) P
      ∀ e∈U.edges,grad (z ω) e.1 e.2=(U.residual (fun _ _=>ν) (κ ω) Z-Z.1) e.1 e.2)
    {e : Site d × Fin d} (he : e∈U.edges) :
    Measurable fun ω=>grad (z ω) e.1 e.2 := by
  let g : EdgePair d→ₗ[ℝ] ℝ :=
    { toFun := fun Z=>Z.1 e.1 e.2
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  have hm := U.measurable_minimiser_eval hU (fun _ _=>hν) hκ P g
  have hr := U.measurable_minimiser_residual_apply hU hν hκ P e.1 e.2
  have heq : (fun ω=>grad (z ω) e.1 e.2)=
      fun ω=>U.residual (fun _ _=>ν) (κ ω) (U.minimiser hU (fun _ _=>hν) (κ ω) P) e.1 e.2-
        (U.minimiser hU (fun _ _=>hν) (κ ω) P).1 e.1 e.2 :=
    funext fun ω=>hz ω e he
  rw [heq]
  exact hr.sub hm

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Partition
open Finset MeasureTheory Matrix
open scoped Matrix ENNReal
variable {d : ℕ} {U : Box d} (P : Partition U)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Square integrability of the large-cell energy follows from the normalized
coarse-matrix second moments on the partition, without fourth moments of the
stream coefficients. -/
theorem memLp_corrector_energy_two_of_cells (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (s p : Fin d→ℝ) (hs : ∀ i,0<s i)
    (hD : ∀ k : P.Index,MemLp (fun ω=>‖((P.cell k).normalizedCoarseMatrix
      (P.cell_volume_pos k) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖) 2 μ)
    (z : Ω→Site d→ℝ) (w : P.Index→Ω→Site d→ℝ)
    (hz : ∀ ω,let Z := U.minimiser hU (fun _ _=>hν) (κ ω) (datumEquiv d (Box.normalizationWeight s*Sum.elim p p))
      ∀ e∈U.edges,grad (z ω) e.1 e.2=(U.residual (fun _ _=>ν) (κ ω) Z-Z.1) e.1 e.2)
    (hw : ∀ k ω,let B := P.cell k
      let W := B.minimiser (P.cell_volume_pos k) (fun _ _=>hν) (κ ω) (datumEquiv d (Box.normalizationWeight s*Sum.elim p p))
      ∀ e∈B.edges,grad (w k ω) e.1 e.2=(B.residual (fun _ _=>ν) (κ ω) W-W.1) e.1 e.2) :
    MemLp (fun ω=>ν*U.edgeInner (grad (z ω)) (grad (z ω))) 2 μ := by
  let X := datumEquiv d (Box.normalizationWeight s*Sum.elim p p)
  let E := fun ω=>ν*U.edgeInner (grad (z ω)) (grad (z ω))
  let D := fun (k : P.Index) ω=>‖((P.cell k).normalizedCoarseMatrix
    (P.cell_volume_pos k) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖
  let A := ∑ i,p i^2
  have hE : Measurable E := by
    have he : E=fun ω=>U.coarseForm (fun _ _=>ν) (κ ω) X.1 X.2-2*∑ i,X.1 i*X.2 i :=
      funext fun ω=>U.corrector_energy_eq_coarseDefect hsize hU hν (κ ω) X (z ω) (hz ω)
    rw [he]
    exact (U.measurable_coarseForm (fun _ _=>hν.le) hκm X).sub measurable_const
  have hDom : MemLp (fun ω=>2*A*∑ k : P.Index,P.cellFraction k*D k ω) 2 μ :=
    (memLp_finsetSum _ (fun k _=>(hD k).const_mul (P.cellFraction k))).const_mul (2*A)
  apply hDom.mono' hE.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hν.le (U.edgeInner_self_nonneg _))]
  exact P.normalizedCorrector_energy_le_cells hsize hU hν (κ ω) s p hs (z ω) (fun k=>w k ω) (hz ω) (fun k=>hw k ω)

omit [IsProbabilityMeasure μ] in
/-- Equation (adjoint.second.moment) in squared integral form, using the
actual pointwise normalized coarse matrices. -/
theorem integral_corrector_energy_sq_le (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν ε : ℝ} (hν : 0<ν) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (s p : Fin d→ℝ) (hs : ∀ i,0<s i)
    (hD : ∀ k : P.Index,MemLp (fun ω=>‖((P.cell k).normalizedCoarseMatrix
      (P.cell_volume_pos k) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖) 2 μ)
    (hε : ∀ k : P.Index,(∫ ω,‖((P.cell k).normalizedCoarseMatrix
      (P.cell_volume_pos k) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖^2 ∂μ)≤ε^2)
    (z : Ω→Site d→ℝ) (w : P.Index→Ω→Site d→ℝ)
    (hz : ∀ ω,let Z := U.minimiser hU (fun _ _=>hν) (κ ω) (datumEquiv d (Box.normalizationWeight s*Sum.elim p p))
      ∀ e∈U.edges,grad (z ω) e.1 e.2=(U.residual (fun _ _=>ν) (κ ω) Z-Z.1) e.1 e.2)
    (hw : ∀ k ω,let B := P.cell k
      let W := B.minimiser (P.cell_volume_pos k) (fun _ _=>hν) (κ ω) (datumEquiv d (Box.normalizationWeight s*Sum.elim p p))
      ∀ e∈B.edges,grad (w k ω) e.1 e.2=(B.residual (fun _ _=>ν) (κ ω) W-W.1) e.1 e.2) :
    (∫ ω,(ν*U.edgeInner (grad (z ω)) (grad (z ω)))^2 ∂μ)≤
      4*(∑ i,p i^2)^2*ε^2 := by
  let X := datumEquiv d (Box.normalizationWeight s*Sum.elim p p)
  let E := fun ω=>ν*U.edgeInner (grad (z ω)) (grad (z ω))
  let D := fun (k : P.Index) ω=>‖((P.cell k).normalizedCoarseMatrix
      (P.cell_volume_pos k) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖
  let A := ∑ i,p i^2
  have hA : 0≤A := Finset.sum_nonneg fun i _=>sq_nonneg _
  have hfrac (k : P.Index) : 0≤P.cellFraction k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpoint (ω : Ω) : (E ω)^2≤4*A^2*∑ k : P.Index,P.cellFraction k*(D k ω)^2 := by
    have hE : 0≤E ω := mul_nonneg hν.le (U.edgeInner_self_nonneg _)
    have hb := P.normalizedCorrector_energy_le_cells hsize hU hν (κ ω) s p hs (z ω) (fun k=>w k ω) (hz ω) (fun k=>hw k ω)
    change E ω≤2*A*∑ k : P.Index,P.cellFraction k*D k ω at hb
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset P.Index)
      (r:=fun k=>P.cellFraction k*D k ω) (f:=P.cellFraction) (g:=fun k=>P.cellFraction k*(D k ω)^2)
      (fun k _=>hfrac k) (fun k _=>mul_nonneg (hfrac k) (sq_nonneg _)) (fun k _=>by ring_nf; rfl)
    rw [P.sum_cellFraction hsize,one_mul] at hcs
    calc
      _ ≤ (2*A*∑ k : P.Index,P.cellFraction k*D k ω)^2 := pow_le_pow_left₀ hE hb 2
      _ = 4*A^2*(∑ k : P.Index,P.cellFraction k*D k ω)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcs (by positivity)
  have hEi : Integrable (fun ω=>(E ω)^2) μ :=
    (P.memLp_corrector_energy_two_of_cells hsize hU hν hκm s p hs hD z w hz hw).integrable_sq
  have hDi (k : P.Index) : Integrable (fun ω=>P.cellFraction k*(D k ω)^2) μ :=
    ((hD k).integrable_sq).const_mul _
  have hSi : Integrable (fun ω=>∑ k : P.Index,P.cellFraction k*(D k ω)^2) μ :=
    integrable_finsetSum _ (fun k _=>hDi k)
  have hI := integral_mono_ae hEi (hSi.const_mul (4*A^2)) (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul,integral_finsetSum _ (fun k _=>hDi k)] at hI
  simp_rw [integral_const_mul] at hI
  refine hI.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ ∑ k : P.Index,P.cellFraction k*ε^2 :=
      Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (hε k) (hfrac k)
    _ = ε^2 := by rw [← Finset.sum_mul,P.sum_cellFraction hsize,one_mul]

end OrientedLines.Discrete.Partition

namespace OrientedLines.Discrete.Box
open Finset MeasureTheory
variable {d : ℕ} (U B : Box d)
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem measurable_streamOp_family {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j)
    {F : Ω→Site d→Fin d→ℝ} (hF : ∀ x i,Measurable fun ω=>F ω x i)
    (x : Site d) (i : Fin d) :
    Measurable fun ω=>B.streamOp (κ ω) (F ω) x i := by
  unfold streamOp streamNum
  refine (Finset.measurable_sum _ fun p _=>?_).div_const _
  have ha : Measurable fun ω=>faceA (F ω) p.1 p.2.1 p.2.2 :=
    ((hF _ _).add (hF _ _)).div_const _
  have hb : Measurable fun ω=>faceB (F ω) p.1 p.2.1 p.2.2 :=
    ((hF _ _).add (hF _ _)).div_const _
  refine (measurable_const.mul (hκ p.1 p.2.1 p.2.2)).mul ?_
  have hm (e : Site d × Fin d) (f : Ω→ℝ) (hf : Measurable f) :
      Measurable fun ω=>if (x,i)=e then f ω/2 else 0 := by
    by_cases he : (x,i)=e
    · simpa only [if_pos he] using hf.div_const 2
    · simp only [if_neg he]; exact measurable_const
  exact (((hm _ _ hb).add (hm _ _ hb)).sub (hm _ _ ha)).sub (hm _ _ ha)

/-- Mean flux on a subcell is measurable for any choice of the global
corrector, even though its additive constant is not fixed. -/
theorem measurable_corrector_subcell_meanFlux (hBU : B.edges⊆U.edges)
    (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    {κ : Ω→Site d→Fin d→Fin d→ℝ} (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (P : Datum d) (z : Ω→Site d→ℝ)
    (hz : ∀ ω,let Z := U.minimiser hU (fun _ _=>hν) (κ ω) P
      ∀ e∈U.edges,grad (z ω) e.1 e.2=(U.residual (fun _ _=>ν) (κ ω) Z-Z.1) e.1 e.2)
    (i : Fin d) : Measurable fun ω=>B.edgeMean (B.adjointFlux ν (κ ω) (z ω)) i := by
  let Z := fun ω=>U.minimiser hU (fun _ _=>hν) (κ ω) P
  let F := fun ω=>U.residual (fun _ _=>ν) (κ ω) (Z ω)-(Z ω).1
  have hF (x : Site d) (j : Fin d) : Measurable fun ω=>F ω x j := by
    let g : EdgePair d→ₗ[ℝ] ℝ :=
      { toFun := fun Z=>Z.1 x j
        map_add' := fun _ _=>rfl
        map_smul' := fun _ _=>rfl }
    exact (U.measurable_minimiser_residual_apply hU hν hκ P x j).sub
      (U.measurable_minimiser_eval hU (fun _ _=>hν) hκ P g)
  have heq : (fun ω=>B.edgeMean (B.adjointFlux ν (κ ω) (z ω)) i)=
      fun ω=>B.edgeMean (-(ν • F ω)+B.streamOp (κ ω) (F ω)) i := by
    funext ω
    have h := B.streamOp_congr (κ ω) (fun e he=>hz ω e (hBU he))
    rw [adjointFlux,h]
    apply B.edgeMean_congr i
    intro e he
    simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,hz ω e (hBU he),F,Z]
  rw [heq]
  unfold edgeMean
  refine (Finset.measurable_sum _ fun x _=>?_).div_const _
  change Measurable fun ω=>B.edgeWeight x i*(-(ν*F ω x i)+B.streamOp (κ ω) (F ω) x i)
  exact measurable_const.mul (((hF x i).const_mul ν).neg.add (B.measurable_streamOp_family hκ hF x i))

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Partition
open Finset MeasureTheory Matrix
open scoped Matrix ENNReal
variable {d : ℕ} {U : Box d} (P : Partition U)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Equation (fluxmean), with the stationarity equalities for the expected
cell energies stated explicitly. -/
theorem integrable_and_integral_meanFlux_on_good_le (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν C ε g : ℝ} (hν : 0<ν) (hC : 0<C)
    {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (hκ2 : ∀ x i j,MemLp (fun ω=>κ ω x i j) 2 μ)
    (hκ : ∀ ω x i j,κ ω x i j= -κ ω x j i)
    (s p : Fin d→ℝ) (hs : ∀ i,0<s i)
    (G : Set Ω) (hG : MeasurableSet G)
    (hupper : ∀ ω∈G,∀ k (p q : Fin d→ℝ),(P.cell k).coarseForm (fun _ _=>ν) (κ ω) p q≤
      C*(∑ i,(s i*p i^2+(s i)⁻¹*q i^2)))
    (hD : ∀ k : P.Index,MemLp (fun ω=>‖((P.cell k).normalizedCoarseMatrix
      (P.cell_volume_pos k) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖) 2 μ)
    (hε : ∀ k : P.Index,(∫ ω,‖((P.cell k).normalizedCoarseMatrix
      (P.cell_volume_pos k) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖^2 ∂μ)≤ε^2)
    (z : Ω→Site d→ℝ) (w : P.Index→Ω→Site d→ℝ)
    (hz : ∀ ω,let Z := U.minimiser hU (fun _ _=>hν) (κ ω) (datumEquiv d (Box.normalizationWeight s*Sum.elim p p))
      ∀ e∈U.edges,grad (z ω) e.1 e.2=(U.residual (fun _ _=>ν) (κ ω) Z-Z.1) e.1 e.2)
    (hw : ∀ k ω,let B := P.cell k
      let W := B.minimiser (P.cell_volume_pos k) (fun _ _=>hν) (κ ω) (datumEquiv d (Box.normalizationWeight s*Sum.elim p p))
      ∀ e∈B.edges,grad (w k ω) e.1 e.2=(B.residual (fun _ _=>ν) (κ ω) W-W.1) e.1 e.2)
    (hstationary : ∀ k : P.Index,(∫ ω,ν*(P.cell k).edgeInner (grad (w k ω)) (grad (w k ω)) ∂μ)=g) :
    Integrable (G.indicator (fun ω=>∑ k : P.Index,P.cellFraction k*
      (∑ i,(s i)⁻¹*((P.cell k).edgeMean ((P.cell k).adjointFlux ν (κ ω) (z ω)) i)^2))) μ ∧
    (∫ ω,G.indicator (fun ω=>∑ k : P.Index,P.cellFraction k*
      (∑ i,(s i)⁻¹*((P.cell k).edgeMean ((P.cell k).adjointFlux ν (κ ω) (z ω)) i)^2)) ω ∂μ)≤
      8*C*(g-(∫ ω,ν*U.edgeInner (grad (z ω)) (grad (z ω)) ∂μ))+
        4*(∑ i,p i^2)*ε^2 := by
  let X := datumEquiv d (Box.normalizationWeight s*Sum.elim p p)
  let A := ∑ i,p i^2
  let E := fun ω=>ν*U.edgeInner (grad (z ω)) (grad (z ω))
  let Ec := fun (k : P.Index) ω=>ν*(P.cell k).edgeInner (grad (w k ω)) (grad (w k ω))
  let D := fun ω=>(∑ k : P.Index,P.cellFraction k*Ec k ω)-E ω
  let H := fun ω=>∑ k : P.Index,P.cellFraction k*
    ‖((P.cell k).normalizedCoarseMatrix (P.cell_volume_pos k) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖^2
  let F := fun ω=>∑ k : P.Index,P.cellFraction k*
    (∑ i,(s i)⁻¹*((P.cell k).edgeMean ((P.cell k).adjointFlux ν (κ ω) (z ω)) i)^2)
  have hA : 0≤A := Finset.sum_nonneg fun i _=>sq_nonneg _
  have hfrac (k : P.Index) : 0≤P.cellFraction k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hF : Measurable F := by
    apply Finset.measurable_sum
    intro k _
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i _
    exact ((U.measurable_corrector_subcell_meanFlux (P.cell k) (P.cell_edges_subset k)
      hU hν hκm X z hz i).pow_const 2).const_mul _
  have hFnn (ω : Ω) : 0≤F ω := Finset.sum_nonneg fun k _=>mul_nonneg (hfrac k)
    (Finset.sum_nonneg fun i _=>mul_nonneg (inv_nonneg.mpr (hs i).le) (sq_nonneg _))
  have hHnn (ω : Ω) : 0≤H ω := Finset.sum_nonneg fun k _=>mul_nonneg (hfrac k) (sq_nonneg _)
  have hdef (ω : Ω) : D ω=
      (∑ k : P.Index,P.cellFraction k*(P.cell k).coarseForm (fun _ _=>ν) (κ ω) X.1 X.2)-
        U.coarseForm (fun _ _=>ν) (κ ω) X.1 X.2 := by
    have he := U.corrector_energy_eq_coarseDefect hsize hU hν (κ ω) X (z ω) (hz ω)
    have hec (k : P.Index) := (P.cell k).corrector_energy_eq_coarseDefect (P.cell_size_pos k)
      (P.cell_volume_pos k) hν (κ ω) X (w k ω) (hw k ω)
    dsimp [D,Ec,E]
    rw [he]
    simp_rw [hec,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,P.sum_cellFraction hsize,one_mul]
    ring
  have hDnn (ω : Ω) : 0≤D ω := by
    rw [hdef]
    have hh := P.sum_adjoint_grad_comparison hU hν (κ ω) X.1 X.2 (z ω) (fun k=>w k ω) (hz ω) (fun k=>hw k ω)
    have hn : 0≤∑ k : P.Index,P.cellFraction k*(ν*(P.cell k).edgeInner
        (grad (z ω)-grad (w k ω)) (grad (z ω)-grad (w k ω))) :=
      Finset.sum_nonneg fun k _=>mul_nonneg (hfrac k) (mul_nonneg hν.le ((P.cell k).edgeInner_self_nonneg _))
    linarith only [hh,hn]
  have hpoint (ω : Ω) : G.indicator F ω≤8*C*D ω+4*A*H ω := by
    by_cases hω : ω∈G
    · rw [Set.indicator_of_mem hω,hdef]
      exact P.sum_adjointFlux_mean_sq_le hU hν hC (κ ω) (hκ ω) s p hs (hupper ω hω)
        (z ω) (fun k=>w k ω) (hz ω) (fun k=>hw k ω)
    · rw [Set.indicator_of_notMem hω]
      exact add_nonneg (mul_nonneg (by positivity) (hDnn ω))
        (mul_nonneg (by positivity) (hHnn ω))
  have hEi : Integrable E μ := U.integrable_corrector_energy hsize hU hν hκm hκ2 X z hz
  have hEci (k : P.Index) : Integrable (Ec k) μ :=
    (P.cell k).integrable_corrector_energy (P.cell_size_pos k) (P.cell_volume_pos k) hν hκm hκ2 X (w k)
      (hw k)
  have hEi' : ∀ k : P.Index,Integrable (fun ω=>P.cellFraction k*Ec k ω) μ :=
    fun k=>(hEci k).const_mul _
  have hDi : Integrable D μ := (integrable_finsetSum _ (fun k _=>hEi' k)).sub hEi
  have hHi' : ∀ k : P.Index,Integrable (fun ω=>P.cellFraction k*
      ‖((P.cell k).normalizedCoarseMatrix (P.cell_volume_pos k) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖^2) μ :=
    fun k=>((hD k).integrable_sq).const_mul _
  have hHi : Integrable H μ := integrable_finsetSum _ (fun k _=>hHi' k)
  have hRi := (hDi.const_mul (8*C)).add (hHi.const_mul (4*A))
  have hFi : Integrable (G.indicator F) μ := by
    apply hRi.mono' (hF.indicator hG).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    have hn : 0≤G.indicator F ω := Set.indicator_nonneg (fun ω _=>hFnn ω) _
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact hpoint ω
  have hI := integral_mono_ae hFi hRi (Filter.Eventually.of_forall hpoint)
  change (∫ ω,G.indicator F ω ∂μ)≤∫ ω,8*C*D ω+4*A*H ω ∂μ at hI
  rw [integral_add (hDi.const_mul (8*C)) (hHi.const_mul (4*A)),integral_const_mul,integral_const_mul] at hI
  change ∀ k : P.Index,(∫ ω,Ec k ω ∂μ)=g at hstationary
  have hDmean : (∫ ω,D ω ∂μ)=g-(∫ ω,E ω ∂μ) := by
    unfold D
    rw [integral_sub (integrable_finsetSum _ (fun k _=>hEi' k)) hEi,integral_finsetSum _ (fun k _=>hEi' k)]
    simp_rw [integral_const_mul,hstationary,← Finset.sum_mul,P.sum_cellFraction hsize,one_mul]
  have hHmean : (∫ ω,H ω ∂μ)≤ε^2 := by
    unfold H
    rw [integral_finsetSum _ (fun k _=>hHi' k)]
    simp_rw [integral_const_mul]
    calc
      _ ≤ ∑ k : P.Index,P.cellFraction k*ε^2 :=
        Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (hε k) (hfrac k)
      _ = _ := by rw [← Finset.sum_mul,P.sum_cellFraction hsize,one_mul]
  rw [hDmean] at hI
  exact ⟨hFi,hI.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hHmean (by positivity)))⟩

theorem integral_meanFlux_on_good_le (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν C ε g : ℝ} (hν : 0<ν) (hC : 0<C)
    {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (hκ2 : ∀ x i j,MemLp (fun ω=>κ ω x i j) 2 μ)
    (hκ : ∀ ω x i j,κ ω x i j= -κ ω x j i)
    (s p : Fin d→ℝ) (hs : ∀ i,0<s i)
    (G : Set Ω) (hG : MeasurableSet G)
    (hupper : ∀ ω∈G,∀ k (p q : Fin d→ℝ),(P.cell k).coarseForm (fun _ _=>ν) (κ ω) p q≤
      C*(∑ i,(s i*p i^2+(s i)⁻¹*q i^2)))
    (hD : ∀ k : P.Index,MemLp (fun ω=>‖((P.cell k).normalizedCoarseMatrix
      (P.cell_volume_pos k) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖) 2 μ)
    (hε : ∀ k : P.Index,(∫ ω,‖((P.cell k).normalizedCoarseMatrix
      (P.cell_volume_pos k) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖^2 ∂μ)≤ε^2)
    (z : Ω→Site d→ℝ) (w : P.Index→Ω→Site d→ℝ)
    (hz : ∀ ω,let Z := U.minimiser hU (fun _ _=>hν) (κ ω) (datumEquiv d (Box.normalizationWeight s*Sum.elim p p))
      ∀ e∈U.edges,grad (z ω) e.1 e.2=(U.residual (fun _ _=>ν) (κ ω) Z-Z.1) e.1 e.2)
    (hw : ∀ k ω,let B := P.cell k
      let W := B.minimiser (P.cell_volume_pos k) (fun _ _=>hν) (κ ω) (datumEquiv d (Box.normalizationWeight s*Sum.elim p p))
      ∀ e∈B.edges,grad (w k ω) e.1 e.2=(B.residual (fun _ _=>ν) (κ ω) W-W.1) e.1 e.2)
    (hstationary : ∀ k : P.Index,(∫ ω,ν*(P.cell k).edgeInner (grad (w k ω)) (grad (w k ω)) ∂μ)=g) :
    (∫ ω,G.indicator (fun ω=>∑ k : P.Index,P.cellFraction k*
      (∑ i,(s i)⁻¹*((P.cell k).edgeMean ((P.cell k).adjointFlux ν (κ ω) (z ω)) i)^2)) ω ∂μ)≤
      8*C*(g-(∫ ω,ν*U.edgeInner (grad (z ω)) (grad (z ω)) ∂μ))+
        4*(∑ i,p i^2)*ε^2 :=
  (P.integrable_and_integral_meanFlux_on_good_le hsize hU hν hC hκm hκ2 hκ s p hs G hG hupper hD hε z w hz hw hstationary).2

end OrientedLines.Discrete.Partition
