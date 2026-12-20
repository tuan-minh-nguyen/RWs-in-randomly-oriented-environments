module

public import OrientedLines.Discrete.CellTranslation
public import OrientedLines.Model.DyadicProjection
public import OrientedLines.Discrete.UniformPartition
public import OrientedLines.Discrete.AdjointResponse
public import OrientedLines.Model.StreamBand
public import OrientedLines.Model.DoublyStochastic
/-! # Mean-energy comparison: the lower bound

Subadditivity and stationarity give the first inequality of (meanstep)
for the actual normalized matrices.
-/

@[expose] public section

open Finset MeasureTheory Matrix
open scoped Matrix ENNReal
namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

theorem dot_normalizedCoarseMatrix_eq_coarseForm (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (κ : Site d→Fin d→Fin d→ℝ) (s : Fin d→ℝ)
    (c : Fin d⊕Fin d→ℝ) :
    c ⬝ᵥ (U.normalizedCoarseMatrix hU hν κ s *ᵥ c)=
      U.coarseForm (fun _ _=>ν) κ (datumEquiv d (normalizationWeight s*c)).1
        (datumEquiv d (normalizationWeight s*c)).2 := by
  rw [←U.dotProduct_coarseMatrix hU (fun _ _=>hν) κ (normalizationWeight s*c)]
  have hd (v w : Fin d ⊕ Fin d→ℝ) : Matrix.diagonal v *ᵥ w=v*w := by
    funext j; exact Matrix.mulVec_diagonal v w j
  rw [normalizedCoarseMatrix,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hd,hd]
  unfold dotProduct
  exact Finset.sum_congr rfl fun i _=>by simp only [Pi.mul_apply]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem integral_coarseForm_eq_of_size_eq (V : Box d)
    (hU : 0<U.volume) (hUV : U.size=V.size)
    (ν : ℝ) (κ : Ω→Site d→Fin d→Fin d→ℝ)
    (τ : Site d→Ω≃ᵐ Ω) (hτ : ∀ a,MeasurePreserving (τ a) μ μ)
    (hκ : ∀ a ω x i j,κ ω (siteShift a x) i j=κ (τ a ω) x i j)
    (z : Datum d) :
    (∫ ω,V.coarseForm (fun _ _=>ν) (κ ω) z.1 z.2 ∂μ)=
      ∫ ω,U.coarseForm (fun _ _=>ν) (κ ω) z.1 z.2 ∂μ := by
  rw [←U.shifted_eq_of_size_eq V hUV]
  exact U.integral_coarseForm_shift_eq _ hU ν κ _ (hτ _) (hκ _) z

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Partition
variable {d : ℕ} {U : Box d} (P : Partition U)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem integral_coarseForm_le_cell_of_equal_size (Q : Box d)
    (hU : 0<U.volume) (hsize : ∀ i,0<U.size i) (hQ : 0<Q.volume)
    (hcell : ∀ k : P.Index,(P.cell k).size=Q.size)
    {ν : ℝ} (hν : 0<ν) (κ : Ω→Site d→Fin d→Fin d→ℝ)
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (hκ2 : ∀ x i j,MemLp (fun ω=>κ ω x i j) 2 μ)
    (τ : Site d→Ω≃ᵐ Ω) (hτ : ∀ a,MeasurePreserving (τ a) μ μ)
    (hκ : ∀ a ω x i j,κ ω (siteShift a x) i j=κ (τ a ω) x i j)
    (z : Datum d) :
    (∫ ω,U.coarseForm (fun _ _=>ν) (κ ω) z.1 z.2 ∂μ)≤
      ∫ ω,Q.coarseForm (fun _ _=>ν) (κ ω) z.1 z.2 ∂μ := by
  have hpt (ω : Ω) : U.coarseForm (fun _ _=>ν) (κ ω) z.1 z.2≤
      ∑ k : P.Index,P.cellFraction k*(P.cell k).coarseForm (fun _ _=>ν) (κ ω) z.1 z.2 := by
    exact P.coarseForm_le_sum_coarseForm hU (fun _ _=>hν) (κ ω)
      (U.isAdmissible_minimiser hU (fun _ _=>hν) (κ ω) z)
      (fun w hw=>U.energy_minimiser_le hU (fun _ _=>hν) (κ ω) z hw)
      (fun k=>(P.cell k).isAdmissible_minimiser (P.cell_volume_pos k) (fun _ _=>hν) (κ ω) z)
      (fun k w hw=>(P.cell k).energy_minimiser_le (P.cell_volume_pos k) (fun _ _=>hν) (κ ω) z hw)
  have hI (B : Box d) := B.integrable_coarseForm (fun _ _=>hν.le) hκm hκ2 z
  have hIc (k : P.Index) : Integrable (fun ω=>P.cellFraction k*(P.cell k).coarseForm (fun _ _=>ν) (κ ω) z.1 z.2) μ :=
    (hI (P.cell k)).const_mul _
  calc
    _ ≤ ∫ ω,∑ k : P.Index,P.cellFraction k*(P.cell k).coarseForm (fun _ _=>ν) (κ ω) z.1 z.2 ∂μ :=
      integral_mono (hI U) (integrable_finsetSum _ fun k _=>hIc k) hpt
    _ = ∑ k : P.Index,P.cellFraction k*(∫ ω,(P.cell k).coarseForm (fun _ _=>ν) (κ ω) z.1 z.2 ∂μ) := by
      rw [integral_finsetSum _ fun k _=>hIc k]
      simp_rw [integral_const_mul]
    _ = _ := by
      simp_rw [fun k=>Q.integral_coarseForm_eq_of_size_eq (P.cell k) hQ (hcell k).symm ν κ τ hτ hκ z]
      rw [←Finset.sum_mul,P.sum_cellFraction hsize,one_mul]

/-- The lower bound in (meanstep), for every normalized datum, when the
larger cube is partitioned into equal copies of the smaller cube. -/
theorem integral_normalizedCoarseMatrix_le_cell (Q : Box d)
    (hU : 0<U.volume) (hsize : ∀ i,0<U.size i) (hQ : 0<Q.volume)
    (hcell : ∀ k : P.Index,(P.cell k).size=Q.size)
    {ν : ℝ} (hν : 0<ν) (κ : Ω→Site d→Fin d→Fin d→ℝ)
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (hκ2 : ∀ x i j,MemLp (fun ω=>κ ω x i j) 2 μ)
    (τ : Site d→Ω≃ᵐ Ω) (hτ : ∀ a,MeasurePreserving (τ a) μ μ)
    (hκ : ∀ a ω x i j,κ ω (siteShift a x) i j=κ (τ a ω) x i j)
    (s : Fin d→ℝ) (c : Fin d⊕Fin d→ℝ) :
    (∫ ω,c ⬝ᵥ (U.normalizedCoarseMatrix hU hν (κ ω) s *ᵥ c) ∂μ)≤
      ∫ ω,c ⬝ᵥ (Q.normalizedCoarseMatrix hQ hν (κ ω) s *ᵥ c) ∂μ := by
  simp_rw [Box.dot_normalizedCoarseMatrix_eq_coarseForm]
  exact P.integral_coarseForm_le_cell_of_equal_size Q hU hsize hQ hcell hν κ hκm hκ2 τ hτ hκ _

end OrientedLines.Discrete.Partition

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
theorem measurable_multiplierPlaquette (m : StreamMultipliers dfix (2*Real.pi))
    (x : Site 3) (k l : Axis) :
    Measurable fun ω=>multiplierPlaquette m ω x k l := by
  have hm (a b : Axis) : Measurable (streamEntry' (fun i j=>multiplierField i (m i j)) a b) := by
    unfold streamEntry'
    split_ifs
    · exact Complex.measurable_re.comp (Lp.stronglyMeasurable _).measurable
    all_goals exact measurable_const
  exact (measurable_const.mul ((hm l k).sub (hm k l))).comp (measurable_translate x)

theorem multiplierPlaquette_shift (m : StreamMultipliers dfix (2*Real.pi))
    (a : Site 3) (ω : Environment dfix) (x : Site 3) (k l : Axis) :
    multiplierPlaquette m ω (siteShift a x) k l =
      multiplierPlaquette m (translate a ω) x k l := by
  unfold multiplierPlaquette stationaryPlaquette
  congr 1
  change translate (x+a) ω=translate x (translate a ω)
  exact (translate_translate x a ω).symm

/-- The lower inequality of (meanstep) for the actual line environment at
the larger cutoff. -/
theorem integral_normalizedCoarseMatrix_multiplierPlaquette_le
    (U Q : Box 3) (P : Partition U)
    (hU : 0<U.volume) (hsize : ∀ i,0<U.size i) (hQ : 0<Q.volume)
    (hcell : ∀ k : P.Index,(P.cell k).size=Q.size)
    {ν : ℝ} (hν : 0<ν) (m : StreamMultipliers dfix (2*Real.pi))
    (s : Axis→ℝ) (c : Axis⊕Axis→ℝ) :
    (∫ ω,c ⬝ᵥ (U.normalizedCoarseMatrix hU hν (multiplierPlaquette m ω) s *ᵥ c) ∂environmentLaw dfix)≤
      ∫ ω,c ⬝ᵥ (Q.normalizedCoarseMatrix hQ hν (multiplierPlaquette m ω) s *ᵥ c) ∂environmentLaw dfix := by
  exact P.integral_normalizedCoarseMatrix_le_cell Q hU hsize hQ hcell hν (multiplierPlaquette m)
    (measurable_multiplierPlaquette m) (memLp_multiplierPlaquette m) translateMeasurableEquiv
    measurePreserving_translate (multiplierPlaquette_shift m) s c

end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem integral_normalizedCoarseMatrix_dyadic_mean_lower
    (U Q : Box 3) (N n : ℕ) (hU : ∀ i,U.size i=2^(N+n))
    (hQ : ∀ i,Q.size i=2^N) {ν : ℝ} (hν : 0<ν)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) (s : Axis→ℝ) (c : Axis⊕Axis→ℝ) :
    let m := dyadicStreamCutoff σ hσ (N+n)
    (∫ ω,c ⬝ᵥ (U.normalizedCoarseMatrix (U.volume_pos_iff.mpr (fun i=>by rw [hU]; positivity)) hν
      (multiplierPlaquette m ω) s *ᵥ c) ∂environmentLaw dfix)≤
      ∫ ω,c ⬝ᵥ (Q.normalizedCoarseMatrix (Q.volume_pos_iff.mpr (fun i=>by rw [hQ]; positivity)) hν
        (multiplierPlaquette m ω) s *ᵥ c) ∂environmentLaw dfix := by
  dsimp only
  let m := dyadicStreamCutoff σ hσ (N+n)
  have hs : ∀ i,U.size i=(2^n)*(2^N) := by
    intro i; rw [hU,pow_add,mul_comm]
  let P := U.uniformPartition (fun _=>2^n) (fun _=>2^N) (fun _=>by positivity) (fun _=>by positivity) hs
  have hc (k : P.Index) : (P.cell k).size=Q.size := by
    funext i
    rw [show (P.cell k).size i=2^N from Partition.uniform_cell_size _ _ _ _ _ k i,hQ]
  exact integral_normalizedCoarseMatrix_multiplierPlaquette_le U Q P _ (fun i=>by rw [hU]; positivity) _ hc hν m s c

end OrientedLines
