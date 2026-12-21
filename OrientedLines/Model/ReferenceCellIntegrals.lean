module

public import OrientedLines.Model.ReferenceStrip

/-! # Square integrability of the two corrections on each cell -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix

theorem IsLineForm.add {f g : Environment dfix → ℝ} (hf : IsLineForm f) (hg : IsLineForm g) :
    IsLineForm (fun ω => f ω + g ω) := by
  simpa using hf.sub (hg.const_mul (-1))

theorem memLp_streamOp_lineForms (Q : Box 3) (m : StreamMultipliers dfix (2*Real.pi))
    (F : Environment dfix → Box.EdgeField 3) (hF : ∀ x i, IsLineForm (fun ω => F ω x i))
    (x : Lattice) (i : Axis) :
    MemLp (fun ω => Q.streamOp (multiplierPlaquette m ω) (F ω) x i) 2 μ := by
  have h (y : Lattice) (j k : Axis) (g : Environment dfix → ℝ) (hg : IsLineForm g) :
      MemLp (fun ω => Q.plaquetteWeight y j k * multiplierPlaquette m ω y j k * g ω / 2) 2 μ := by
    simp_rw [div_eq_mul_inv]
    exact (((isLineForm_multiplierPlaquette m y j k).const_mul _).product hg).1.mul_const _
  have ha (y : Lattice) (j k : Axis) : IsLineForm (fun ω => faceA (F ω) y j k) := by
    simpa only [faceA,div_eq_inv_mul] using ((hF y j).add (hF (y+unit k) j)).const_mul 2⁻¹
  have hb (y : Lattice) (j k : Axis) : IsLineForm (fun ω => faceB (F ω) y j k) :=
    ha y k j
  simp_rw [Box.streamOp,Q.streamNum_eq_sum,div_eq_mul_inv]
  apply MemLp.mul_const
  refine MemLp.sub (MemLp.sub (MemLp.add ?_ ?_) ?_) ?_
  all_goals
    apply memLp_finsetSum
    intro j _
    simp_rw [← div_eq_mul_inv]
  · exact h x i j _ (hb x i j)
  · exact h (x-unit j) i j _ (hb _ i j)
  · exact h x j i _ (ha x j i)
  · exact h (x-unit j) j i _ (ha _ j i)

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (U : Box 3) (p q : Axis → ℝ)

theorem memLp_referenceLocalStreamError (Q : Box 3) (x : Lattice) (i : Axis) :
    MemLp (fun ω => referenceLocalStreamError d hs hν l n U p q Q ω x i) 2
      (environmentLaw d) :=
  (memLp_streamOp_lineForms Q _ (referenceDeltaF d hs hν l n U p q)
    (isLineForm_referenceGradientDifference d hs hν p q U l (l+n)) x i).const_mul _

noncomputable def referenceDeltaFlux (ω : Environment d) : Box.EdgeField 3 :=
  (referenceTrialPair d U l (l+n) hs hν p q ω).2 - (dyadicReferencePair d l (l+n) hs hν p q ω).2

theorem memLp_referenceDeltaFlux (x : Lattice) (i : Axis) :
    MemLp (fun ω => referenceDeltaFlux d hs hν l n U p q ω x i) 2 (environmentLaw d) := by
  let L : U.EdgeSpace →ₗ[ℝ] ℝ :=
    { toFun := fun v => U.weightedEdgeExtend v x i
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let V := fun k => bandFluxField (dfix:=d) hs hν p k
  have hV (k : ℕ) (y : Lattice) (j : Axis) :
      MemLp (fun ω => V k ω y j) 2 (environmentLaw d) :=
    (Lp.memLp _).ae_eq (coeFn_transLp y (bandFlux d hs hν p k j))
  have hi : MemLp (fun ω => ∑ k ∈ Finset.Ioc l (l+n),
      (referenceCutFlux U (V k ω) x i - V k ω x i)) 2 (environmentLaw d) := by
    apply memLp_finsetSum
    intro k _
    have hf := memLp_weightedEdgeRestrict U (V k) (hV k)
    exact (L.toContinuousLinearMap.comp_memLp' (hf.sub
      (U.gradientProjection.comp_memLp' hf))).sub (hV k x i)
  apply hi.ae_eq
  filter_upwards [ae_reference_flux_sum d l (l+n) hs hν p q (Nat.le_add_right _ _)] with ω hω
  simp only [referenceDeltaFlux,hω,referenceTrialPair,referenceBoundaryPair,Pi.sub_apply,
    Pi.add_apply,Finset.sum_apply,add_sub_add_left_eq_sub,Finset.sum_sub_distrib,V]

end OrientedLines
