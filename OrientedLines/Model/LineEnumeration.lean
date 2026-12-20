module

public import OrientedLines.Model.LineStreamResponse
public import OrientedLines.Model.EnvironmentLawBasic
public import OrientedLines.Analysis.CountableGaussian

/-! # Measure-preserving enumeration of the original independent lines -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology
namespace OrientedLines

variable {dfix : ℕ}

theorem infinite_lineIndex (h : 0 < dfix) : Infinite (LineIndex dfix) := by
  let i : OrientedAxis dfix := ⟨0,by simpa using h⟩
  let j : {j : Axis // j ≠ i.1} := ⟨1,by change (1:Axis) ≠ 0; decide⟩
  let f : ℤ → LineIndex dfix := fun t => sliceIndex i (fun k => if k = j then t else 0)
  apply Infinite.of_injective f
  intro a b hab
  have h := congrFun (injective_sliceIndex i hab) j
  simpa using h

noncomputable def lineEnumeration (h : 0 < dfix) : ℕ ≃ LineIndex dfix := by
  letI := infinite_lineIndex h
  exact nonempty_equiv_of_countable.some

def lineOrientationEquiv (e : ℕ ≃ LineIndex dfix) : Environment dfix ≃ᵐ (ℕ → Bool) where
  toFun ω b := ω (e b).1 (e b).2
  invFun a i u := a (e.symm ⟨i,u⟩)
  left_inv ω := by
    funext i u
    change ω (e (e.symm ⟨i,u⟩)).1 (e (e.symm ⟨i,u⟩)).2 = ω i u
    rw [e.apply_symm_apply]
  right_inv a := by funext b; simp
  measurable_toFun := measurable_pi_lambda _ fun b =>
    (measurable_pi_apply (e b).2).comp (measurable_pi_apply (e b).1)
  measurable_invFun := measurable_pi_lambda _ fun i =>
    measurable_pi_lambda _ fun u => measurable_pi_apply _

theorem iIndepFun_lineOrientation (dfix : ℕ) :
    iIndepFun (fun b : LineIndex dfix => fun ω : Environment dfix => ω b.1 b.2)
      (environmentLaw dfix) :=
  iIndepFun_uncurry_infinitePi (ι := OrientedAxis dfix) (κ := fun i => TransversePlane i.1)
    (Ω := fun _ _ => Bool) (𝓧 := fun _ _ => Bool)
    (X := fun _ _ b => b) (fun _ _ => fairOrientation) (fun _ _ => measurable_id)

theorem measurePreserving_lineOrientationEquiv (e : ℕ ≃ LineIndex dfix) :
    MeasurePreserving (lineOrientationEquiv e) (environmentLaw dfix)
      (Measure.infinitePi fun _ : ℕ => fairOrientation) := by
  refine ⟨(lineOrientationEquiv e).measurable,?_⟩
  have h := (iIndepFun_lineOrientation dfix).precomp e.injective
  have hm (b : ℕ) : Measurable (fun ω : Environment dfix => ω (e b).1 (e b).2) :=
    (measurable_pi_apply (e b).2).comp (measurable_pi_apply (e b).1)
  have he := h.map_fun_eq_infinitePi_map hm
  change (environmentLaw dfix).map (fun ω b => ω (e b).1 (e b).2) =
    Measure.infinitePi fun _ : ℕ => fairOrientation
  rw [he]
  congr 1
  funext b
  exact map_eval_environmentLaw dfix (e b).1 (e b).2

theorem measurePreserving_lineOrientationEquiv_symm (e : ℕ ≃ LineIndex dfix) :
    MeasurePreserving (lineOrientationEquiv e).symm (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (environmentLaw dfix) :=
  (measurePreserving_lineOrientationEquiv e).symm

@[simp] theorem lineVar_lineOrientationEquiv_symm (e : ℕ ≃ LineIndex dfix)
    (a : ℕ → Bool) (b : ℕ) :
    lineVar (e b) ((lineOrientationEquiv e).symm a) = (sgn (a b) : ℝ) := by
  simp [lineVar,lineOrientationEquiv]

theorem integral_sgn_pow_three_fairOrientation : ∫ b, (sgn b : ℝ)^3 ∂fairOrientation = 0 := by
  have he : (fun b : Bool => (sgn b : ℝ)^3) = fun b => (sgn b:ℝ) := by funext b; cases b <;> norm_num [sgn]
  rw [he, integral_sgn_fairOrientation]

theorem integral_sgn_pow_two_fairOrientation : ∫ b, (sgn b : ℝ)^2 ∂fairOrientation = 1 := by
  have h : (fun b : Bool => (sgn b : ℝ)^2) = fun _ => 1 := by funext b; cases b <;> norm_num [sgn]
  rw [h,integral_const,probReal_univ,one_smul]

end OrientedLines

open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology
namespace OrientedLines
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]
theorem tendstoInMeasure_comp_measurableEquiv {X Y E I : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [SeminormedAddCommGroup E] {μ : Measure X} {ν : Measure Y}
    (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) {f : I → Y → E} {g : Y → E}
    {l : Filter I} (h : TendstoInMeasure ν f l g) :
    TendstoInMeasure μ (fun n x => f n (e x)) l (fun x => g (e x)) := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  apply (h ε hε).congr
  intro n
  rw [← he.map_eq, e.measurableEmbedding.map_apply]
  rfl

theorem tendstoInMeasure_lineField_sign (e : ℕ ≃ LineIndex dfix)
    (a : lp (fun _ : LineIndex dfix => ℝ) 2) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (fun n ω => ∑ b ∈ range n, a (e b)*(sgn (ω b):ℝ)) atTop
      (fun ω => lineField dfix a ((lineOrientationEquiv e).symm ω)) := by
  simpa only [lineVar_lineOrientationEquiv_symm] using
    tendstoInMeasure_comp_measurableEquiv (lineOrientationEquiv e).symm
      (measurePreserving_lineOrientationEquiv_symm e) (tendstoInMeasure_lineField_nat e a)

open Discrete
theorem tendstoInMeasure_stream_operator_sign (e : ℕ ≃ LineIndex dfix)
    (m : StreamMultipliers dfix T) (U : Box 3) (hU : 0 < U.volume) (ν : ℝ) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (fun n ω => ∑ b ∈ range n, (sgn (ω b):ℝ) •
        U.responseCoefficient ν (fun x k l => streamLineCoeffs m x k l (e b))) atTop
      (fun ω => U.responseCoefficient ν
        (stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j)))
          ((lineOrientationEquiv e).symm ω))) := by
  simpa only [lineVar_lineOrientationEquiv_symm] using
    tendstoInMeasure_comp_measurableEquiv (lineOrientationEquiv e).symm
      (measurePreserving_lineOrientationEquiv_symm e) (tendstoInMeasure_stream_operator_nat e m U hU ν)
end OrientedLines
