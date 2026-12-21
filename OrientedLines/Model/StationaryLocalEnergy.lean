module

public import OrientedLines.Model.LocalMomentBounds
public import OrientedLines.Model.ShiftedLocalMoments

/-! # The stationary local energy and defect of Section 5 -/

@[expose] public section
open MeasureTheory Finset Filter
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete Analysis

/-- The normalized gradient datum. -/
noncomputable def gradientDatum (a : Axis→ℝ) (i : Axis) : Datum 3 :=
  (Pi.single i (Real.sqrt (a i))⁻¹,0)

/-- The normalized flux datum. -/
noncomputable def fluxDatum (a : Axis→ℝ) (i : Axis) : Datum 3 :=
  (0,Pi.single i (Real.sqrt (a i)))

theorem correctorDatum_gradient (dfix : ℕ) (S : ℝ) (i : Axis) :
    CorrectorDatum dfix S (gradientDatum (lineWeights dfix S 1) i).1 0 := by
  right; left
  refine ⟨i,?_,rfl⟩
  funext j
  by_cases hj : j=i
  · subst j; simp [gradientDatum,one_div]
  · simp [gradientDatum,hj]

theorem correctorDatum_flux (dfix : ℕ) (S : ℝ) (i : Axis) :
    CorrectorDatum dfix S 0 (fluxDatum (lineWeights dfix S 1) i).2 := by
  right; right
  refine ⟨i,rfl,?_⟩
  funext j
  by_cases hj : j=i
  · subst j; simp [fluxDatum]
  · simp [fluxDatum,hj]

namespace Discrete.Box
variable (U : Box 3)

/-- Sum over the three normalized pairs in the manuscript. -/
noncomputable def localDefectDensity (hU : 0<U.volume) (κ : Site 3→Axis→Axis→ℝ) (a : Axis→ℝ) :
    Site 3→Axis→ℝ :=
  ∑ i : Axis,U.localPairDensity hU κ (gradientDatum a i) (fluxDatum a i)

noncomputable def localDefectBulk (hU : 0<U.volume) (κ : Site 3→Axis→Axis→ℝ) (a : Axis→ℝ) :
    Site 3→Axis→ℝ :=
  ∑ i : Axis,U.localPairBulk hU κ (gradientDatum a i) (fluxDatum a i)

noncomputable def localDefectCurrent (hU : 0<U.volume) (κ : Site 3→Axis→Axis→ℝ) (a : Axis→ℝ) :
    Site 3→Axis→ℝ :=
  ∑ i : Axis,U.localPairCurrent hU κ (gradientDatum a i) (fluxDatum a i)

theorem edgeInner_sum_right {ι : Type*} (s : Finset ι) (F : Site 3→Axis→ℝ)
    (G : ι→Site 3→Axis→ℝ) :
    U.edgeInner F (∑ i∈s,G i)=∑ i∈s,U.edgeInner F (G i) := by
  exact map_sum (U.edgeInnerBil F) G s

theorem localDefect_identity (hsize : ∀ j,0<U.size j)
    (hU : 0<U.volume) (κ : Site 3→Axis→Axis→ℝ) (a : Axis→ℝ) (η : Site 3→ℝ) :
    U.edgeInner (edgeAvg η) (U.localDefectDensity hU κ a)=
      U.edgeInner (edgeAvg η) (U.localDefectBulk hU κ a)+
      U.edgeInner (grad η) (U.localDefectCurrent hU κ a) := by
  simp only [localDefectDensity,localDefectBulk,localDefectCurrent,U.edgeInner_sum_right,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _=>U.localPairIdentity 0 hsize hU κ _ _ η

theorem localDefectDensity_nonneg (hU : 0<U.volume) (κ : Site 3→Axis→Axis→ℝ) (a : Axis→ℝ)
    (x : Site 3) (j : Axis) : 0≤U.localDefectDensity hU κ a x j := by
  unfold localDefectDensity
  simp only [Finset.sum_apply]
  exact Finset.sum_nonneg fun i _=>U.localPairDensity_nonneg hU κ _ _ x j

theorem localDefectDensity_avg (hsize : ∀ j,0<U.size j)
    (hU : 0<U.volume) (κ : Site 3→Axis→Axis→ℝ) (a : Axis→ℝ) (ha : ∀ i,0<a i) :
    U.edgeInner (fun _ _=>1) (U.localDefectDensity hU κ a)=
      ∑ i : Axis,(U.coarseForm (fun _ _=>1) κ (Pi.single i (Real.sqrt (a i))⁻¹) 0+
        U.coarseForm (fun _ _=>1) κ 0 (Pi.single i (Real.sqrt (a i)))-2) := by
  simp only [localDefectDensity,U.edgeInner_sum_right]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [U.localPairDensity_avg_eq_defect hsize,U.pairDefect_eq (fun _ _=>zero_lt_one)]
  let P := gradientDatum a i
  let Q := fluxDatum a i
  have hE (P : Datum 3) :
      U.energy (fun _ _=>1) κ (U.minimiser hU (fun _ _=>zero_lt_one) κ P)=
        U.coarseForm (fun _ _=>1) κ P.1 P.2 :=
    (U.coarseForm_eq_of_isMin (fun _ _=>zero_le_one) (U.isAdmissible_minimiser hU _ κ P)
      (fun _ hz=>U.energy_minimiser_le hU _ κ P hz)).symm
  rw [hE,hE]
  have hc := U.crossForm_of_isAdmissible hsize κ
    (U.isAdmissible_minimiser hU (fun _ _=>zero_lt_one) κ P)
    (U.isAdmissible_minimiser hU (fun _ _=>zero_lt_one) κ Q)
  have hd : (∑ j : Axis,(Pi.single i (Real.sqrt (a i))⁻¹ : Axis→ℝ) j*
      (Pi.single i (Real.sqrt (a i)) : Axis→ℝ) j)=1 := by
    rw [Finset.sum_eq_single i]
    · simp [Real.sqrt_ne_zero'.mpr (ha i)]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  change U.crossForm κ (U.minimiser hU (fun _ _=>zero_lt_one) κ P)
    (U.minimiser hU (fun _ _=>zero_lt_one) κ Q)=_ at hc
  change _=∑ j : Axis,(Pi.single i (Real.sqrt (a i))⁻¹ : Axis→ℝ) j*
    (Pi.single i (Real.sqrt (a i)) : Axis→ℝ) j at hc
  rw [hd] at hc
  change U.coarseForm (fun _ _=>1) κ P.1 P.2+U.coarseForm (fun _ _=>1) κ Q.1 Q.2-
    2*U.crossForm κ (U.minimiser hU (fun _ _=>zero_lt_one) κ P)
      (U.minimiser hU (fun _ _=>zero_lt_one) κ Q)=_
  rw [hc]
  simp [P,Q,gradientDatum,fluxDatum]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem measurable_localDefectDensity (hU : 0<U.volume) {κ : Ω→Site 3→Axis→Axis→ℝ}
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j) (a : Axis→ℝ) (x : Site 3) (i : Axis) :
    Measurable fun ω=>U.localDefectDensity hU (κ ω) a x i := by
  simp only [localDefectDensity,Finset.sum_apply]
  exact Finset.measurable_sum _ fun j _=>U.measurable_localPairDensity hU hκ _ _ x i

theorem measurable_localDefectBulk (hU : 0<U.volume) {κ : Ω→Site 3→Axis→Axis→ℝ}
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j) (a : Axis→ℝ) (x : Site 3) (i : Axis) :
    Measurable fun ω=>U.localDefectBulk hU (κ ω) a x i := by
  simp only [localDefectBulk,Finset.sum_apply]
  exact Finset.measurable_sum _ fun j _=>U.measurable_localPairBulk hU hκ _ _ x i

theorem measurable_localDefectCurrent (hU : 0<U.volume) {κ : Ω→Site 3→Axis→Axis→ℝ}
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j) (a : Axis→ℝ) (x : Site 3) (i : Axis) :
    Measurable fun ω=>U.localDefectCurrent hU (κ ω) a x i := by
  simp only [localDefectCurrent,Finset.sum_apply]
  exact Finset.measurable_sum _ fun j _=>U.measurable_localPairCurrent hU hκ _ _ x i

/-- Integrability of a nonnegative cell density follows from its total energy. -/
theorem integrable_edge_of_integrable_density (hU : 0<U.volume)
    (A : Ω→Site 3→Axis→ℝ) (hA : ∀ x i,Measurable fun ω=>A ω x i)
    (h0 : ∀ ω x i,0≤A ω x i)
    (hI : Integrable (fun ω=>U.edgeInner (fun _ _=>1) (A ω)) μ)
    (e : ↥U.edges) :
    Integrable (fun ω=>A ω e.val.1 e.val.2) μ := by
  let c := (U.volume:ℝ)/U.edgeWeight e.val.1 e.val.2
  refine (hI.const_mul c).mono' (hA _ _).aestronglyMeasurable (Eventually.of_forall fun ω=>?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (h0 ω _ _)]
  have hw := U.edgeWeight_pos e.val.1 e.val.2
  have hh := Finset.single_le_sum (s:=U.edges) (f:=fun p=>U.edgeWeight p.1 p.2*A ω p.1 p.2)
    (fun p _=>mul_nonneg (U.edgeWeight_pos p.1 p.2).le (h0 ω _ _)) e.property
  change A ω e.val.1 e.val.2≤c*U.edgeInner (fun _ _=>1) (A ω)
  unfold c Box.edgeInner
  simp only [mul_one]
  rw [div_mul_div_comm,mul_comm (U.edgeWeight _ _) (U.volume:ℝ),mul_div_mul_left _ _ (by exact_mod_cast hU.ne')]
  exact (le_div_iff₀ hw).mpr (by simpa only [mul_comm] using hh)

end Discrete.Box

end OrientedLines
