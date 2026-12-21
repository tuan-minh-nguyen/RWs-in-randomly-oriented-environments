module

public import OrientedLines.Discrete.CorrectorLocalFields
public import OrientedLines.Discrete.LocalIdentity

/-! # The local density of the paired normalized minimizing fields -/

@[expose] public section
open Finset MeasureTheory
namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

/-- The two fields in the pointwise squared defect. -/
noncomputable def localPairDensity (hU : 0<U.volume) (κ : Site d→Fin d→Fin d→ℝ)
    (P P' : Datum d) : Site d→Fin d→ℝ :=
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ P
  let W := U.minimiser hU (fun _ _=>zero_lt_one) κ P'
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ P
  let ψ' := U.secondMinimisingPotential hU zero_lt_one κ P'
  (W.1-grad ψ)*(W.1-grad ψ)+(Z.1-grad ψ')*(Z.1-grad ψ')

noncomputable def localPairBulk (hU : 0<U.volume) (κ : Site d→Fin d→Fin d→ℝ)
    (P P' : Datum d) : Site d→Fin d→ℝ :=
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ P
  let W := U.minimiser hU (fun _ _=>zero_lt_one) κ P'
  U.localDatumBulk hU κ P+U.localDatumBulk hU κ P'-
    (2:ℝ) • (constField P'.1*Z.2+constField P.1*W.2)

noncomputable def localPairCurrent (hU : 0<U.volume) (κ : Site d→Fin d→Fin d→ℝ)
    (P P' : Datum d) : Site d→Fin d→ℝ :=
  U.localDatumCurrent hU κ P+U.localDatumCurrent hU κ P'-
    (2:ℝ) • U.localDatumCrossCurrent hU κ P P'

theorem localPairDensity_nonneg (hU : 0<U.volume) (κ : Site d→Fin d→Fin d→ℝ)
    (P P' : Datum d) (x : Site d) (i : Fin d) :
    0≤U.localPairDensity hU κ P P' x i := by
  dsimp only [localPairDensity,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- The local energy and cross identities combine to give the identity for the defect. -/
theorem localPairIdentity (i : Fin d) (hsize : ∀ j,0<U.size j)
    (hU : 0<U.volume) (κ : Site d→Fin d→Fin d→ℝ)
    (P P' : Datum d) (η : Site d→ℝ) :
    U.edgeInner (edgeAvg η) (U.localPairDensity hU κ P P') =
      U.edgeInner (edgeAvg η) (U.localPairBulk hU κ P P') +
      U.edgeInner (grad η) (U.localPairCurrent hU κ P P') := by
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ P
  let W := U.minimiser hU (fun _ _=>zero_lt_one) κ P'
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ P
  let ψ' := U.secondMinimisingPotential hU zero_lt_one κ P'
  have he : U.localPairDensity hU κ P P' =
      U.localDatumDensity hU κ P+U.localDatumDensity hU κ P'-
        (2:ℝ) • (W.1*grad ψ+Z.1*grad ψ') := by
    funext x j
    simp only [localPairDensity,localDatumDensity,Z,W,ψ,ψ',Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h1 := U.localDatum_identity i hsize hU κ P η
  have h2 := U.localDatum_identity i hsize hU κ P' η
  have h3 := U.minimiser_local_cross i hsize hU κ P.1 P.2 P'.1 P'.2 η
  change U.edgeInner (edgeAvg η) (W.1*grad ψ+Z.1*grad ψ') =
    U.edgeInner (edgeAvg η) (constField P'.1*Z.2+constField P.1*W.2)+
      U.edgeInner (grad η) (U.localDatumCrossCurrent hU κ P P') at h3
  rw [he]
  simp only [localPairBulk,localPairCurrent,U.edgeInner_sub_right,U.edgeInner_add_right,U.edgeInner_smul_right]
  linarith only [h1,h2,h3,U.edgeInner_add_right (edgeAvg η) (W.1*grad ψ) (Z.1*grad ψ'),
    U.edgeInner_add_right (edgeAvg η) (constField P'.1*Z.2) (constField P.1*W.2)]

/-- The actual local energy density integrates to its coarse form. -/
theorem localDatumDensity_avg (hsize : ∀ j,0<U.size j)
    (hU : 0<U.volume) (κ : Site d→Fin d→Fin d→ℝ) (P : Datum d) :
    U.edgeInner (fun _ _=>1) (U.localDatumDensity hU κ P) =
      U.coarseForm (fun _ _=>1) κ P.1 P.2 := by
  have he := U.minimiser_energy_eq_potentials hsize hU κ P.1 P.2
  simp only [U.norm_sq_weightedEdgeRestrict] at he
  unfold localDatumDensity
  rw [U.edgeInner_add_right]
  have h (F : Site d→Fin d→ℝ) :
      U.edgeInner (fun _ _=>1) (F*F)=U.edgeInner F F := by
    unfold edgeInner
    congr 1
    refine Finset.sum_congr rfl fun e _=>?_
    simp only [Pi.mul_apply]
    ring
  rw [h,h]
  exact he

theorem localPairDensity_avg_eq_defect (hsize : ∀ j,0<U.size j)
    (hU : 0<U.volume) (κ : Site d→Fin d→Fin d→ℝ) (P P' : Datum d) :
    U.edgeInner (fun _ _=>1) (U.localPairDensity hU κ P P') =
      U.pairDefect (fun _ _=>1) κ (U.minimiser hU (fun _ _=>zero_lt_one) κ P)
        (U.minimiser hU (fun _ _=>zero_lt_one) κ P') := by
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ P
  let W := U.minimiser hU (fun _ _=>zero_lt_one) κ P'
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ P
  let ψ' := U.secondMinimisingPotential hU zero_lt_one κ P'
  have hψ := (U.secondMinimisingPotential_spec hsize hU zero_lt_one κ P).1
  have hψ' := (U.secondMinimisingPotential_spec hsize hU zero_lt_one κ P').1
  have hres (Q : Datum d) : U.residual (fun _ _=>1) κ (U.minimiser hU (fun _ _=>zero_lt_one) κ Q) =
      U.residualHom κ (U.minimiser hU (fun _ _=>zero_lt_one) κ Q) := by
    simp only [residual,inv_one]
    funext x i
    simp [mulHom_apply]
  rw [hres P] at hψ
  rw [hres P'] at hψ'
  change ∀ e∈U.edges,grad ψ e.1 e.2=U.residualHom κ Z e.1 e.2 at hψ
  change ∀ e∈U.edges,grad ψ' e.1 e.2=U.residualHom κ W e.1 e.2 at hψ' 
  unfold localPairDensity pairDefect
  simp only [U.edgeInner_add_right]
  have h1 : ∀ F G : Site d→Fin d→ℝ, U.edgeInner (fun _ _=>1) (F*F)=U.edgeInner F F :=
    fun F _=>by unfold edgeInner; congr 1; exact Finset.sum_congr rfl fun e _=>by simp only [Pi.mul_apply]; ring
  rw [h1 _ 0,h1 _ 0]
  change U.edgeInner (W.1-grad ψ) (W.1-grad ψ)+U.edgeInner (Z.1-grad ψ') (Z.1-grad ψ')=_
  have hmul (F : Site d→Fin d→ℝ) : mulHom (fun _ _=>1) F=F := by
    funext x i; simp [mulHom_apply]
  simp only [inv_one,hmul]
  have hh1 : ∀ e∈U.edges, (W.1-grad ψ) e.1 e.2 =
      (-(U.residualHom κ Z-W.1)) e.1 e.2 := by
    intro e he
    simp only [Pi.sub_apply,Pi.neg_apply,hψ e he]
    ring
  have hh2 : ∀ e∈U.edges, (Z.1-grad ψ') e.1 e.2 =
      (Z.1-U.residualHom κ W) e.1 e.2 := by
    intro e he
    simp only [Pi.sub_apply,hψ' e he]
  rw [U.edgeInner_congr_left hh1,U.edgeInner_congr_right hh1,U.edgeInner_congr_left hh2,U.edgeInner_congr_right hh2,
    U.edgeInner_neg_right,U.edgeInner_comm (-(U.residualHom κ Z-W.1)) (U.residualHom κ Z-W.1),U.edgeInner_neg_right,neg_neg,add_comm]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_localPairDensity (hU : 0<U.volume) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j) (P P' : Datum d) (x : Site d) (i : Fin d) :
    Measurable fun ω=>U.localPairDensity hU (κ ω) P P' x i := by
  have hZ := U.measurable_minimiser_fst_apply hU hκ P x i
  have hW := U.measurable_minimiser_fst_apply hU hκ P' x i
  have hψ := measurable_grad_family (U.measurable_secondMinimisingPotential_apply hU zero_lt_one hκ P) x i
  have hψ' := measurable_grad_family (U.measurable_secondMinimisingPotential_apply hU zero_lt_one hκ P') x i
  exact ((hW.sub hψ).mul (hW.sub hψ)).add ((hZ.sub hψ').mul (hZ.sub hψ'))

theorem measurable_localPairBulk (hU : 0<U.volume) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j) (P P' : Datum d) (x : Site d) (i : Fin d) :
    Measurable fun ω=>U.localPairBulk hU (κ ω) P P' x i :=
  ((U.measurable_localDatumBulk hU hκ P x i).add (U.measurable_localDatumBulk hU hκ P' x i)).sub
    (((measurable_const.mul (U.measurable_minimiser_snd_apply hU hκ P x i)).add
      (measurable_const.mul (U.measurable_minimiser_snd_apply hU hκ P' x i))).const_mul 2)

theorem measurable_localPairCurrent (hU : 0<U.volume) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j) (P P' : Datum d) (x : Site d) (i : Fin d) :
    Measurable fun ω=>U.localPairCurrent hU (κ ω) P P' x i :=
  ((U.measurable_localDatumCurrent hU hκ P x i).add (U.measurable_localDatumCurrent hU hκ P' x i)).sub
    ((U.measurable_localDatumCrossCurrent hU hκ P P' x i).const_mul 2)

end OrientedLines.Discrete.Box
