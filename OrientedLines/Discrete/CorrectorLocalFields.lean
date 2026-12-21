module

public import OrientedLines.Discrete.CorrectorLocalBounds
public import OrientedLines.Discrete.AdjointMoments

/-! # Cell densities and currents for the actual minimizing data -/

@[expose] public section
open MeasureTheory Finset
namespace OrientedLines.Discrete.Box

variable {d : ℕ} (U : Box d)

noncomputable def localDatumDensity (hU : 0<U.volume) (κ : Site d→Fin d→Fin d→ℝ)
    (P : Datum d) : Site d→Fin d→ℝ :=
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ P
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ P
  Z.1*Z.1+grad ψ*grad ψ

noncomputable def localDatumBulk (hU : 0<U.volume) (κ : Site d→Fin d→Fin d→ℝ)
    (P : Datum d) : Site d→Fin d→ℝ :=
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ P
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ P
  U.localBulk κ P.1 P.2 Z.1 ψ

noncomputable def localDatumCurrent (hU : 0<U.volume) (κ : Site d→Fin d→Fin d→ℝ)
    (P : Datum d) : Site d→Fin d→ℝ :=
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ P
  let u : Site d→ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ P
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ P
  U.localEnergyCurrent κ Z.1 (Z.2-constField P.2) u ψ

noncomputable def localDatumCrossCurrent (hU : 0<U.volume) (κ : Site d→Fin d→Fin d→ℝ)
    (P P' : Datum d) : Site d→Fin d→ℝ :=
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ P
  let W := U.minimiser hU (fun _ _=>zero_lt_one) κ P'
  let u : Site d→ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ P
  let u' : Site d→ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ P'
  U.localCrossCurrent κ Z.1 Z.2 W.1 W.2 u u'

theorem localDatum_identity (i : Fin d) (hsize : ∀ j,0<U.size j)
    (hU : 0<U.volume) (κ : Site d→Fin d→Fin d→ℝ) (P : Datum d) (η : Site d→ℝ) :
    U.edgeInner (edgeAvg η) (U.localDatumDensity hU κ P) =
      U.edgeInner (edgeAvg η) (U.localDatumBulk hU κ P) +
      U.edgeInner (grad η) (U.localDatumCurrent hU κ P) :=
  U.minimiser_local_energy i hsize hU κ P.1 P.2 η

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_minimiser_fst_apply (hU : 0<U.volume) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j) (P : Datum d) (x : Site d) (i : Fin d) :
    Measurable fun ω=>(U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) P).1 x i :=
  U.measurable_minimiser_eval hU (fun _ _=>zero_lt_one) hκ P
    {toFun := fun Z=>Z.1 x i, map_add' := fun _ _=>rfl, map_smul' := fun _ _=>rfl}

theorem measurable_minimiser_snd_apply (hU : 0<U.volume) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j) (P : Datum d) (x : Site d) (i : Fin d) :
    Measurable fun ω=>(U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) P).2 x i :=
  U.measurable_minimiser_eval hU (fun _ _=>zero_lt_one) hκ P
    {toFun := fun Z=>Z.2 x i, map_add' := fun _ _=>rfl, map_smul' := fun _ _=>rfl}

theorem measurable_grad_family {u : Ω→Site d→ℝ}
    (hu : ∀ x,Measurable fun ω=>u ω x) (x : Site d) (i : Fin d) :
    Measurable fun ω=>grad (u ω) x i :=
  (hu (x+unit i)).sub (hu x)

theorem measurable_edgeAvg_family {u : Ω→Site d→ℝ}
    (hu : ∀ x,Measurable fun ω=>u ω x) (x : Site d) (i : Fin d) :
    Measurable fun ω=>edgeAvg (u ω) x i :=
  ((hu x).add (hu (x+unit i))).div_const 2

theorem measurable_streamOp_apply_family {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j)
    {F : Ω→Site d→Fin d→ℝ} (hF : ∀ x i,Measurable fun ω=>F ω x i)
    (x : Site d) (i : Fin d) :
    Measurable fun ω=>U.streamOp (κ ω) (F ω) x i := by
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

theorem measurable_localStreamCurrent_family {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j)
    {F G : Ω→Site d→Fin d→ℝ}
    (hF : ∀ x i,Measurable fun ω=>F ω x i)
    (hG : ∀ x i,Measurable fun ω=>G ω x i) (x : Site d) (i : Fin d) :
    Measurable fun ω=>U.localStreamCurrent (κ ω) (F ω) (G ω) x i := by
  unfold localStreamCurrent localCurrentNum
  refine (Finset.measurable_sum _ fun p _=>?_).div_const _
  have hp (e e' : Site d×Fin d) : Measurable fun ω=>crossProduct (F ω) (G ω) e e' :=
    ((hF _ _).mul (hG _ _)).add ((hG _ _).mul (hF _ _))
  have hi (e : Site d×Fin d) (f : Ω→ℝ) (hf : Measurable f) :
      Measurable fun ω=>if (x,i)=e then f ω else 0 := by
    by_cases he : (x,i)=e
    · simpa only [if_pos he] using hf
    · simp only [if_neg he]; exact measurable_const
  dsimp only
  refine ((measurable_const.mul (hκ _ _ _)).div_const 8).mul ?_
  exact (((hi _ _ ((hp _ _).sub (hp _ _))).add (hi _ _ ((hp _ _).sub (hp _ _)))).sub
    (hi _ _ ((hp _ _).sub (hp _ _)))).sub (hi _ _ ((hp _ _).sub (hp _ _)))

theorem measurable_weightedEdgeNorm {F : Ω→Site d→Fin d→ℝ}
    (hF : ∀ x i,Measurable fun ω=>F ω x i) :
    Measurable fun ω=>‖U.weightedEdgeRestrict (F ω)‖ := by
  simp_rw [← U.sqrt_edgeInner_eq_norm]
  exact (U.measurable_edgeInner hF hF).sqrt

theorem measurable_localDatumDensity (hU : 0<U.volume) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j) (P : Datum d) (x : Site d) (i : Fin d) :
    Measurable fun ω=>U.localDatumDensity hU (κ ω) P x i := by
  have hF := U.measurable_minimiser_fst_apply hU hκ P x i
  have hg := measurable_grad_family (U.measurable_secondMinimisingPotential_apply hU zero_lt_one hκ P) x i
  exact (hF.mul hF).add (hg.mul hg)

theorem measurable_localDatumBulk (hU : 0<U.volume) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j) (P : Datum d) (x : Site d) (i : Fin d) :
    Measurable fun ω=>U.localDatumBulk hU (κ ω) P x i := by
  have hF := U.measurable_minimiser_fst_apply hU hκ P
  have hg := measurable_grad_family (U.measurable_secondMinimisingPotential_apply hU zero_lt_one hκ P)
  exact (measurable_const.mul ((hF x i).add (U.measurable_streamOp_apply_family hκ hg x i))).add (measurable_const.mul (hg x i))

theorem measurable_localDatumCurrent (hU : 0<U.volume) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j) (P : Datum d) (x : Site d) (i : Fin d) :
    Measurable fun ω=>U.localDatumCurrent hU (κ ω) P x i := by
  have hF := U.measurable_minimiser_fst_apply hU hκ P
  have hG := U.measurable_minimiser_snd_apply hU hκ P
  have hu := measurable_edgeAvg_family (U.measurable_minimisingPotential_apply hU (fun _ _=>zero_lt_one) hκ P)
  have hψ := measurable_edgeAvg_family (U.measurable_secondMinimisingPotential_apply hU zero_lt_one hκ P)
  have hg := measurable_grad_family (U.measurable_secondMinimisingPotential_apply hU zero_lt_one hκ P)
  exact ((((hu x i).mul ((hF x i).add (U.measurable_streamOp_apply_family hκ hg x i))).neg.sub
    ((hψ x i).mul ((hG x i).sub measurable_const))).sub (U.measurable_localStreamCurrent_family hκ hF hg x i))

theorem measurable_localDatumCrossCurrent (hU : 0<U.volume) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j) (P P' : Datum d) (x : Site d) (i : Fin d) :
    Measurable fun ω=>U.localDatumCrossCurrent hU (κ ω) P P' x i := by
  have hF := U.measurable_minimiser_fst_apply hU hκ P
  have hG := U.measurable_minimiser_snd_apply hU hκ P
  have hF' := U.measurable_minimiser_fst_apply hU hκ P'
  have hG' := U.measurable_minimiser_snd_apply hU hκ P'
  have hu := measurable_edgeAvg_family (U.measurable_minimisingPotential_apply hU (fun _ _=>zero_lt_one) hκ P)
  have hu' := measurable_edgeAvg_family (U.measurable_minimisingPotential_apply hU (fun _ _=>zero_lt_one) hκ P')
  exact (((hu' x i).mul (hG x i)).neg.sub ((hu x i).mul (hG' x i))).sub
    (U.measurable_localStreamCurrent_family hκ hF hF' x i)

end OrientedLines.Discrete.Box
