module

public import OrientedLines.Path.Skorokhod
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Continuous half-line paths as compatible compact restrictions -/

@[expose] public section
open Filter Set Topology
open scoped Topology NNReal ENNReal
namespace OrientedLines

/-- Compact time intervals are represented by (0 ≤ t ≤ 1), rescaled to
horizon (H+1). -/
abbrev PathUnitInterval := Icc (0:ℝ) 1

noncomputable def compactHorizonTime (H : ℕ) : C(PathUnitInterval, ℝ≥0) :=
  ⟨fun t => ⟨((H:ℝ)+1)*t.1, mul_nonneg (by positivity) t.2.1⟩, by fun_prop⟩

noncomputable def compactHorizonInverse (H : ℕ) : C(ℝ≥0, PathUnitInterval) :=
  ⟨fun t => ⟨min ((t:ℝ)/((H:ℝ)+1)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩,
    by fun_prop⟩

theorem compactHorizonTime_le (H : ℕ) (t : PathUnitInterval) :
    (compactHorizonTime H t : ℝ) ≤ (H:ℝ)+1 := by
  change ((H:ℝ)+1)*t.1 ≤ _
  exact mul_le_of_le_one_right (by positivity) t.2.2

theorem compactHorizonTime_inverse (H : ℕ) (s : ℝ≥0) (hs : (s:ℝ) ≤ (H:ℝ)+1) :
    compactHorizonTime H (compactHorizonInverse H s) = s := by
  apply NNReal.eq
  change ((H:ℝ)+1) * min ((s:ℝ)/((H:ℝ)+1)) 1 = s
  rw [min_eq_left ((div_le_one (by positivity)).2 hs),mul_div_cancel₀ _ (by positivity)]

theorem compactHorizonInverse_time (H : ℕ) (s : PathUnitInterval) :
    compactHorizonInverse H (compactHorizonTime H s) = s := by
  apply Subtype.ext
  change min (((H:ℝ)+1)*s.1/((H:ℝ)+1)) 1 = _
  rw [mul_div_cancel_left₀ _ (by positivity),min_eq_left s.2.2]

variable {E : Type*} [MetricSpace E]

/-- Restrict a half-line path to horizon (H+1), reparametrising it to
the unit interval. -/
noncomputable def compactRestriction (f : C(ℝ≥0,E)) (H : ℕ) : C(PathUnitInterval,E) :=
  f.comp (compactHorizonTime H)

theorem continuous_compactRestriction (H : ℕ) :
    Continuous (fun f : C(ℝ≥0,E) => compactRestriction f H) :=
  ContinuousMap.continuous_precomp _

theorem tendsto_of_compactRestriction {ι : Type*} {l : Filter ι}
    {f : ι → C(ℝ≥0,E)} {g : C(ℝ≥0,E)}
    (h : ∀ H, Tendsto (fun i => compactRestriction (f i) H) l (𝓝 (compactRestriction g H))) :
    Tendsto f l (𝓝 g) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
  intro K hK
  obtain ⟨r,hr⟩ := hK.bddAbove
  obtain ⟨H,hH⟩ := exists_nat_gt (r:ℝ)
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.1 (h H)) (ε/2) (by positivity)] with i hi s hs
  have hb : (s:ℝ) ≤ (H:ℝ)+1 := by
    have hh : (s:ℝ) ≤ r := by exact_mod_cast hr hs
    linarith only [hh,hH]
  have hi' := ContinuousMap.dist_apply_le_dist (f := compactRestriction (f i) H)
    (g := compactRestriction g H) (compactHorizonInverse H s)
  simp only [compactRestriction, ContinuousMap.comp_apply, compactHorizonTime_inverse H s hb] at hi'
  rw [dist_comm]
  exact hi'.trans_lt (hi.trans (half_lt_self hε))

theorem isEmbedding_compactRestriction :
    IsEmbedding (compactRestriction : C(ℝ≥0,E) → ℕ → C(PathUnitInterval,E)) := by
  have hc : Continuous (compactRestriction : C(ℝ≥0,E) → ℕ → C(PathUnitInterval,E)) :=
    continuous_pi continuous_compactRestriction
  refine ⟨isInducing_iff_nhds.2 fun x => le_antisymm (hc.tendsto x).le_comap ?_, ?_⟩
  · change Tendsto (fun y : C(ℝ≥0,E) => y) (comap compactRestriction (𝓝 (compactRestriction x))) (𝓝 x)
    apply tendsto_of_compactRestriction
    exact tendsto_pi_nhds.1 (show Tendsto compactRestriction
      (comap compactRestriction (𝓝 (compactRestriction x))) (𝓝 (compactRestriction x))
      from tendsto_comap)
  · intro f g he
    ext s
    obtain ⟨H,hH⟩ := exists_nat_gt (s:ℝ)
    have hh := congrArg (fun z : ℕ → C(PathUnitInterval,E) => z H (compactHorizonInverse H s)) he
    have hs : (s:ℝ) ≤ (H:ℝ)+1 := by linarith only [hH]
    simpa only [compactRestriction, ContinuousMap.comp_apply, compactHorizonTime_inverse H s hs] using hh

private noncomputable def compactRestrictionBetween (H J : ℕ) :
    C(PathUnitInterval,PathUnitInterval) :=
  (compactHorizonInverse J).comp (compactHorizonTime H)

private theorem compactRestrictionBetween_inv {H J : ℕ} (hHJ : H ≤ J) (x : PathUnitInterval) :
    compactHorizonTime J (compactRestrictionBetween H J x) = compactHorizonTime H x :=
  compactHorizonTime_inverse J _ ((compactHorizonTime_le H x).trans (by
    have hh : (H:ℝ) ≤ J := by exact_mod_cast hHJ
    linarith only [hh]))

private def compatibleRestrictions (g : ℕ → C(PathUnitInterval,E)) : Prop :=
  ∀ H J, H ≤ J → g H = (g J).comp (compactRestrictionBetween H J)

private theorem range_compactRestriction :
    Set.range (compactRestriction : C(ℝ≥0,E) → ℕ → C(PathUnitInterval,E)) =
      {g | compatibleRestrictions g} := by
  ext g
  constructor
  · rintro ⟨f,rfl⟩ H J h
    ext x
    change f (compactHorizonTime H x) = f (compactHorizonTime J (compactRestrictionBetween H J x))
    rw [compactRestrictionBetween_inv h]
  · intro h
    let F (s : ℝ≥0) := g ⌈(s:ℝ)⌉₊ (compactHorizonInverse ⌈(s:ℝ)⌉₊ s)
    have hg (H J : ℕ) (s : ℝ≥0) (hH : (s:ℝ) ≤ (H:ℝ)+1) (hJ : (s:ℝ) ≤ (J:ℝ)+1) :
        g H (compactHorizonInverse H s) = g J (compactHorizonInverse J s) := by
      have h₁ := congrArg (fun f : C(PathUnitInterval,E) => f (compactHorizonInverse H s))
        (h H (max H J) (le_max_left _ _))
      have h₂ := congrArg (fun f : C(PathUnitInterval,E) => f (compactHorizonInverse J s))
        (h J (max H J) (le_max_right _ _))
      simp only [ContinuousMap.comp_apply, compactRestrictionBetween, compactHorizonTime_inverse _ _ hH,
        compactHorizonTime_inverse _ _ hJ] at h₁ h₂
      exact h₁.trans h₂.symm
    have hF (H : ℕ) (s : ℝ≥0) (hH : (s:ℝ) ≤ (H:ℝ)+1) :
        F s = g H (compactHorizonInverse H s) :=
      hg _ H s ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)) hH
    have hc : Continuous F := by
      apply continuous_iff_continuousAt.2
      intro s
      obtain ⟨H,hH⟩ := exists_nat_gt (s:ℝ)
      have hs : (s:ℝ) < (H:ℝ)+1 := by linarith only [hH]
      have hEv : ∀ᶠ t : ℝ≥0 in 𝓝 s, (t:ℝ) < (H:ℝ)+1 :=
        (continuous_subtype_val.continuousAt (x := s)) (Iio_mem_nhds hs)
      apply (((g H).continuous.comp (compactHorizonInverse H).continuous).continuousAt (x := s)).congr
      filter_upwards [hEv] with t ht
      exact (hF H t ht.le).symm
    refine ⟨⟨F,hc⟩, ?_⟩
    funext H
    ext s
    change F (compactHorizonTime H s) = g H s
    rw [hF H _ (compactHorizonTime_le H s), compactHorizonInverse_time]

theorem isClosedEmbedding_compactRestriction :
    IsClosedEmbedding (compactRestriction : C(ℝ≥0,E) → ℕ → C(PathUnitInterval,E)) := by
  refine ⟨isEmbedding_compactRestriction, ?_⟩
  rw [range_compactRestriction]
  change IsClosed {g : ℕ → C(PathUnitInterval,E) | ∀ H J, H ≤ J → g H = (g J).comp (compactRestrictionBetween H J)}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro H
  apply isClosed_iInter
  intro J
  apply isClosed_iInter
  intro _
  exact isClosed_eq (continuous_apply H)
    ((ContinuousMap.continuous_precomp _).comp (continuous_apply J))

/-- The continuous-path embedding into the half-line Skorokhod space is
continuous. Uniform convergence on compact sets uses the identity time change. -/
theorem continuous_ofContinuous_halfLine :
    Continuous (fun f : C(ℝ≥0,E) => SkorokhodSpace.ofContinuous f f.continuous) := by
  apply SeqContinuous.continuous
  intro f g h
  apply SkorokhodSpace.IsJ1Limit.tendsto
  apply SkorokhodSpace.IsJ1Limit.of_locallyUniform
  intro H ε hε
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 h _ (isCompact_Icc (a := (0:ℝ≥0)) (b := H))
  have hδ : ∃ δ > (0:ℝ), ENNReal.ofReal δ ≤ ε := by
    by_cases htop : ε = ∞
    · exact ⟨1,zero_lt_one,by rw [htop]; exact le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  obtain ⟨δ,hδ,hδ'⟩ := hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu δ hδ] with n hn t ht
  change edist (g t) (f n t) < ε
  rw [edist_dist]
  exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 (by simpa only [dist_comm] using hn t ⟨zero_le,ht⟩) |>.trans_le hδ'

end OrientedLines
