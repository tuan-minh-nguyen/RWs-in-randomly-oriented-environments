module

public import OrientedLines.Model.ClockCompensator
public import OrientedLines.Model.PathReversal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Density of the completed holding times at a fixed horizon -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped ENNReal NNReal

namespace OrientedLines
variable {dfix : ℕ}

private local instance : IsProbabilityMeasure (expMeasure (3:ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

/-- The first n holding times. -/
def gapPrefix (n : ℕ) (g : ClockSpace) : Fin n → ℝ := fun i => g i

theorem measurable_gapPrefix (n : ℕ) : Measurable (gapPrefix n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i:ℕ)

theorem gapPrefix_prependGap (n : ℕ) (p : ℝ × ClockSpace) :
    gapPrefix (n+1) (prependGap p) = Fin.cons p.1 (gapPrefix n p.2) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- The simplex of possible nonnegative completed holding times before S. -/
def holdingSimplex (n : ℕ) (S : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i,0≤x i) ∧ ∑ i,x i ≤ S}

theorem measurableSet_holdingSimplex (n : ℕ) (S : ℝ) :
    MeasurableSet (holdingSimplex n S) := by
  have h : holdingSimplex n S = (⋂ i : Fin n, {x | 0≤x i}) ∩ {x | ∑ i,x i≤S} := by
    ext x
    simp [holdingSimplex]
  rw [h]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const)

theorem measurable_fin_cons (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => Fin.cons (α:=fun _ : Fin (n+1) => ℝ) p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using (measurable_fst : Measurable (Prod.fst : ℝ × (Fin n → ℝ) → ℝ))
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

theorem holdingSimplex_cons_iff (n : ℕ) (S a : ℝ) (x : Fin n → ℝ) :
    Fin.cons a x ∈ holdingSimplex (n+1) S ↔ a∈Icc 0 S ∧ x∈holdingSimplex n (S-a) := by
  unfold holdingSimplex
  simp only [Set.mem_ofPred_eq,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,
    Fin.sum_univ_succ,Set.mem_Icc]
  constructor
  · rintro ⟨⟨ha,hx⟩,hs⟩
    have hsum : 0≤∑ i,x i := Finset.sum_nonneg fun i _ => hx i
    exact ⟨⟨ha,by linarith⟩,hx,by linarith⟩
  · rintro ⟨⟨ha,_⟩,hx,hs⟩
    exact ⟨⟨ha,hx⟩,by linarith⟩

/-- Splitting off the first coordinate of Lebesgue measure on the simplex. -/
theorem lintegral_holdingSimplex_succ (n : ℕ) (S : ℝ)
    (F : (Fin (n+1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x in holdingSimplex (n+1) S,F x ∂volume) =
      ∫⁻ a in Icc 0 S, ∫⁻ x in holdingSimplex n (S-a),F (Fin.cons a x) ∂volume ∂volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := by
    intro p
    change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm p = _
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_zero]
    rfl
  let G := (holdingSimplex (n+1) S).indicator F
  have hG : Measurable G := hF.indicator (measurableSet_holdingSimplex _ _)
  rw [← lintegral_indicator (measurableSet_holdingSimplex _ _)]
  change (∫⁻ x,G x ∂volume) = _
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm e
  rw [← hp.lintegral_comp hG]
  change (∫⁻ p : ℝ × (Fin n → ℝ),G (e.symm p) ∂volume.prod volume) = _
  rw [lintegral_prod (fun p : ℝ × (Fin n → ℝ) => G (e.symm p)) (hG.comp e.symm.measurable).aemeasurable]
  have hsec (a : ℝ) :
      (∫⁻ x,G (e.symm (a,x)) ∂volume) =
        (Icc 0 S).indicator (fun a => ∫⁻ x in holdingSimplex n (S-a), F (Fin.cons a x) ∂volume) a := by
    by_cases ha : a∈Icc 0 S
    · rw [indicator_of_mem ha,← lintegral_indicator (measurableSet_holdingSimplex _ _)]
      apply lintegral_congr
      intro x
      rw [he]
      dsimp only [G]
      by_cases hx : x∈holdingSimplex n (S-a)
      · rw [indicator_of_mem ((holdingSimplex_cons_iff n S a x).2 ⟨ha,hx⟩),indicator_of_mem hx]
      · rw [indicator_of_notMem (fun h => hx ((holdingSimplex_cons_iff n S a x).1 h).2),indicator_of_notMem hx]
    · rw [indicator_of_notMem ha]
      have hzero (x : Fin n → ℝ) : G (e.symm (a,x))=0 := by
        simp [G,he,holdingSimplex_cons_iff,ha]
      simp_rw [hzero,lintegral_zero]
  simp_rw [hsec,lintegral_indicator measurableSet_Icc]


/-- The conditional exponential density on the completed holding times, with
the probability of the terminal survival interval included. -/
theorem lintegral_gapPrefix_count (n : ℕ) (S : ℝ) (hS : 0≤S)
    (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g in {g | (realizedJumpClock g).count S=n}, F (gapPrefix n g) ∂gapLaw) =
      ENNReal.ofReal ((3:ℝ)^n * Real.exp (-3*S)) *
        ∫⁻ x in holdingSimplex n S,F x ∂volume := by
  induction n generalizing S with
  | zero =>
    let v : Fin 0 → ℝ := fun _ => 0
    have hx (g : ClockSpace) : gapPrefix 0 g=v := Subsingleton.elim _ _
    have hv (x : Fin 0 → ℝ) : x=v := Subsingleton.elim _ _
    have hcount : {g : ClockSpace | (realizedJumpClock g).count S=0} =ᵐ[gapLaw]
        (fun g : ClockSpace => g 0) ⁻¹' Ioi S := by
      filter_upwards [ae_goodGaps] with g hg
      apply propext
      change ((realizedJumpClock g).count S=0) ↔ S<g 0
      rw [realizedJumpClock_of_good _ hg,JumpClock.count_eq_zero_iff,goodJumpClock_jumpTime,arrivalTime_zero]
    have hmass : gapLaw {g : ClockSpace | (realizedJumpClock g).count S=0} =
        ENNReal.ofReal (Real.exp (-3*S)) := by
      rw [measure_congr hcount, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi,
        map_eval_gapLaw]
      simpa only [neg_mul] using expMeasure_three_Ioi hS
    have hsimplex : holdingSimplex 0 S=Set.univ := by
      ext x
      simp [holdingSimplex,hS]
    simp_rw [hx,hv]
    rw [lintegral_const,Measure.restrict_apply_univ,hmass,hsimplex,Measure.restrict_univ,lintegral_const]
    have hu : (volume : Measure (Fin 0 → ℝ)) Set.univ=1 := by
      rw [volume_pi,Measure.pi_univ]
      simp
    rw [hu,mul_one,pow_zero,one_mul,mul_comm]
  | succ n ih =>
    let U : Set ClockSpace := {g | (realizedJumpClock g).count S=n+1}
    let V : Set (ℝ × ClockSpace) := {p | p.1∈Icc 0 S ∧ (realizedJumpClock p.2).count (S-p.1)=n}
    have hU : MeasurableSet U := measurable_count S (measurableSet_singleton _)
    have hV : MeasurableSet V := (measurable_fst measurableSet_Icc).inter
      ((measurable_count_joint.comp (measurable_snd.prodMk (measurable_const.sub measurable_fst)))
        (measurableSet_singleton n))
    let J : ClockSpace → ℝ≥0∞ := U.indicator (fun g => F (gapPrefix (n+1) g))
    let G : ℝ × ClockSpace → ℝ≥0∞ := V.indicator (fun p => F (Fin.cons p.1 (gapPrefix n p.2)))
    have hJ : Measurable J := (hF.comp (measurable_gapPrefix _)).indicator hU
    have hG : Measurable G := (hF.comp ((measurable_fin_cons n).comp
      (measurable_fst.prodMk ((measurable_gapPrefix n).comp measurable_snd)))).indicator hV
    have hp : ∀ᵐ p ∂(expMeasure 3).prod gapLaw, GoodGaps (prependGap p) := by
      rw [← ae_map_iff measurable_prependGap.aemeasurable measurableSet_goodGaps,map_prod_prependGap]
      exact ae_goodGaps
    have hg : ∀ᵐ p : ℝ × ClockSpace ∂(expMeasure 3).prod gapLaw, GoodGaps p.2 := by
      rw [← ae_map_iff measurable_snd.aemeasurable measurableSet_goodGaps,
        Measure.map_snd_prod,measure_univ,one_smul]
      exact ae_goodGaps
    have hJG : (∫⁻ g,J g ∂gapLaw) = ∫⁻ p,G p ∂(expMeasure 3).prod gapLaw := by
      conv_lhs => rw [← map_prod_prependGap,lintegral_map hJ measurable_prependGap]
      apply lintegral_congr_ae
      filter_upwards [hp,hg] with p hp' hg'
      have ha : 0≤p.1 := (hp'.positive 0).le
      have hmem : prependGap p∈U ↔ p∈V := by
        change ((realizedJumpClock (prependGap p)).count S=n+1) ↔
          p.1∈Icc 0 S ∧ (realizedJumpClock p.2).count (S-p.1)=n
        by_cases h : p.1≤S
        · rw [count_prependGap p hp' hg' h]
          simp [ha,h]
        · rw [count_prependGap_before p hp' (lt_of_not_ge h)]
          simp [h]
      by_cases h : p∈V
      · simp only [J,G,indicator_of_mem h,indicator_of_mem (hmem.2 h),gapPrefix_prependGap]
      · rw [show J (prependGap p)=0 from indicator_of_notMem (fun h' => h (hmem.1 h')) _,
          show G p=0 from indicator_of_notMem h _]
    rw [← lintegral_indicator hU]
    change (∫⁻ g,J g ∂gapLaw) = _
    rw [hJG,lintegral_prod _ hG.aemeasurable]
    have hsec (a : ℝ) : (∫⁻ g,G (a,g) ∂gapLaw) =
      (Icc 0 S).indicator (fun a => ENNReal.ofReal ((3:ℝ)^n * Real.exp (-3*(S-a))) *
        ∫⁻ x in holdingSimplex n (S-a),F (Fin.cons a x) ∂volume) a := by
      by_cases ha : a∈Icc 0 S
      · rw [indicator_of_mem ha,← ih (S-a) (sub_nonneg.mpr ha.2) (fun x => F (Fin.cons a x))
          (hF.comp ((measurable_fin_cons n).comp (measurable_const.prodMk measurable_id)))]
        have hC : MeasurableSet {g : ClockSpace | (realizedJumpClock g).count (S-a)=n} :=
          measurable_count _ (measurableSet_singleton _)
        rw [← lintegral_indicator hC]
        apply lintegral_congr
        intro g
        by_cases hgc : (realizedJumpClock g).count (S-a)=n
        · rw [show G (a,g) = F (Fin.cons a (gapPrefix n g)) from indicator_of_mem (show (a,g)∈V from ⟨ha,hgc⟩) _,
            indicator_of_mem (show g∈{g : ClockSpace | (realizedJumpClock g).count (S-a)=n} from hgc)]
        · rw [show G (a,g)=0 from indicator_of_notMem (fun h : (a,g)∈V => hgc h.2) _,
            indicator_of_notMem (show g∉{g : ClockSpace | (realizedJumpClock g).count (S-a)=n} from hgc)]
      · rw [indicator_of_notMem ha]
        have hzero (g : ClockSpace) : G (a,g)=0 :=
          indicator_of_notMem (fun h : (a,g)∈V => ha h.1) _
        simp_rw [hzero,lintegral_zero]
    have hm : Measurable (fun a => ∫⁻ g,G (a,g) ∂gapLaw) :=
      Measurable.lintegral_prod_right (f:=fun a g => G (a,g)) hG
    have hr : expMeasure (3:ℝ)=volume.withDensity (exponentialPDF 3) := rfl
    have hpdf : Measurable (exponentialPDF 3) := ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 3)
    rw [hr,lintegral_withDensity_eq_lintegral_mul volume hpdf hm]
    simp only [Pi.mul_apply,hsec]
    have hprod (a : ℝ) :
      exponentialPDF 3 a *
        (Icc 0 S).indicator (fun a => ENNReal.ofReal ((3:ℝ)^n*Real.exp (-3*(S-a))) *
          ∫⁻ x in holdingSimplex n (S-a),F (Fin.cons a x) ∂volume) a =
        (Icc 0 S).indicator (fun a => ENNReal.ofReal ((3:ℝ)^(n+1)*Real.exp (-3*S)) *
          ∫⁻ x in holdingSimplex n (S-a),F (Fin.cons a x) ∂volume) a := by
      by_cases ha : a∈Icc 0 S
      · rw [indicator_of_mem ha,indicator_of_mem ha,← mul_assoc,exponentialPDF_of_nonneg ha.1,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [show -(3*a) = -3*a by ring,show (3:ℝ)*Real.exp (-3*a)*
          (3^n*Real.exp (-3*(S-a))) = 3^(n+1)*(Real.exp (-3*a)*Real.exp (-3*(S-a))) by ring,
          ← Real.exp_add]
        congr 2
        ring
      · rw [indicator_of_notMem ha,indicator_of_notMem ha,mul_zero]
    simp_rw [hprod,lintegral_indicator measurableSet_Icc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_holdingSimplex_succ n S F hF]


/-- For n+1 completed holding times the first reversed holding time is the
terminal residual, followed by the complete interior holding times in reverse. -/
def reverseCompletedGaps (n : ℕ) (S : ℝ) (x : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (S-∑ i,x i) (fun j : Fin n => x (Fin.rev j).succ)

theorem measurable_reverseCompletedGaps (n : ℕ) (S : ℝ) :
    Measurable (reverseCompletedGaps n S) :=
  (measurable_fin_cons n).comp ((measurable_const.sub (Finset.measurable_sum _ fun i _ =>
    measurable_pi_apply i)).prodMk (measurable_pi_lambda _ fun j => measurable_pi_apply (Fin.rev j).succ))

theorem sum_reverseCompletedGaps (n : ℕ) (S : ℝ) (x : Fin (n+1) → ℝ) :
    ∑ i,reverseCompletedGaps n S x i = S-x 0 := by
  rw [Fin.sum_univ_succ]
  simp only [reverseCompletedGaps,Fin.cons_zero,Fin.cons_succ]
  rw [show (∑ j : Fin n,x (Fin.rev j).succ) = ∑ j : Fin n,x j.succ from
    Equiv.sum_comp (Fin.revPerm : Fin n ≃ Fin n) (fun j => x j.succ),Fin.sum_univ_succ]
  ring

theorem reverseCompletedGaps_mem_iff (n : ℕ) (S : ℝ) (x : Fin (n+1) → ℝ) :
    reverseCompletedGaps n S x ∈ holdingSimplex (n+1) S ↔ x∈holdingSimplex (n+1) S := by
  simp only [holdingSimplex,mem_ofPred_eq,sum_reverseCompletedGaps]
  constructor
  · rintro ⟨h,hs⟩
    have h0 := h 0
    simp only [reverseCompletedGaps,Fin.cons_zero] at h0
    refine ⟨?_,by linarith⟩
    intro i
    refine Fin.cases (by linarith) (fun j => ?_) i
    have hj := h (Fin.rev j).succ
    simpa only [reverseCompletedGaps,Fin.cons_succ,Fin.rev_rev] using hj
  · rintro ⟨h,hs⟩
    refine ⟨?_,by linarith [h 0]⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact sub_nonneg.mpr hs
    · exact h (Fin.rev j).succ

private theorem lintegral_reverseCompletedGaps_volume (n : ℕ) (S : ℝ)
    (F : (Fin (n+1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x,F (reverseCompletedGaps n S x) ∂volume) = ∫⁻ x,F x ∂volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he (p : ℝ × (Fin n → ℝ)) : e.symm p = Fin.cons p.1 p.2 := by
    change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm p = _
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_zero]
    rfl
  let G (p : ℝ × (Fin n → ℝ)) := F (Fin.cons p.1 p.2)
  have hG : Measurable G := hF.comp (measurable_fin_cons n)
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm e
  have hm : Measurable (fun x => F (reverseCompletedGaps n S x)) :=
    hF.comp (measurable_reverseCompletedGaps n S)
  rw [← hp.lintegral_comp hm,← hp.lintegral_comp hF]
  change (∫⁻ p : ℝ × (Fin n → ℝ),F (reverseCompletedGaps n S (e.symm p)) ∂volume.prod volume) =
    ∫⁻ p : ℝ × (Fin n → ℝ),F (e.symm p) ∂volume.prod volume
  have h' (p : ℝ × (Fin n → ℝ)) : F (reverseCompletedGaps n S (e.symm p)) =
      G (S - (p.1+∑ i,p.2 i),fun j => p.2 (Fin.rev j)) := by
    rw [he]
    simp only [reverseCompletedGaps,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,G]
  simp_rw [h',he]
  change (∫⁻ p : ℝ × (Fin n → ℝ),G (S-(p.1+∑ i,p.2 i),fun j => p.2 (Fin.rev j)) ∂volume.prod volume) =
    ∫⁻ p : ℝ × (Fin n → ℝ),G p ∂volume.prod volume
  have hG' : Measurable (fun p : ℝ × (Fin n → ℝ) => G
      (S-(p.1+∑ i,p.2 i),fun j => p.2 (Fin.rev j))) :=
    hG.comp ((measurable_const.sub (measurable_fst.add
      (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd))).prodMk
        (measurable_pi_lambda _ fun j => (measurable_pi_apply (Fin.rev j)).comp measurable_snd))
  rw [lintegral_prod_symm _ hG'.aemeasurable,lintegral_prod_symm _ hG.aemeasurable]
  have h₁ (v : Fin n → ℝ) :
      (∫⁻ a,G (S-(a+∑ i,v i),fun j => v (Fin.rev j)) ∂volume) =
        ∫⁻ a,G (a,fun j => v (Fin.rev j)) ∂volume := by
    have hm' : Measurable (fun a : ℝ => G (a,fun j => v (Fin.rev j))) :=
      hG.comp (measurable_id.prodMk measurable_const)
    have hp' := (volume : Measure ℝ).measurePreserving_sub_left (S-∑ i,v i)
    have h := hp'.lintegral_comp hm'
    simpa only [show ∀ a : ℝ,S-(∑ i,v i)-a = S-(a+∑ i,v i) from fun a => by ring] using h
  simp_rw [h₁]
  have hGv : Measurable (fun v : Fin n → ℝ => ∫⁻ a : ℝ,G (a,v) ∂volume) :=
    Measurable.lintegral_prod_left (f:=fun a v => G (a,v)) hG
  have hperm : MeasurePreserving (fun v : Fin n → ℝ => fun j => v (Fin.rev j)) volume volume := by
    have h := measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure ℝ)) Fin.revPerm
    change MeasurePreserving (fun v : Fin n → ℝ => fun j => v (Fin.rev j))
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
    convert h using 1
    funext v j
    change v (Fin.rev j) = Equiv.piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm v j
    rw [Equiv.piCongrLeft_apply_eq_cast]
    simp [Fin.revPerm]
  exact hperm.lintegral_comp hGv

/-- Time reversal preserves the simplex measure. This includes the residual
holding interval at the observation horizon. -/
theorem lintegral_holdingSimplex_reverse (n : ℕ) (S : ℝ)
    (F : (Fin (n+1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x in holdingSimplex (n+1) S,F (reverseCompletedGaps n S x) ∂volume) =
      ∫⁻ x in holdingSimplex (n+1) S,F x ∂volume := by
  let G := (holdingSimplex (n+1) S).indicator F
  have hG : Measurable G := hF.indicator (measurableSet_holdingSimplex _ _)
  have h := lintegral_reverseCompletedGaps_volume n S G hG
  rw [← lintegral_indicator (measurableSet_holdingSimplex _ _),
    ← lintegral_indicator (measurableSet_holdingSimplex _ _)]
  refine (lintegral_congr fun x => ?_).trans h
  by_cases hx : x∈holdingSimplex (n+1) S
  · rw [indicator_of_mem hx,show G (reverseCompletedGaps n S x)=_ from
      indicator_of_mem ((reverseCompletedGaps_mem_iff n S x).2 hx) _]
  · rw [indicator_of_notMem hx,show G (reverseCompletedGaps n S x)=0 from
      indicator_of_notMem (fun ha => hx ((reverseCompletedGaps_mem_iff n S x).1 ha)) _]

/-- Under the actual rate-three clock the completed holding times read
backwards from S have the same law as the original holding times,
on every fixed-count event. -/
theorem lintegral_gapPrefix_count_reverse (n : ℕ) (S : ℝ) (hS : 0≤S)
    (F : (Fin (n+1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g in {g | (realizedJumpClock g).count S=n+1},
      F (reverseCompletedGaps n S (gapPrefix (n+1) g)) ∂gapLaw) =
    ∫⁻ g in {g | (realizedJumpClock g).count S=n+1}, F (gapPrefix (n+1) g) ∂gapLaw := by
  have h := lintegral_gapPrefix_count (n+1) S hS (F ∘ reverseCompletedGaps n S)
    (hF.comp (measurable_reverseCompletedGaps n S))
  change (∫⁻ g in {g | (realizedJumpClock g).count S=n+1},
      F (reverseCompletedGaps n S (gapPrefix (n+1) g)) ∂gapLaw) = _ at h
  rw [h,lintegral_gapPrefix_count (n+1) S hS F hF]
  congr 1
  exact lintegral_holdingSimplex_reverse n S F hF


/-- Fixed-count clock probabilities for reversed and forward holding times. -/
theorem gapLaw_completedGaps_reverse (n : ℕ) (S : ℝ) (hS : 0≤S)
    (B : Set (Fin (n+1) → ℝ)) (hB : MeasurableSet B) :
    gapLaw {g | (realizedJumpClock g).count S=n+1 ∧
      reverseCompletedGaps n S (gapPrefix (n+1) g)∈B} =
    gapLaw {g | (realizedJumpClock g).count S=n+1 ∧ gapPrefix (n+1) g∈B} := by
  have h := lintegral_gapPrefix_count_reverse n S hS (B.indicator (fun _ => 1))
    (measurable_const.indicator hB)
  have hC : MeasurableSet {g : ClockSpace | (realizedJumpClock g).count S=n+1} :=
    measurable_count S (measurableSet_singleton _)
  have he₁ : (fun g => B.indicator (fun _ => (1:ℝ≥0∞))
      (reverseCompletedGaps n S (gapPrefix (n+1) g))) =
      ((reverseCompletedGaps n S ∘ gapPrefix (n+1)) ⁻¹' B).indicator (fun _ => 1) := by
    funext g
    by_cases hg : reverseCompletedGaps n S (gapPrefix (n+1) g)∈B <;>
      simp [Function.comp_apply,hg]
  have he₂ : (fun g => B.indicator (fun _ => (1:ℝ≥0∞)) (gapPrefix (n+1) g)) =
      (gapPrefix (n+1) ⁻¹' B).indicator (fun _ => 1) := by
    funext g
    by_cases hg : gapPrefix (n+1) g∈B <;> simp [hg]
  rw [he₁,he₂,lintegral_indicator
    (((measurable_reverseCompletedGaps n S).comp (measurable_gapPrefix _)) hB),
    lintegral_indicator (measurable_gapPrefix _ hB),lintegral_const,lintegral_const,
    Measure.restrict_apply_univ,Measure.restrict_apply_univ,one_mul,one_mul] at h
  rw [Measure.restrict_apply
    (((measurable_reverseCompletedGaps n S).comp (measurable_gapPrefix _)) hB),
    Measure.restrict_apply (measurable_gapPrefix _ hB),Set.inter_comm,Set.inter_comm (gapPrefix _ ⁻¹' B)] at h
  exact h

/-- The reversed path law with both the reversed choices and the reversed
holding times, jointly with the environment at the final position. The
right-hand side is the original clock coupled to the reversed jump rates. -/
theorem annealedLaw_completedPath_reversed (cs : List Choice) (n : ℕ) (hn : cs.length=n+1)
    (S : ℝ) (hS : 0≤S) (A : Set (Environment dfix)) (hA : MeasurableSet A)
    (B : Set (Fin (n+1) → ℝ)) (hB : MeasurableSet B) :
    annealedLaw dfix 0 {q | (realizedJumpClock q.2.1).count S=n+1 ∧
      reverseCompletedGaps n S (gapPrefix (n+1) q.2.1)∈B ∧
      pathPrefix q.2.2 cs.length=cs ∧ translate (continuousPath 0 q.2 S) q.1∈A} =
    ∫⁻ ω in A, gapLaw {g | (realizedJumpClock g).count S=n+1 ∧ gapPrefix (n+1) g∈B} *
      ENNReal.ofReal (pathRate (reverse ω) 0 (cs.reverse.map flipChoice) / 3^cs.length)
      ∂environmentLaw dfix := by
  let D : Set ClockSpace := {g | (realizedJumpClock g).count S=n+1 ∧
    reverseCompletedGaps n S (gapPrefix (n+1) g)∈B}
  have hD : MeasurableSet D := (measurable_count S (measurableSet_singleton _)).inter
    (((measurable_reverseCompletedGaps n S).comp (measurable_gapPrefix _)) hB)
  have hcount : ∀ g∈D,(realizedJumpClock g).count S=cs.length := fun g hg => hg.1.trans hn.symm
  have he := annealedLaw_finitePath_reversed cs S A hA D hD hcount
  have hclock := gapLaw_completedGaps_reverse n S hS B hB
  change gapLaw D = _ at hclock
  rw [hclock] at he
  rw [← he]
  congr 1
  ext q
  simp only [D,mem_ofPred_eq]
  tauto

/-- The holding-time law has no atoms. -/
theorem expMeasure_three_singleton (x : ℝ) : expMeasure (3:ℝ) {x} = 0 := by
  rw [show expMeasure (3:ℝ)=volume.withDensity (exponentialPDF 3) from rfl,
    withDensity_apply _ (measurableSet_singleton _)]
  simp

/-- None of the successive arrival times has an atom. -/
theorem gapLaw_arrivalTime_singleton (n : ℕ) (S : ℝ) :
    gapLaw {g | arrivalTime g n = S} = 0 := by
  cases n with
  | zero =>
    simp only [arrivalTime_zero]
    change gapLaw ((fun g : ClockSpace => g 0) ⁻¹' {S}) = 0
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      map_eval_gapLaw,expMeasure_three_singleton]
  | succ n =>
    let D : Set ClockSpace := {g | arrivalTime g (n+1)=S}
    have hD : MeasurableSet D := measurable_arrivalTime _ (measurableSet_singleton _)
    change gapLaw D = 0
    rw [← map_prod_prependGap,Measure.map_apply measurable_prependGap hD,
      Measure.prod_apply_symm (measurable_prependGap hD)]
    rw [← lintegral_zero (μ:=gapLaw)]
    apply lintegral_congr
    intro g
    have he : (fun x : ℝ => (x,g)) ⁻¹' (prependGap ⁻¹' D) =
        {S-arrivalTime g n} := by
      ext x
      simp only [D,Set.mem_preimage,mem_ofPred_eq,arrivalTime_prependGap_succ,mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [he,expMeasure_three_singleton]

theorem ae_no_fixed_jump (S : ℝ) :
    ∀ᵐ g ∂gapLaw, ∀ n, (realizedJumpClock g).jumpTime n ≠ S := by
  have h : ∀ᵐ g ∂gapLaw, ∀ n, arrivalTime g n ≠ S :=
    ae_all_iff.2 fun n => ae_iff.2 (by simpa using gapLaw_arrivalTime_singleton n S)
  filter_upwards [h,ae_goodGaps] with g h hg
  intro n
  rw [realizedJumpClock_of_good _ hg,goodJumpClock_jumpTime]
  exact h n

/-- The cumulative completed holding times. -/
def finiteArrival {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j, (if j ≤ i then x j else 0)

theorem finiteArrival_gapPrefix (N : ℕ) (g : ClockSpace) (i : Fin N) :
    finiteArrival (gapPrefix N g) i = arrivalTime g i.val := by
  unfold finiteArrival gapPrefix arrivalTime
  rw [show (∑ j : Fin N, (if j ≤ i then g j.val else 0)) =
    ∑ j : Fin N, (if j.val ≤ i.val then g j.val else 0) from rfl,
    Fin.sum_univ_eq_sum_range (fun j : ℕ => if j ≤ i.val then g j else 0) N]
  rw [← Finset.sum_subset (s₁:=Finset.range (i.val+1)) (Finset.range_mono (by omega))]
  · apply Finset.sum_congr rfl
    intro j hj
    simp [show j ≤ i.val from by simpa using hj]
  · intro j hj hn
    simp [show ¬ (j ≤ i.val) from by simpa using hn]

/-- The reversed completed holding times give exactly the reflections of
the original jump times, in reverse order. -/
theorem finiteArrival_reverseCompletedGaps (n : ℕ) (S : ℝ)
    (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    finiteArrival (reverseCompletedGaps n S x) i =
      S-finiteArrival x (Fin.rev i) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [finiteArrival,Fin.sum_univ_succ,reverseCompletedGaps,Fin.rev_zero,Fin.le_last]
  · simp only [finiteArrival,Fin.rev_succ,Fin.sum_univ_succ,reverseCompletedGaps,
      Fin.zero_le,if_true,Fin.cons_zero,Fin.cons_succ,Fin.succ_le_succ_iff]
    rw [show (∑ j : Fin n, (if j ≤ k then x (Fin.rev j).succ else 0)) =
      ∑ j : Fin n, (if Fin.rev k ≤ j then x j.succ else 0) from by
        rw [← Equiv.sum_comp (Fin.revPerm : Fin n ≃ Fin n)
          (fun j => (if Fin.rev k ≤ j then x j.succ else 0))]
        apply Finset.sum_congr rfl
        intro j hj
        simp [Fin.rev_le_rev]]
    have he : (∑ j : Fin n, ((if Fin.rev k ≤ j then x j.succ else 0))) +
        (∑ j : Fin n, (if j.succ ≤ (Fin.rev k).castSucc then x j.succ else 0)) =
        ∑ j : Fin n, x j.succ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hh : j.succ≤(Fin.rev k).castSucc ↔ j<Fin.rev k := by
        change j.val+1≤(Fin.rev k).val ↔ j.val<(Fin.rev k).val
        omega
      simp only [hh]
      by_cases h : Fin.rev k≤j
      · simp [h,not_lt_of_ge h]
      · simp [h,lt_of_not_ge h]
    linarith

end OrientedLines
