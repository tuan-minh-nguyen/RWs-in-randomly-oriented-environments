module
public import OrientedLines.Model.ClockReversal

/-! # Distribution of the completed walk and holding times -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace OrientedLines
variable {dfix : ℕ}

/-- The initial environment and completed gaps of a path with prescribed moves. -/
theorem annealedLaw_initialCompletedPath (cs : List Choice)
    (A : Set (Environment dfix)) (hA : MeasurableSet A)
    (B : Set ClockSpace) (hB : MeasurableSet B) :
    annealedLaw dfix 0 {q | q.1∈A ∧ q.2.1∈B ∧ pathPrefix q.2.2 cs.length=cs} =
      ∫⁻ ω in A, gapLaw B * ENNReal.ofReal (pathRate ω 0 cs / 3^cs.length)
        ∂environmentLaw dfix := by
  let L := {D : ℕ → Choice | pathPrefix D cs.length=cs}
  have hL : MeasurableSet L := measurableSet_pathPrefix_eq cs
  change annealedLaw dfix 0 (A ×ˢ (B ×ˢ L)) = _
  rw [annealedLaw,Measure.compProd_apply_prod hA (hB.prod hL)]
  apply lintegral_congr
  intro ω
  rw [quenchedKernel_apply,quenchedLaw,Measure.prod_prod,skeletonLaw_pathPrefix]

/-- The joint distribution of the final environment with all orientations
reversed and the reversed holding times on each specified list of moves.
The distribution on the right has the original rates and starts at zero. -/
theorem map_completedPath_reversed (cs : List Choice) (n : ℕ)
    (hn : cs.length=n+1) (S : ℝ) (hS : 0≤S) :
    ((annealedLaw dfix 0).restrict {q |
      (realizedJumpClock q.2.1).count S=n+1 ∧ pathPrefix q.2.2 cs.length=cs}).map
      (fun q => (reverse (translate (pathEnd 0 cs) q.1),
        reverseCompletedGaps n S (gapPrefix (n+1) q.2.1))) =
    ((annealedLaw dfix 0).restrict {q |
      (realizedJumpClock q.2.1).count S=n+1 ∧
      pathPrefix q.2.2 cs.length=cs.reverse.map flipChoice}).map
      (fun q => (q.1,gapPrefix (n+1) q.2.1)) := by
  let F := fun q : Environment dfix × WalkSpace =>
    (reverse (translate (pathEnd 0 cs) q.1),reverseCompletedGaps n S (gapPrefix (n+1) q.2.1))
  let G := fun q : Environment dfix × WalkSpace => (q.1,gapPrefix (n+1) q.2.1)
  have hF : Measurable F :=
    ((measurable_reverse.comp (measurable_translate _)).comp measurable_fst).prodMk
      ((measurable_reverseCompletedGaps n S).comp ((measurable_gapPrefix _).comp
        (measurable_fst.comp measurable_snd)))
  have hG : Measurable G := measurable_fst.prodMk ((measurable_gapPrefix _).comp
    (measurable_fst.comp measurable_snd))
  change ((annealedLaw dfix 0).restrict _).map F =
    ((annealedLaw dfix 0).restrict _).map G
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply hF (hA.prod hB),Measure.map_apply hG (hA.prod hB),
    Measure.restrict_apply (hF (hA.prod hB)),Measure.restrict_apply (hG (hA.prod hB))]
  let A' : Set (Environment dfix) := reverse ⁻¹' A
  let B' : Set ClockSpace := {g | (realizedJumpClock g).count S=n+1 ∧ gapPrefix (n+1) g∈B}
  have hA' : MeasurableSet A' := measurable_reverse hA
  have hB' : MeasurableSet B' := (measurable_count _ (measurableSet_singleton _)).inter
    (measurable_gapPrefix _ hB)
  have hL : (F ⁻¹' (A ×ˢ B)) ∩ {q |
      (realizedJumpClock q.2.1).count S=n+1 ∧ pathPrefix q.2.2 cs.length=cs} =
      {q | (realizedJumpClock q.2.1).count S=n+1 ∧
      reverseCompletedGaps n S (gapPrefix (n+1) q.2.1)∈B ∧
      pathPrefix q.2.2 cs.length=cs ∧ translate (continuousPath 0 q.2 S) q.1∈A'} := by
    ext q
    simp only [F,A',Set.mem_inter_iff,Set.mem_preimage,Set.mem_prod,Set.mem_ofPred_eq]
    have he (hc : (realizedJumpClock q.2.1).count S=n+1)
        (hp : pathPrefix q.2.2 cs.length=cs) :
        continuousPath 0 q.2 S = pathEnd 0 cs := by
      rw [continuousPath,hc,← hn,← pathEnd_prefix,hp]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc,hp⟩
      exact ⟨hc,hb,hp,by rwa [he hc hp]⟩
    · rintro ⟨hc,hb,hp,ha⟩
      exact ⟨⟨by rwa [he hc hp] at ha,hb⟩,hc,hp⟩
  have hlen : (cs.reverse.map flipChoice).length=cs.length := by simp
  have hR : (G ⁻¹' (A ×ˢ B)) ∩ {q |
      (realizedJumpClock q.2.1).count S=n+1 ∧
      pathPrefix q.2.2 cs.length=cs.reverse.map flipChoice} =
      {q | q.1∈A ∧ q.2.1∈B' ∧
       pathPrefix q.2.2 (cs.reverse.map flipChoice).length=cs.reverse.map flipChoice} := by
    ext q
    simp only [G,B',Set.mem_inter_iff,Set.mem_preimage,Set.mem_prod,Set.mem_ofPred_eq,hlen]
    tauto
  rw [hL,hR,annealedLaw_completedPath_reversed cs n hn S hS A' hA' B hB,
    annealedLaw_initialCompletedPath _ A hA B' hB',hlen]
  let H : Environment dfix → ℝ≥0∞ := A.indicator (fun ω =>
    gapLaw B' * ENNReal.ofReal (pathRate ω 0 (cs.reverse.map flipChoice) / 3^cs.length))
  have hH : Measurable H := (measurable_const.mul (ENNReal.measurable_ofReal.comp
    ((pathRate_measurable _ _).div_const _))).indicator hA
  rw [← lintegral_indicator hA',← lintegral_indicator hA]
  calc
    _ = ∫⁻ ω, H (reverse ω) ∂environmentLaw dfix := by
      apply lintegral_congr
      intro ω
      by_cases h : reverse ω∈A <;> simp [A',H,h,B']
    _ = _ := measurePreserving_reverse.lintegral_comp hH

/-- Equality of expectations of every measurable nonnegative function
of the reversed completed path and its corresponding forward path,
conditional on the number of jumps. -/
theorem lintegral_completedPath_reversed (n : ℕ) (S : ℝ) (hS : 0≤S)
    (F : List Choice → (Environment dfix × (Fin (n+1) → ℝ)) → ℝ≥0∞)
    (hF : ∀ cs, Measurable (F cs)) :
    (∫⁻ q in {q : Environment dfix × WalkSpace | (realizedJumpClock q.2.1).count S=n+1},
       F ((pathPrefix q.2.2 (n+1)).reverse.map flipChoice)
        (reverse (translate (continuousPath 0 q.2 S) q.1),
          reverseCompletedGaps n S (gapPrefix (n+1) q.2.1)) ∂annealedLaw dfix 0) =
    ∫⁻ q in {q : Environment dfix × WalkSpace | (realizedJumpClock q.2.1).count S=n+1},
      F (pathPrefix q.2.2 (n+1)) (q.1,gapPrefix (n+1) q.2.1) ∂annealedLaw dfix 0 := by
  classical
  let L := {cs : List Choice // cs.length=n+1}
  let D : L → Set (Environment dfix × WalkSpace) := fun cs =>
    {q | (realizedJumpClock q.2.1).count S=n+1 ∧ pathPrefix q.2.2 (n+1)=cs.val}
  have hD (cs : L) : MeasurableSet (D cs) :=
    ((measurable_count S).comp (measurable_fst.comp measurable_snd)
      (measurableSet_singleton _)).inter
      ((measurable_snd.comp measurable_snd) (show MeasurableSet
        {z : ℕ → Choice | pathPrefix z (n+1)=cs.val} from by
          simpa only [cs.property] using measurableSet_pathPrefix_eq cs.val))
  have hdis : Pairwise (Function.onFun Disjoint D) := by
    intro cs ds hne
    apply Set.disjoint_left.2
    intro q hq hq'
    exact hne (Subtype.ext (hq.2.symm.trans hq'.2))
  have hcover : {q : Environment dfix × WalkSpace | (realizedJumpClock q.2.1).count S=n+1}
      = ⋃ cs : L, D cs := by
    ext q
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨⟨pathPrefix q.2.2 (n+1),List.length_ofFn⟩,h,rfl⟩
    · rintro ⟨cs,hc,hp⟩
      exact hc
  let e : L ≃ L :=
    { toFun := fun cs => ⟨cs.val.reverse.map flipChoice,by simpa using cs.property⟩
      invFun := fun cs => ⟨cs.val.reverse.map flipChoice,by simpa using cs.property⟩
      left_inv := fun cs => Subtype.ext (by
        simp [List.map_reverse,List.map_map,Function.comp_def])
      right_inv := fun cs => Subtype.ext (by
        simp [List.map_reverse,List.map_map,Function.comp_def]) }
  rw [hcover,lintegral_iUnion hD hdis,lintegral_iUnion hD hdis]
  conv_rhs => rw [← e.tsum_eq]
  apply tsum_congr
  intro cs
  let A := fun q : Environment dfix × WalkSpace =>
    (reverse (translate (pathEnd 0 cs.val) q.1),
      reverseCompletedGaps n S (gapPrefix (n+1) q.2.1))
  let B := fun q : Environment dfix × WalkSpace => (q.1,gapPrefix (n+1) q.2.1)
  have hA : Measurable A :=
    ((measurable_reverse.comp (measurable_translate _)).comp measurable_fst).prodMk
      ((measurable_reverseCompletedGaps n S).comp ((measurable_gapPrefix _).comp
        (measurable_fst.comp measurable_snd)))
  have hB : Measurable B := measurable_fst.prodMk ((measurable_gapPrefix _).comp
    (measurable_fst.comp measurable_snd))
  have hmap := map_completedPath_reversed (dfix:=dfix) cs.val n cs.property S hS
  change ((annealedLaw dfix 0).restrict _).map A =
    ((annealedLaw dfix 0).restrict _).map B at hmap
  rw [cs.property] at hmap
  change ((annealedLaw dfix 0).restrict (D cs)).map A =
    ((annealedLaw dfix 0).restrict (D (e cs))).map B at hmap
  have hmid := congrArg (fun μ : Measure (Environment dfix × (Fin (n+1) → ℝ)) =>
    ∫⁻ p, F (e cs).val p ∂μ) hmap
  rw [lintegral_map (hF _) hA,lintegral_map (hF _) hB] at hmid
  have hl : (∫⁻ q in D cs,
       F ((pathPrefix q.2.2 (n+1)).reverse.map flipChoice)
        (reverse (translate (continuousPath 0 q.2 S) q.1),
          reverseCompletedGaps n S (gapPrefix (n+1) q.2.1)) ∂annealedLaw dfix 0) =
      ∫⁻ q in D cs, F (e cs).val (A q) ∂annealedLaw dfix 0 := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=annealedLaw dfix 0) (hD cs)] with q hq
    have hend : continuousPath 0 q.2 S = pathEnd 0 cs.val := by
      rw [continuousPath,hq.1,← pathEnd_prefix,hq.2]
    rw [hend,hq.2]
    rfl
  rw [hl,hmid]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=annealedLaw dfix 0) (hD (e cs))] with q hq
  rw [hq.2]

/-- The zero-jump event is unchanged by reversal. The initial environment
is independent of the clock. -/
theorem lintegral_completedPath_zero (S : ℝ)
    (F : Environment dfix → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q in {q : Environment dfix × WalkSpace | (realizedJumpClock q.2.1).count S=0},
      F (reverse (translate (continuousPath 0 q.2 S) q.1)) ∂annealedLaw dfix 0) =
    ∫⁻ q in {q : Environment dfix × WalkSpace | (realizedJumpClock q.2.1).count S=0},
      F q.1 ∂annealedLaw dfix 0 := by
  let B := {g : ClockSpace | (realizedJumpClock g).count S=0}
  let D := {q : Environment dfix × WalkSpace | q.2.1∈B}
  have hB : MeasurableSet B := measurable_count S (measurableSet_singleton _)
  have hD : MeasurableSet D := (measurable_fst.comp measurable_snd) hB
  change (∫⁻ q in D, _ ∂annealedLaw dfix 0) = ∫⁻ q in D, _ ∂annealedLaw dfix 0
  have he : (∫⁻ q in D, F (reverse (translate (continuousPath 0 q.2 S) q.1)) ∂annealedLaw dfix 0) =
      ∫⁻ q in D, F (reverse q.1) ∂annealedLaw dfix 0 := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=annealedLaw dfix 0) hD] with q hq
    have hz : (realizedJumpClock q.2.1).count S=0 := hq
    simp [continuousPath,hz,walkState,translate_zero]
  rw [he]
  have hmap : ((annealedLaw dfix 0).restrict D).map Prod.fst =
      gapLaw B • environmentLaw dfix := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA,Measure.restrict_apply (measurable_fst hA),
      Measure.smul_apply]
    have hset : Prod.fst ⁻¹' A ∩ D = A ×ˢ (B ×ˢ (Set.univ : Set (ℕ → Choice))) := by
      ext q
      simp [D]
    rw [hset,annealedLaw,Measure.compProd_apply_prod hA (hB.prod MeasurableSet.univ)]
    calc
      _ = ∫⁻ ω in A, gapLaw B ∂environmentLaw dfix := by
        apply lintegral_congr
        intro ω
        simp [quenchedKernel_apply,quenchedLaw,Measure.prod_prod]
      _ = _ := by simp [lintegral_const,smul_eq_mul]
  rw [← lintegral_map (μ:=(annealedLaw dfix 0).restrict D)
    (g:=(Prod.fst : Environment dfix × WalkSpace → Environment dfix))
    (f:=fun ω => F (reverse ω)) (hF.comp measurable_reverse) measurable_fst,
    ← lintegral_map (μ:=(annealedLaw dfix 0).restrict D)
      (g:=(Prod.fst : Environment dfix × WalkSpace → Environment dfix)) hF measurable_fst,hmap]
  simp only [lintegral_smul_measure,smul_eq_mul]
  rw [measurePreserving_reverse.lintegral_comp hF]

end OrientedLines
