module
public import OrientedLines.Model.TransverseReturnFourier
public import OrientedLines.Model.ShiftedSymmetricTransition
public import OrientedLines.Model.FiniteLineCovariance

/-! # The transverse mass of the symmetric translation walk -/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal
namespace OrientedLines

noncomputable def symmetricChoiceLaw : Measure Choice :=
  (PMF.ofFintype (fun _ : Choice=>(6:ℝ≥0∞)⁻¹) (by norm_num [Choice,Axis,Finset.sum_const,nsmul_eq_mul]; exact ENNReal.mul_inv_cancel (by norm_num) (by simp))).toMeasure

instance symmetricChoiceLaw_probability : IsProbabilityMeasure symmetricChoiceLaw := by
  unfold symmetricChoiceLaw; infer_instance

theorem symmetricChoiceLaw_singleton (c : Choice) : symmetricChoiceLaw {c}=(6:ℝ≥0∞)⁻¹ := by
  rw [symmetricChoiceLaw,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.ofFintype_apply]

theorem map_symmetricChoiceLaw_transverseMark :
    symmetricChoiceLaw.map transverseMark=transverseMarkPMF.toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro m
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  cases m with
  | none =>
      have h : transverseMark ⁻¹' {none} = ({((0:Axis),false)} : Set Choice) ∪ {((0:Axis),true)} := by
        ext c
        rcases c with ⟨i,s⟩
        cases s <;> simp [transverseMark_none_iff]
      rw [h,measure_union (by simp) (measurableSet_singleton _),symmetricChoiceLaw_singleton,
        symmetricChoiceLaw_singleton]
      change (6:ℝ≥0∞)⁻¹+(6:ℝ≥0∞)⁻¹=1/3
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_div,ENNReal.toReal_inv]
      norm_num
  | some c =>
      have h : transverseMark ⁻¹' {some c} = {(c.1.1,c.2)} := by
        ext b
        rcases b with ⟨j,s⟩
        simp only [Set.mem_preimage,mem_singleton_iff,transverseMark]
        split
        · rename_i hj
          simp only [reduceCtorEq,Prod.mk.injEq,false_iff]
          exact fun hn=>c.1.2 (hn.1.symm.trans hj)
        · rcases c with ⟨⟨j',hj'⟩,s'⟩
          simp only [Option.some.injEq,Prod.mk.injEq,Subtype.mk.injEq]
      rw [h,symmetricChoiceLaw_singleton]
      change (6:ℝ≥0∞)⁻¹=1/6
      rw [one_div]

theorem uniformChoiceWord_integral (n : ℕ) (f : (Fin n→Choice)→ℝ) :
    (∫ c,f c ∂Measure.pi (fun _ : Fin n=>symmetricChoiceLaw))=
      (1/6:ℝ)^n * ∑ c,f c := by
  have hI : Integrable f (Measure.pi (fun _ : Fin n=>symmetricChoiceLaw)) :=
    Integrable.of_finite
  rw [integral_fintype hI,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  simp only [Measure.real,Measure.pi_singleton,symmetricChoiceLaw_singleton,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
    smul_eq_mul,one_div]

theorem transverseMarkJump_eq_spatialJump (c : Choice) (j : Axis) (hj : j≠0) :
    transverseMarkJump (transverseMark c) j=spatialJump c j := by
  rcases c with ⟨i,s⟩
  by_cases hi : i=0
  · subst i
    simp [transverseMark,transverseMarkJump,spatialJump,unitVec,Pi.smul_apply,Pi.single_eq_of_ne hj]
  · simp [transverseMark,hi,transverseMarkJump]

theorem transverseMarkMass_eq_word_sum (n : ℕ) (x : {j : Axis // j≠0}→ℤ) :
    transverseMarkMass n x=(1/6:ℝ)^n *
      ∑ c : Fin n→Choice, if (fun j : {j : Axis // j≠0}=>∑ k,spatialJump (c k) j.1)=x then 1 else 0 := by
  classical
  let μ := Measure.infinitePi fun _ : ℕ=>transverseMarkPMF.toMeasure
  let ν := Measure.pi fun _ : Fin n=>symmetricChoiceLaw
  let M := Measure.pi fun _ : Fin n=>transverseMarkPMF.toMeasure
  let p : (Fin n→TransverseMark)→({j : Axis // j≠0}→ℤ) :=
    fun m j=>∑ k,transverseMarkJump (m k) j.1
  let e : Fin n ≃ (Finset.range n) := ⟨fun k=>⟨k,Finset.mem_range.mpr k.isLt⟩,
    fun k=>⟨k,Finset.mem_range.mp k.property⟩,fun _=>rfl,fun _=>rfl⟩
  let restr : (ℕ→TransverseMark)→Fin n→TransverseMark := fun m k=>m k
  have hr : Measurable restr := measurable_pi_lambda _ fun _=>measurable_pi_apply _
  have hmap : μ.map restr=M := by
    have he := Measure.pi_map_piCongrLeft e.symm (fun _ : Fin n=>transverseMarkPMF.toMeasure)
    change μ.map ((fun m : Finset.range n→TransverseMark=>fun k : Fin n=>m (e k)) ∘
      (Finset.range n).restrict)=M
    rw [← Measure.map_map (show Measurable (fun m : Finset.range n→TransverseMark=>fun k : Fin n=>m (e k)) from measurable_of_countable _) (show Measurable (Finset.range n).restrict from measurable_pi_lambda _ fun _=>measurable_pi_apply _),
      Measure.infinitePi_map_restrict]
    have hEq : (fun m : Finset.range n→TransverseMark=>fun k : Fin n=>m (e k)) =
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n=>TransverseMark) e.symm : (Finset.range n→TransverseMark)→Fin n→TransverseMark) := by
      funext m k
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin n=>TransverseMark) e.symm m (e k)
      simpa using h.symm
    rw [hEq]
    exact he
  let T : (Fin n→Choice)→Fin n→TransverseMark := fun c k=>transverseMark (c k)
  have ht : Measurable T := measurable_of_countable _
  have htmap : ν.map T=M := by
    rw [Measure.pi_map_pi (fun _=>(measurable_of_countable transverseMark).aemeasurable)]
    simp only [map_symmetricChoiceLaw_transverseMark]
    rfl
  let A : Set (Fin n→TransverseMark) := p ⁻¹' {x}
  have hA : MeasurableSet A := (measurable_of_countable p) (measurableSet_singleton _)
  have hmass : transverseMarkMass n x=M.real A := by
    unfold transverseMarkMass
    rw [← hmap]
    change (μ _).toReal=((μ.map restr) A).toReal
    rw [Measure.map_apply hr hA]
    congr 2
    ext m
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_singleton_iff,A,p,restr]
    have he : (fun j : {j : Axis // j≠0}=>∑ k∈Finset.range n,transverseMarkJump (m k) j.1)=
      (fun j : {j : Axis // j≠0}=>∑ k : Fin n,transverseMarkJump (m k) j.1) := by
      funext j
      exact (Fin.sum_univ_eq_sum_range (fun k : ℕ=>transverseMarkJump (m k) j.1) n).symm
    rw [he]
  rw [hmass,← htmap,Measure.real,Measure.map_apply ht hA,← Measure.real,
    ← integral_indicator_one (hA.preimage ht),uniformChoiceWord_integral]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  have he : p (T c)=(fun j : {j : Axis // j≠0}=>∑ k,spatialJump (c k) j.1) := by
    funext j
    simp only [p,T,transverseMarkJump_eq_spatialJump _ _ j.property]
  simp [Set.indicator,A,he]

/-- Axis permutation reduces every transverse projection to the fixed
two-dimensional mark chain. -/
theorem symmetricTransverseMass_le (i : Axis) (n : ℕ) (x : {j : Axis // j≠i}→ℤ) :
    (1/6:ℝ)^n * ∑ c : Fin n→Choice,
      (if (fun j : {j : Axis // j≠i}=>∑ k,spatialJump (c k) j.1)=x then 1 else 0) ≤
        6/((n:ℝ)+1) := by
  classical
  let e := Equiv.swap i (0:Axis)
  let E : {j : Axis // j≠i} ≃ {j : Axis // j≠0} :=
    ⟨fun j=>⟨e j.1,fun h=>j.2 (e.injective (h.trans (Equiv.swap_apply_left i 0).symm))⟩,
      fun j=>⟨e j.1,fun h=>j.2 (e.injective (h.trans (Equiv.swap_apply_right i 0).symm))⟩,
      fun j=>Subtype.ext (Equiv.swap_apply_self i 0 j.val),
      fun j=>Subtype.ext (Equiv.swap_apply_self i 0 j.val)⟩
  let C : Choice ≃ Choice := e.prodCongr (Equiv.refl Bool)
  have hC (c : Choice) (j : Axis) : spatialJump (C c) (e j)=spatialJump c j := by
    by_cases h : j=c.1
    · subst j
      simp [C,spatialJump,unitVec,Pi.smul_apply]
    · have h' : e j≠e c.1 := fun hh=>h (e.injective hh)
      simp [C,spatialJump,unitVec,Pi.smul_apply,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h']
  have he : (∑ c : Fin n→Choice,
      (if (fun j : {j : Axis // j≠i}=>∑ k,spatialJump (c k) j.1)=x then (1:ℝ) else 0))=
      ∑ c : Fin n→Choice,
        (if (fun j : {j : Axis // j≠0}=>∑ k,spatialJump (c k) j.1)=x ∘ E.symm then 1 else 0) := by
    apply Fintype.sum_equiv (Equiv.piCongrRight (fun _ : Fin n=>C)) _ _
    intro c
    congr 1
    apply propext
    constructor
    · intro h
      funext j
      have hh := congrFun h (E.symm j)
      change (∑ k,spatialJump (C (c k)) j.1)=x (E.symm j)
      have hJ : e (E.symm j).val=j.val := congrArg Subtype.val (E.apply_symm_apply j)
      rw [← hJ]
      simpa only [hC] using hh
    · intro h
      funext j
      have hh := congrFun h (E j)
      change (∑ k,spatialJump (C (c k)) (e j.1))=x (E.symm (E j)) at hh
      simpa only [hC,Equiv.symm_apply_apply] using hh
  rw [he,← transverseMarkMass_eq_word_sum]
  by_cases hn : n=0
  · subst n
    have h := measure_mono (μ:=Measure.infinitePi fun _ : ℕ=>transverseMarkPMF.toMeasure)
      (Set.subset_univ {m : ℕ→TransverseMark | (fun j : {j : Axis // j≠0}=>∑ k∈Finset.range 0,transverseMarkJump (m k) j.1)=x ∘ E.symm})
    rw [measure_univ] at h
    have h' := ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠∞) h
    unfold transverseMarkMass
    simp only [Measure.real] 
    norm_num at h' ⊢
    linarith
  · have hn' := Nat.pos_of_ne_zero hn
    have hnR : 1≤(n:ℝ) := by exact_mod_cast hn'
    have hpow : (1/3:ℝ)^n ≤ (n:ℝ)⁻¹ := by
      have he' : ∀ m : ℕ,m≤3^m := by
        intro m
        induction m with
        | zero=>simp
        | succ n ih=>
          rw [pow_succ]
          have hp : 0<(3:ℕ)^n := by positivity
          omega
      rw [one_div,inv_pow]
      exact inv_anti₀ (by positivity) (by exact_mod_cast he' n)
    refine (transverseMarkMass_le n hn' _).trans ?_
    have hn0 : 0<(n:ℝ) := by positivity
    calc
      _ ≤ 3/(n:ℝ) := by
        rw [← div_div]
        have hpi := Real.pi_le_four
        calc
          3*Real.pi/8/(n:ℝ)+(1/3:ℝ)^n ≤ (3*Real.pi/8)/(n:ℝ)+(n:ℝ)⁻¹ := by gcongr
          _ ≤ _ := by rw [← one_div,← add_div]; gcongr; linarith
      _ ≤ _ := by apply (div_le_div_iff₀ hn0 (by positivity)).mpr; linarith

/-- Summing the transverse mass over the integer square of radius K. -/
theorem symmetricTransverseStrip_le (i : Axis) (n K : ℕ) :
    (1/6:ℝ)^n * ∑ c : Fin n→Choice,
      (if ∀ j : Axis, j≠i→|(∑ k,spatialJump (c k) j : ℤ)|≤(K:ℤ) then (1:ℝ) else 0) ≤
        6*((2:ℝ)*K+1)^2/((n:ℝ)+1) := by
  classical
  let B : Finset ({j : Axis // j≠i}→ℤ) :=
    Fintype.piFinset (fun _=>Finset.Icc (-(K:ℤ)) (K:ℤ))
  let p : (Fin n→Choice)→({j : Axis // j≠i}→ℤ) := fun c j=>∑ k,spatialJump (c k) j.1
  have hB (c : Fin n→Choice) : p c∈B ↔ ∀ j : Axis,j≠i→|(∑ k,spatialJump (c k) j : ℤ)|≤(K:ℤ) := by
    simp only [B,Fintype.mem_piFinset,Finset.mem_Icc,← abs_le,p,Subtype.forall]
  have he (c : Fin n→Choice) : (if ∀ j : Axis,j≠i→|(∑ k,spatialJump (c k) j : ℤ)|≤(K:ℤ) then (1:ℝ) else 0)=
      ∑ x∈B,if p c=x then 1 else 0 := by
    simp only [← hB]
    simp [Finset.sum_ite_eq',eq_comm]
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  calc
    _ ≤ ∑ _x∈B,(6:ℝ)/((n:ℝ)+1) := by
      apply Finset.sum_le_sum
      intro x hx
      exact symmetricTransverseMass_le i n x
    _ = _ := by
      have hcard : B.card=(2*K+1)^2 := by
        simp only [B,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,card_transverse_axes]
        congr 1
        rw [Int.card_Icc]
        omega
      rw [Finset.sum_const,hcard,nsmul_eq_mul]
      push_cast
      ring

end OrientedLines
