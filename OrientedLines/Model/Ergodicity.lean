module

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.Order.Filter.CountableSeparatingOn
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import OrientedLines.Model.Translation

/-!
# Ergodicity of the translation action

The law of the environment is a product of independent fair coins, one for each oriented
line, and a lattice translation permutes the lines. Every finite set of lines is moved off
itself by some translation, and cylinders over disjoint sets of lines are independent.
Approximating an invariant event by a cylinder therefore gives `ℙ(A) = ℙ(A)²`, so that
every event invariant under all lattice translations has probability zero or one. This is
the ergodicity used at lines 473–480 of the manuscript.

The first section proves the zero-one law for an arbitrary product law under a family of
index permutations; the second identifies the environment with such a product.

The last section passes from exact to almost-sure invariance. A function invariant under
the three unit translations is invariant under every lattice translation
(`OrientedLines.ae_eq_comp_translate_of_generators`), the union of the translates of an
almost-invariant event is exactly invariant and almost equal to it
(`OrientedLines.measure_eq_zero_or_one_of_ae_translationInvariant`), and a function almost
invariant under the three unit translations is therefore almost everywhere constant
(`OrientedLines.exists_ae_eq_const_of_ae_translationInvariant`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal symmDiff

namespace OrientedLines

variable {I X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

/-! ## A zero-one law for product laws -/

variable {I X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

/-- the product law of independent copies of `ν` -/
noncomputable abbrev prodLaw : Measure (I → X) := Measure.infinitePi (fun _ : I => ν)

/-- precomposition with a map of the index set -/
def shift (σ : I → I) (f : I → X) : I → X := fun i => f (σ i)

lemma measurable_shift (σ : I → I) : Measurable (shift (X := X) σ) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (σ i)

/-- a cylinder is approximated by the given measurable set -/
theorem exists_cylinder_symmDiff_lt {S : Set (I → X)} (hS : MeasurableSet S)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (F : Finset I) (E : Set ((i : F) → X)), MeasurableSet E ∧
      prodLaw ν (cylinder F E ∆ S) < ε := by
  obtain ⟨B, hB, hBS⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := prodLaw (I := I) ν) isSetRing_measurableCylinders
    (⟨{Set.univ}, Set.countable_singleton _, by
      intro s hs
      rw [Set.mem_singleton_iff] at hs
      subst s
      exact univ_mem_measurableCylinders _, by simp⟩)
    generateFrom_measurableCylinders.symm hS hε
  rcases (mem_measurableCylinders B).mp hB with ⟨F, E, hE, rfl⟩
  exact ⟨F, E, hE, hBS⟩

/-- the preimage of a cylinder under a shift is a cylinder over the image index set -/
theorem shift_preimage_cylinder [DecidableEq I] (σ : I → I) (F : Finset I) {E : Set ((i : F) → X)}
    (hE : MeasurableSet E) :
    ∃ E' : Set ((j : F.image σ) → X), MeasurableSet E' ∧
      shift (X := X) σ ⁻¹' cylinder F E = cylinder (F.image σ) E' := by
  classical
  refine ⟨(fun g : (j : F.image σ) → X => fun i : F =>
    g ⟨σ i.1, Finset.mem_image_of_mem σ i.2⟩) ⁻¹' E, ?_, ?_⟩
  · exact hE.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply _)
  · ext f
    simp only [Set.mem_preimage, mem_cylinder]
    rfl

/-- cylinders over disjoint index sets are independent -/
theorem measure_cylinder_inter (F F' : Finset I) (hdisj : Disjoint F F')
    {E : Set ((i : F) → X)} (hE : MeasurableSet E)
    {E' : Set ((j : F') → X)} (hE' : MeasurableSet E') :
    prodLaw ν (cylinder F E ∩ cylinder F' E')
      = prodLaw ν (cylinder F E) * prodLaw ν (cylinder F' E') := by
  have hind : iIndepFun (fun (i : I) (f : I → X) => f i) (prodLaw (I := I) ν) :=
    iIndepFun_infinitePi (P := fun _ : I => ν) (X := fun _ (x : X) => x)
      (fun _ => measurable_id)
  have h := hind.indepFun_finset F F' hdisj (fun i => measurable_pi_apply i)
  exact h.measure_inter_preimage_eq_mul E E' hE hE'

theorem inter_symmDiff_subset {α : Type*} (a b c d : Set α) :
    (a ∩ b) ∆ (c ∩ d) ⊆ (a ∆ c) ∪ (b ∆ d) := by
  intro x hx
  simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hx ⊢
  tauto

theorem preimage_symmDiff' {α β : Type*} (f : α → β) (s t : Set β) :
    f ⁻¹' (s ∆ t) = (f ⁻¹' s) ∆ (f ⁻¹' t) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_symmDiff]



/-- **Zero-one law for a product law under a family of index shifts.** If every finite set
of coordinates is moved off itself by one of the shifts, then every measurable set
invariant under all of them is null or conull. -/
theorem measure_eq_zero_or_one_of_shiftInvariant [DecidableEq I] {J : Type*} (σ : J → I → I)
    (hpres : ∀ j, MeasurePreserving (shift (X := X) (σ j)) (prodLaw ν) (prodLaw ν))
    (hescape : ∀ F : Finset I, ∃ j, Disjoint F (F.image (σ j)))
    {S : Set (I → X)} (hS : MeasurableSet S)
    (hinv : ∀ j, shift (X := X) (σ j) ⁻¹' S = S) :
    prodLaw (I := I) ν S = 0 ∨ prodLaw (I := I) ν S = 1 := by
  classical
  set μ : Measure (I → X) := prodLaw (I := I) ν with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  set p : ℝ := μ.real S with hp
  have hkey : ∀ ε : ℝ, 0 < ε → |p - p * p| ≤ 4 * ε := by
    intro ε hε
    obtain ⟨F, E, hE, hBS⟩ := exists_cylinder_symmDiff_lt ν hS
      (ENNReal.ofReal_pos.mpr hε)
    rw [← hμ] at hBS
    obtain ⟨n, hdisj⟩ := hescape F
    obtain ⟨E', hE', hpre⟩ := shift_preimage_cylinder (X := X) (σ n) F hE
    set T := shift (X := X) (σ n) with hT
    set B : Set (I → X) := cylinder F E with hB
    have hBmeas : MeasurableSet B := MeasurableSet.cylinder F hE
    have hTmeas : Measurable T := measurable_shift (σ n)
    have hsmall : μ.real (B ∆ S) ≤ ε := by
      have h : (μ (B ∆ S)).toReal ≤ ε := by
        calc (μ (B ∆ S)).toReal ≤ (ENNReal.ofReal ε).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hBS.le
          _ = ε := ENNReal.toReal_ofReal hε.le
      exact h
    -- the shifted cylinder
    have hprod : μ.real (B ∩ T ⁻¹' B) = μ.real B * μ.real B := by
      have h1 : μ (B ∩ T ⁻¹' B) = μ B * μ (T ⁻¹' B) := by
        rw [hpre]
        exact measure_cylinder_inter ν F (F.image (σ n)) hdisj hE hE'
      have h2 : μ (T ⁻¹' B) = μ B := (hpres n).measure_preimage hBmeas.nullMeasurableSet
      rw [Measure.real, h1, h2, ENNReal.toReal_mul]
      rfl
    -- compare with S
    have hSS : S ∩ T ⁻¹' S = S := by rw [hinv n]; exact Set.inter_self S
    have hsub : (S ∩ T ⁻¹' S) ∆ (B ∩ T ⁻¹' B) ⊆ (S ∆ B) ∪ ((T ⁻¹' S) ∆ (T ⁻¹' B)) :=
      inter_symmDiff_subset _ _ _ _
    have hpreS : μ.real ((T ⁻¹' S) ∆ (T ⁻¹' B)) = μ.real (S ∆ B) := by
      rw [← preimage_symmDiff' T S B, Measure.real, Measure.real,
        (hpres n).measure_preimage (hS.symmDiff hBmeas).nullMeasurableSet]
    have hcompare : |μ.real S - μ.real (B ∩ T ⁻¹' B)| ≤ 2 * ε := by
      have h1 : |μ.real (S ∩ T ⁻¹' S) - μ.real (B ∩ T ⁻¹' B)|
          ≤ μ.real ((S ∩ T ⁻¹' S) ∆ (B ∩ T ⁻¹' B)) :=
        abs_measureReal_sub_le_measureReal_symmDiff
          ((hS.inter (hS.preimage hTmeas))).nullMeasurableSet
          ((hBmeas.inter (hBmeas.preimage hTmeas))).nullMeasurableSet
      have h2 : μ.real ((S ∩ T ⁻¹' S) ∆ (B ∩ T ⁻¹' B)) ≤ 2 * ε := by
        refine (measureReal_mono hsub (by finiteness)).trans ?_
        refine (measureReal_union_le _ _).trans ?_
        have hsym : μ.real (S ∆ B) = μ.real (B ∆ S) := by rw [symmDiff_comm]
        rw [hpreS, hsym]
        linarith
      calc |μ.real S - μ.real (B ∩ T ⁻¹' B)|
          = |μ.real (S ∩ T ⁻¹' S) - μ.real (B ∩ T ⁻¹' B)| := by rw [hSS]
        _ ≤ μ.real ((S ∩ T ⁻¹' S) ∆ (B ∩ T ⁻¹' B)) := h1
        _ ≤ 2 * ε := h2
    have habs : |μ.real B - p| ≤ ε := by
      rw [hp]
      calc |μ.real B - μ.real S| ≤ μ.real (B ∆ S) :=
            abs_measureReal_sub_le_measureReal_symmDiff hBmeas.nullMeasurableSet
              hS.nullMeasurableSet
        _ ≤ ε := hsmall
    have hB01 : 0 ≤ μ.real B ∧ μ.real B ≤ 1 :=
      ⟨measureReal_nonneg, measureReal_le_one⟩
    have hp01 : 0 ≤ p ∧ p ≤ 1 :=
      ⟨measureReal_nonneg, measureReal_le_one⟩
    have hsq : |μ.real B * μ.real B - p * p| ≤ 2 * ε := by
      have hfact : μ.real B * μ.real B - p * p = (μ.real B - p) * (μ.real B + p) := by ring
      rw [hfact, abs_mul]
      have h2 : |μ.real B + p| ≤ 2 := by
        rw [abs_of_nonneg (by linarith [hB01.1, hp01.1])]
        linarith [hB01.2, hp01.2]
      calc |μ.real B - p| * |μ.real B + p| ≤ ε * 2 :=
            mul_le_mul habs h2 (abs_nonneg _) hε.le
        _ = 2 * ε := by ring
    calc |p - p * p| ≤ |p - μ.real (B ∩ T ⁻¹' B)| + |μ.real (B ∩ T ⁻¹' B) - p * p| :=
          abs_sub_le _ _ _
      _ ≤ 2 * ε + 2 * ε := by
          refine add_le_add ?_ ?_
          · rw [hp]; exact hcompare
          · rw [hprod]; exact hsq
      _ = 4 * ε := by ring
  have hzero : p - p * p = 0 := by
    by_contra hne
    have hpos : 0 < |p - p * p| := abs_pos.mpr hne
    have := hkey (|p - p * p| / 8) (by linarith)
    linarith
  have hfac : p * (1 - p) = 0 := by nlinarith [hzero]
  rcases mul_eq_zero.mp hfac with h | h
  · left
    have : μ.real S = 0 := by rw [← hp]; exact h
    rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top μ S)] at this
  · right
    have hps : p = 1 := by linarith [sub_eq_zero.mp (by linarith : (1:ℝ) - p = 0)]
    have : μ.real S = 1 := by rw [← hp]; exact hps
    rw [Measure.real] at this
    rwa [← ENNReal.toReal_eq_one_iff, ← Measure.real]

/-! ## The environment as one product over all lines -/

variable {dfix : ℕ}

/-- the flat index set of all oriented lines -/
abbrev FlatIndex (dfix : ℕ) := (i : OrientedAxis dfix) × TransversePlane i.1

/-- the nested environment viewed as one product over all lines -/
noncomputable def curryEquiv (dfix : ℕ) :
    (FlatIndex dfix → Bool) ≃ᵐ Environment dfix :=
  MeasurableEquiv.piCurry (fun (_ : OrientedAxis dfix) (_ : TransversePlane _) => Bool)

theorem map_curryEquiv (dfix : ℕ) :
    (Measure.infinitePi (fun _ : FlatIndex dfix => fairOrientation)).map (curryEquiv dfix)
      = environmentLaw dfix :=
  Measure.infinitePi_map_piCurry (fun _ _ => fairOrientation)

theorem measurePreserving_curryEquiv (dfix : ℕ) :
    MeasurePreserving (curryEquiv dfix)
      (Measure.infinitePi (fun _ : FlatIndex dfix => fairOrientation)) (environmentLaw dfix) :=
  ⟨(curryEquiv dfix).measurable, map_curryEquiv dfix⟩

/-- the shift of the flat index set induced by a lattice translation -/
def flatShift (x : Lattice) (b : FlatIndex dfix) : FlatIndex dfix :=
  ⟨b.1, planeShift b.1.1 x b.2⟩

theorem curryEquiv_comp_shift (x : Lattice) (f : FlatIndex dfix → Bool) :
    curryEquiv dfix (fun b => f (flatShift x b)) = translate x (curryEquiv dfix f) := by
  rfl

/-- some axis different from the given one -/
def otherAxis (i : Axis) : Axis := if i = 0 then 1 else 0

theorem otherAxis_ne (i : Axis) : otherAxis i ≠ i := by
  unfold otherAxis
  fin_cases i <;> decide

theorem transverse_apply_of_ne {i j : Axis} (hij : j ≠ i) (x : Lattice) :
    (transverse i x).1 j = x j := by
  simp [transverse, Function.update_of_ne hij]

/-- **Every finite set of lines is moved off itself by some translation.** -/
theorem exists_flatShift_disjoint (F : Finset (FlatIndex dfix)) :
    ∃ x : Lattice, Disjoint F (F.image (flatShift x)) := by
  classical
  set M : ℕ := F.sup (fun b => (Finset.univ : Finset Axis).sup
    (fun j => (b.2.1 j).natAbs)) with hM
  have hbound : ∀ b ∈ F, ∀ j : Axis, (b.2.1 j).natAbs ≤ M := by
    intro b hb j
    exact le_trans (Finset.le_sup (f := fun j => (b.2.1 j).natAbs) (Finset.mem_univ j))
      (Finset.le_sup (f := fun b : FlatIndex dfix =>
        (Finset.univ : Finset Axis).sup (fun j => (b.2.1 j).natAbs)) hb)
  refine ⟨fun _ => ((2 * M + 1 : ℕ) : ℤ), ?_⟩
  rw [Finset.disjoint_left]
  rintro b hb hb'
  obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hb'
  have hfst : a.1 = b.1 := by rw [← hab]; rfl
  set i : Axis := b.1.1 with hi
  set j : Axis := otherAxis i with hj
  have hji : j ≠ i := otherAxis_ne i
  have hval : b.2.1 j = ((2 * M + 1 : ℕ) : ℤ) + a.2.1 j := by
    have h2 : (flatShift (dfix := dfix) (fun _ => ((2 * M + 1 : ℕ) : ℤ)) a).2.1 j
        = b.2.1 j := by rw [hab]
    rw [← h2]
    show (transverse a.1.1 ((fun _ => ((2 * M + 1 : ℕ) : ℤ)) + a.2.1)).1 j = _
    rw [transverse_apply_of_ne (by rw [hfst]; exact hji)]
    rfl
  have h1 : (b.2.1 j).natAbs ≤ M := hbound b hb j
  have h2 : (a.2.1 j).natAbs ≤ M := hbound a ha j
  have h1' : |b.2.1 j| ≤ (M : ℤ) := by rwa [Int.abs_eq_natAbs, Int.ofNat_le]
  have h2' : |a.2.1 j| ≤ (M : ℤ) := by rwa [Int.abs_eq_natAbs, Int.ofNat_le]
  have := abs_le.mp h1'
  have := abs_le.mp h2'
  push_cast at hval
  omega

/-! ## Ergodicity of the translation action -/

theorem shift_eq (x : Lattice) (f : FlatIndex dfix → Bool) :
    shift (flatShift x) f = (curryEquiv dfix).symm (translate x (curryEquiv dfix f)) := by
  rw [← curryEquiv_comp_shift x f]
  exact ((curryEquiv dfix).symm_apply_apply _).symm

theorem measurePreserving_flatShift (x : Lattice) :
    MeasurePreserving (shift (X := Bool) (flatShift (dfix := dfix) x))
      (prodLaw fairOrientation) (prodLaw fairOrientation) := by
  have h1 : MeasurePreserving (curryEquiv dfix) (prodLaw fairOrientation)
      (environmentLaw dfix) := measurePreserving_curryEquiv dfix
  have h2 := measurePreserving_translate (dfix := dfix) x
  have h3 : MeasurePreserving (curryEquiv dfix).symm (environmentLaw dfix)
      (prodLaw fairOrientation) := MeasurePreserving.symm (curryEquiv dfix) h1
  have heq : shift (X := Bool) (flatShift (dfix := dfix) x)
      = (curryEquiv dfix).symm ∘ (translate x) ∘ (curryEquiv dfix) := funext (shift_eq x)
  rw [heq]
  exact h3.comp (h2.comp h1)

/-- **Ergodicity of the translation action.** Every event invariant under all lattice
translations has probability zero or one (lines 473–480 of the manuscript). -/
theorem measure_eq_zero_or_one_of_translationInvariant {S : Set (Environment dfix)}
    (hS : MeasurableSet S) (hinv : ∀ x : Lattice, translate x ⁻¹' S = S) :
    environmentLaw dfix S = 0 ∨ environmentLaw dfix S = 1 := by
  set S' : Set (FlatIndex dfix → Bool) := curryEquiv dfix ⁻¹' S with hS'
  have hS'meas : MeasurableSet S' := hS.preimage (curryEquiv dfix).measurable
  have hmeasure : prodLaw fairOrientation S' = environmentLaw dfix S :=
    (measurePreserving_curryEquiv dfix).measure_preimage hS.nullMeasurableSet
  have hinv' : ∀ x : Lattice, shift (X := Bool) (flatShift (dfix := dfix) x) ⁻¹' S' = S' := by
    intro x
    have hcomp : (curryEquiv dfix) ∘ shift (X := Bool) (flatShift (dfix := dfix) x)
        = (translate x) ∘ (curryEquiv dfix) := funext (curryEquiv_comp_shift x)
    rw [hS', ← Set.preimage_comp, hcomp, Set.preimage_comp, hinv x]
  have := measure_eq_zero_or_one_of_shiftInvariant (I := FlatIndex dfix) (X := Bool)
    fairOrientation (J := Lattice) flatShift measurePreserving_flatShift
    exists_flatShift_disjoint hS'meas hinv'
  rwa [hmeasure] at this

/-! ### From exact to almost-sure invariance -/

/-- Every lattice vector is the sum of integer multiples of the three unit vectors. -/
theorem sum_smul_unitVec (x : Lattice) : ∑ i : Axis, x i • unitVec i = x := by
  funext j
  rw [Finset.sum_apply]
  simp [unitVec, Pi.single_apply]

/-- A function almost invariant under the three unit translations is almost invariant under
every lattice translation: the set of `x` for which `g ∘ τ_x =ᵐ g` contains the unit vectors
and is a subgroup of `ℤ³`. -/
theorem ae_eq_comp_translate_of_generators {X : Type*} [MeasurableSpace X]
    {g : Environment dfix → X}
    (h : ∀ i : Axis, (fun ω => g (translate (unitVec i) ω)) =ᵐ[environmentLaw dfix] g) :
    ∀ x : Lattice, (fun ω => g (translate x ω)) =ᵐ[environmentLaw dfix] g := by
  classical
  have hpull : ∀ (y : Lattice) {u v : Environment dfix → X},
      u =ᵐ[environmentLaw dfix] v →
      (fun ω => u (translate y ω)) =ᵐ[environmentLaw dfix] fun ω => v (translate y ω) := by
    intro y u v huv
    exact (measurePreserving_translate (dfix := dfix) y).quasiMeasurePreserving.ae huv
  set P : Lattice → Prop :=
    fun x => (fun ω => g (translate x ω)) =ᵐ[environmentLaw dfix] g with hP
  have hzero : P 0 := by
    simp only [hP, translate_zero]
    exact Filter.EventuallyEq.rfl
  have hadd : ∀ x y : Lattice, P x → P y → P (x + y) := by
    intro x y hx hy
    have key : (fun ω => g (translate x (translate y ω)))
        =ᵐ[environmentLaw dfix] fun ω => g (translate y ω) := hpull y hx
    have hrw : (fun ω : Environment dfix => g (translate (x + y) ω))
        = fun ω => g (translate x (translate y ω)) := by
      funext ω; rw [translate_translate]
    show (fun ω => g (translate (x + y) ω)) =ᵐ[environmentLaw dfix] g
    rw [hrw]
    exact key.trans hy
  have hneg : ∀ x : Lattice, P x → P (-x) := by
    intro x hx
    have key : (fun ω => g (translate x (translate (-x) ω)))
        =ᵐ[environmentLaw dfix] fun ω => g (translate (-x) ω) := hpull (-x) hx
    have hrw : (fun ω : Environment dfix => g (translate x (translate (-x) ω))) = g := by
      funext ω
      rw [translate_translate]
      simp
    rw [hrw] at key
    show (fun ω => g (translate (-x) ω)) =ᵐ[environmentLaw dfix] g
    exact key.symm
  have hsmul : ∀ (i : Axis) (n : ℤ), P (n • unitVec i) := by
    intro i n
    induction n using Int.induction_on with
    | zero => simpa using hzero
    | succ k ih =>
        have := hadd _ _ ih (h i)
        simpa [add_smul] using this
    | pred k ih =>
        have hkey := hadd _ _ ih (hneg _ (h i))
        have hrw : (-(k : ℤ) - 1) • unitVec i
            = (-(k : ℤ)) • unitVec i + -(unitVec i) := by
          rw [sub_smul, one_smul, sub_eq_add_neg]
        rw [hrw]
        exact hkey
  have hfin : ∀ (x : Lattice) (s : Finset Axis), P (∑ i ∈ s, x i • unitVec i) := by
    intro x s
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hadd _ _ (hsmul a (x a)) ih
  intro x
  have := hfin x Finset.univ
  rwa [sum_smul_unitVec] at this

/-- **The zero-one law for almost-invariant events.** The union of the translates of an
almost-invariant event is exactly invariant and almost equal to it. -/
theorem measure_eq_zero_or_one_of_ae_translationInvariant {S : Set (Environment dfix)}
    (hS : MeasurableSet S) (hinv : ∀ x : Lattice, translate x ⁻¹' S =ᵐ[environmentLaw dfix] S) :
    environmentLaw dfix S = 0 ∨ environmentLaw dfix S = 1 := by
  classical
  set T : Set (Environment dfix) := ⋃ x : Lattice, translate x ⁻¹' S with hT
  have hTmeas : MeasurableSet T :=
    MeasurableSet.iUnion fun x => hS.preimage (measurable_translate x)
  have hTinv : ∀ y : Lattice, translate y ⁻¹' T = T := by
    intro y
    ext ω
    simp only [hT, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x + y, ?_⟩
      rw [← translate_translate]
      exact hx
    · rintro ⟨z, hz⟩
      refine ⟨z - y, ?_⟩
      show translate (z - y) (translate y ω) ∈ S
      rw [translate_translate, sub_add_cancel]
      exact hz
  have hsub : S ⊆ T := by
    intro ω hω
    exact Set.mem_iUnion.2 ⟨0, by simpa using hω⟩
  have hnull : environmentLaw dfix (T \ S) = 0 := by
    have hcover : T \ S ⊆ ⋃ x : Lattice, (translate x ⁻¹' S \ S) := by
      rintro ω ⟨hωT, hωS⟩
      obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hωT
      exact Set.mem_iUnion.2 ⟨x, hx, hωS⟩
    refine measure_mono_null hcover ?_
    refine measure_iUnion_null fun x => ?_
    exact ((ae_eq_set.1 (hinv x)).1)
  have hTS : T =ᵐ[environmentLaw dfix] S :=
    ae_eq_set.2 ⟨hnull, by simp [Set.sdiff_eq_empty.2 hsub]⟩
  have hmeas : environmentLaw dfix T = environmentLaw dfix S := measure_congr hTS
  rcases measure_eq_zero_or_one_of_translationInvariant hTmeas hTinv with h | h
  · exact Or.inl (hmeas ▸ h)
  · exact Or.inr (hmeas ▸ h)

/-- **A function almost invariant under the three unit translations is almost everywhere
constant.** -/
theorem exists_ae_eq_const_of_ae_translationInvariant {X : Type*} [MeasurableSpace X]
    [Nonempty X] [MeasurableSpace.CountablySeparated X] {g : Environment dfix → X}
    (hg : Measurable g)
    (h : ∀ i : Axis, (fun ω => g (translate (unitVec i) ω)) =ᵐ[environmentLaw dfix] g) :
    ∃ c : X, g =ᵐ[environmentLaw dfix] Function.const (Environment dfix) c := by
  have hall := ae_eq_comp_translate_of_generators h
  refine Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  have hSmeas : MeasurableSet (g ⁻¹' U) := hg hU
  have hinv : ∀ x : Lattice,
      translate x ⁻¹' (g ⁻¹' U) =ᵐ[environmentLaw dfix] g ⁻¹' U := by
    intro x
    exact ((hall x).mono fun ω hω => by
      simp only [Set.mem_preimage]
      rw [show g (translate x ω) = g ω from hω]).set_eq
  rcases measure_eq_zero_or_one_of_ae_translationInvariant hSmeas hinv with h0 | h1
  · refine Or.inr ?_
    rw [ae_iff]
    have he : {a : Environment dfix | ¬ g a ∉ U} = g ⁻¹' U := by ext a; simp
    rw [he]
    exact h0
  · refine Or.inl ?_
    rw [ae_iff]
    have he : {a : Environment dfix | g a ∉ U} = (g ⁻¹' U)ᶜ := rfl
    rw [he, prob_compl_eq_zero_iff hSmeas]
    exact h1

end OrientedLines
