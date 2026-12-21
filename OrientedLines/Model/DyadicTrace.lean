module

public import OrientedLines.Model.ShortContraction

/-! # Mean energies and trace identities for a change of normalization -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

variable (l : ℕ) (hν : 0 < ν) (m : StreamMultipliers dfix (2*Real.pi)) (a : Axis → ℝ)

/-- Expected quadratic form in the normalization a. -/
noncomputable def dyadicEnergy (x : Axis ⊕ Axis → ℝ) : ℝ :=
  ∫ ω, x ⬝ᵥ ((dyadicBox l).normalizedCoarseMatrix (dyadicBox_pos l) hν
    (multiplierPlaquette m ω) a *ᵥ x) ∂environmentLaw dfix

/-- The i-th diagonal entry of the normalized mean gradient block. -/
noncomputable def gradientEntry (i : Axis) : ℝ :=
  (dyadicBox l).meanCoarseBil (environmentLaw dfix) (dyadicBox_pos l) (fun _ _ => hν)
    (multiplierPlaquette m) (Pi.single i 1,0) (Pi.single i 1,0) / a i

theorem dyadicEnergy_eq_coarseForm (p q : Axis → ℝ) :
    dyadicEnergy l hν m a (Sum.elim p q) =
    ∫ ω, (dyadicBox l).coarseForm (fun _ _ => ν) (multiplierPlaquette m ω)
      (fun i => p i/Real.sqrt (a i)) (fun i => q i*Real.sqrt (a i)) ∂environmentLaw dfix := by
  unfold dyadicEnergy
  simp_rw [Box.dot_normalizedCoarseMatrix_eq_coarseForm,normalizedDatum_eq]
  simp only [mul_comm (Real.sqrt _)]

theorem dyadicEnergy_split {b : Axis → ℝ} (ha : ∀ i, 0 < a i)
    (hc : (dyadicBox l).CanonicalMean (dyadicBox_pos l) hν m b) (p q : Axis → ℝ) :
    dyadicEnergy l hν m a (Sum.elim p q) =
      (dyadicBox l).meanCoarseBil (environmentLaw dfix) (dyadicBox_pos l) (fun _ _ => hν)
        (multiplierPlaquette m) (fun i => p i/Real.sqrt (a i),0) (fun i => p i/Real.sqrt (a i),0)
        + ∑ i, (a i/b i)*(q i)^2 := by
  rw [dyadicEnergy_eq_coarseForm]
  let P : Datum 3 := (fun i => p i/Real.sqrt (a i),fun i => q i*Real.sqrt (a i))
  change (∫ ω, (dyadicBox l).coarseForm (fun _ _ => ν) (multiplierPlaquette m ω) P.1 P.2 ∂environmentLaw dfix) = _
  simp_rw [Box.coarseForm_eq_coarseBil _ (dyadicBox_pos l) (fun _ _ => hν)]
  change (dyadicBox l).meanCoarseBil (environmentLaw dfix) (dyadicBox_pos l) (fun _ _ => hν)
    (multiplierPlaquette m) P P = _
  rw [hc.1 P P]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (b i)⁻¹*(q i*Real.sqrt (a i)*(q i*Real.sqrt (a i))) = _
  rw [← sq,mul_pow,Real.sq_sqrt (ha i).le]
  ring

theorem dyadicEnergy_single {b : Axis → ℝ} (ha : ∀ i, 0 < a i)
    (hc : (dyadicBox l).CanonicalMean (dyadicBox_pos l) hν m b) (i : Axis) (q : Axis → ℝ) :
    dyadicEnergy l hν m a (Sum.elim (Pi.single i 1) q) =
      gradientEntry l hν m a i + ∑ j, (a j/b j)*(q j)^2 := by
  rw [dyadicEnergy_split l hν m a ha hc]
  have hp : ((fun j : Axis => (Pi.single i 1 : Axis → ℝ) j/Real.sqrt (a j)),(0:Axis→ℝ)) =
      (Real.sqrt (a i))⁻¹ • ((Pi.single i 1,0):Datum 3) := by
    ext j <;> by_cases hij : j=i <;> simp [hij,div_eq_mul_inv]
  rw [hp,Box.meanCoarseBil_smul_left,Box.meanCoarseBil_smul_right,← mul_assoc,← sq,inv_pow,
    Real.sq_sqrt (ha i).le]
  unfold gradientEntry
  ring

theorem dyadicEnergy_flux {b : Axis → ℝ} (ha : ∀ i, 0 < a i)
    (hc : (dyadicBox l).CanonicalMean (dyadicBox_pos l) hν m b) (i : Axis) :
    dyadicEnergy l hν m a (Sum.elim 0 (Pi.single i 1)) = a i/b i := by
  rw [dyadicEnergy_split l hν m a ha hc]
  have hz : (dyadicBox l).meanCoarseBil (environmentLaw dfix) (dyadicBox_pos l)
      (fun _ _ => hν) (multiplierPlaquette m) 0 0 = 0 := by
    rw [← zero_smul ℝ (0:Datum 3),Box.meanCoarseBil_smul_left,zero_mul]
  have h0 : ((fun j : Axis => (0:Axis → ℝ) j/Real.sqrt (a j)),(0:Axis→ℝ)) = (0:Datum 3) := by
    ext <;> simp
  rw [h0,hz]
  simp [Pi.single_apply]

theorem gradientEntry_lower {b : Axis → ℝ} (ha : ∀ i, 0 < a i)
    (hc : (dyadicBox l).CanonicalMean (dyadicBox_pos l) hν m b) (i : Axis) :
    b i/a i ≤ gradientEntry l hν m a i := by
  apply div_le_div_of_nonneg_right _ (ha i).le
  simpa [Pi.single_apply] using hc.2 (Pi.single i 1)

theorem gradientEntry_change (b : Axis → ℝ) (ha : ∀ i, 0 < a i) (i : Axis) :
    gradientEntry l hν m b i = a i/b i * gradientEntry l hν m a i := by
  unfold gradientEntry
  have ha' := (ha i).ne'
  rw [div_mul_div_comm,mul_comm (a i),mul_div_mul_right _ _ ha']

theorem defect_eq_sum_gradientEntry (ha : ∀ i, 0 < a i) :
    (dyadicBox l).meanGradientDefect (dyadicBox_pos l) hν m a =
      ∑ i, (gradientEntry l hν m a i - 1) := by
  unfold Box.meanGradientDefect
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.sub_apply,Matrix.mul_diagonal,
    Matrix.diagonal_mul,Matrix.of_apply,Matrix.one_apply_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_right_comm,← sq,inv_pow,Real.sq_sqrt (ha i).le]
  unfold gradientEntry
  ring


theorem adjointSum_eq_sum_energy :
    adjointSum l hν m a = ∑ i : Axis,
      (dyadicEnergy l hν m a (Sum.elim (Pi.single i 1) (Pi.single i 1)) - 2) := by
  unfold adjointSum
  apply Finset.sum_congr rfl
  intro i _
  let p := (Pi.single i 1 : Axis → ℝ)
  let x := Sum.elim p p
  have hdot : x ⬝ᵥ x = 2 := by
    simp [x,p,dotProduct,Fintype.sum_sum_type,Pi.single_apply]
    norm_num
  have hint : Integrable (fun ω => x ⬝ᵥ ((dyadicBox l).normalizedCoarseMatrix
      (dyadicBox_pos l) hν (multiplierPlaquette m ω) a *ᵥ x)) (environmentLaw dfix) := by
    simp_rw [Box.dot_normalizedCoarseMatrix_eq_coarseForm]
    exact (dyadicBox l).integrable_coarseForm (fun _ _ => hν.le)
      (measurable_multiplierPlaquette m) (memLp_multiplierPlaquette m)
      (datumEquiv 3 (Box.normalizationWeight a*x))
  unfold Box.expectedAdjointEnergy dyadicEnergy
  simp_rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub]
  rw [integral_sub hint (integrable_const _),integral_const,probReal_univ,one_smul,hdot]

theorem adjointSum_eq_trace {b : Axis → ℝ} (ha : ∀ i, 0 < a i)
    (hc : (dyadicBox l).CanonicalMean (dyadicBox_pos l) hν m b) :
    adjointSum l hν m a = ∑ i, (gradientEntry l hν m a i + a i/b i - 2) := by
  rw [adjointSum_eq_sum_energy]
  apply Finset.sum_congr rfl
  intro i _
  rw [dyadicEnergy_single l hν m a ha hc]
  simp [Pi.single_apply]

theorem adjointSum_eq_defect (ha : ∀ i, 0 < a i)
    (hc : (dyadicBox l).CanonicalMean (dyadicBox_pos l) hν m a) :
    adjointSum l hν m a = (dyadicBox l).meanGradientDefect (dyadicBox_pos l) hν m a := by
  rw [adjointSum_eq_trace l hν m a ha hc,defect_eq_sum_gradientEntry l hν m a ha]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_self (ha i).ne']
  ring

/-- Exact trace correction when the Fourier parameter stays fixed. -/
theorem defect_change_normalization {b : Axis → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hc : (dyadicBox l).CanonicalMean (dyadicBox_pos l) hν m b) :
    (dyadicBox l).meanGradientDefect (dyadicBox_pos l) hν m b =
      adjointSum l hν m a + ∑ i, (a i/b i-1)*(gradientEntry l hν m a i-1) := by
  rw [defect_eq_sum_gradientEntry l hν m b hb,adjointSum_eq_trace l hν m a ha hc,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [gradientEntry_change l hν m a b ha]
  ring

end OrientedLines
