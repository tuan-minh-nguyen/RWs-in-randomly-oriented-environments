module

public import OrientedLines.Model.StationaryField
public import OrientedLines.Model.SymmetricPart
public import OrientedLines.Discrete.TrialMoments
import OrientedLines.Model.WalkMean
public import OrientedLines.Analysis.FourierEnergy
import OrientedLines.Analysis.UnionBound

/-!
# The stream coefficients of §2.4

The display `(fourier)` builds the plaquette coefficients of a cell from the multiplier
fields of §2.4,

`κ_{R,kl} = 2 (U_{l,k} - U_{k,l})`,

where `U_{i,j}` is a field of the oriented axis `i` and the direction `j ≠ i`. A free axis
carries no lines, so it has no fields of its own: in a free column only the transposed entry
survives.

The fields are elements of `L²(ℙ)`, while a cell needs a plaquette field of real numbers at
each site, so the coefficients here are built from real pointwise representatives. The
multipliers themselves are left as data, subject only to the identity `∇_i^* U_{i,j} = 0`
that `fieldGradStar_self_multiplierField` proves for them; this keeps the construction free
of any particular choice of cutoff.

## Main results

* `OrientedLines.streamEntry'`: a real representative of `U_{a,b}`, and `0` when there is no
  such field.
* `OrientedLines.streamCoeff`: the coefficients `κ_{kl} = 2(U_{l,k} - U_{k,l})`.
* `OrientedLines.ae_coarseForm_pure_flux_eq_free`: **the free-direction identity of
  Proposition 2.2**, `σ_{R,*}^{-1}(U) e_j = ν^{-1} e_j`, for a pure flux datum supported in
  the free directions.
-/

@[expose] public section

namespace OrientedLines

open Discrete MeasureTheory
open scoped ENNReal NNReal

variable {dfix : ℕ}

/-- the adjoint derivative is linear in the function. -/
theorem adjGradient_const_mul (i : Axis) (c : ℝ) (f : Environment dfix → ℝ)
    (ω : Environment dfix) :
    adjGradient i (fun ω => c * f ω) ω = c * adjGradient i f ω := by
  show c * f (translate (-unitVec i) ω) - c * f ω
    = c * (f (translate (-unitVec i) ω) - f ω)
  ring

variable (U' : ∀ i : OrientedAxis dfix, {l : Axis // l ≠ i.1} → Lp ℂ 2 (environmentLaw dfix))

/-- **a real representative of the field `U_{a,b}`** of §2.4, and `0` when `a` is a free axis
or `b = a`, where there is no such field. -/
noncomputable def streamEntry' (a b : Axis) (ω : Environment dfix) : ℝ :=
  if h : (a : ℕ) < dfix then
    if hb : b ≠ a then ((U' ⟨a, h⟩ ⟨b, hb⟩ : Environment dfix → ℂ) ω).re else 0
  else 0

/-- **the stream coefficients** `κ_{kl} = 2(U_{l,k} - U_{k,l})` of `(fourier)`. -/
noncomputable def streamCoeff (k l : Axis) (ω : Environment dfix) : ℝ :=
  2 * (streamEntry' U' l k ω - streamEntry' U' k l ω)

/-- a free axis carries no lines, so it has no fields of its own. -/
theorem streamEntry'_of_free {a : Axis} (ha : ¬((a : ℕ) < dfix)) (b : Axis) :
    streamEntry' U' a b = fun _ => 0 := by
  funext ω
  rw [streamEntry', dif_neg ha]

/-- **an entry is killed by the adjoint derivative in its own axis**: the identity
`∇_i^* U_{i,j} = 0` of `(rep)`, transported to a pointwise representative. -/
theorem ae_adjGradient_streamEntry'
    (hU : ∀ (i : OrientedAxis dfix) (j : {l : Axis // l ≠ i.1}), fieldGradStar i.1 (U' i j) = 0)
    (a b : Axis) :
    ∀ᵐ ω ∂(environmentLaw dfix), adjGradient a (streamEntry' U' a b) ω = 0 := by
  by_cases h : (a : ℕ) < dfix
  · by_cases hb : b ≠ a
    · have hfun : streamEntry' U' a b
          = fun ω => ((U' ⟨a, h⟩ ⟨b, hb⟩ : Environment dfix → ℂ) ω).re := by
        funext ω
        rw [streamEntry', dif_pos h, dif_pos hb]
      rw [hfun]
      have := ae_adjGradient_re_eq_zero (i := a) (f := U' ⟨a, h⟩ ⟨b, hb⟩) (by
        have := hU ⟨a, h⟩ ⟨b, hb⟩
        simpa using this)
      exact this
    · have hfun : streamEntry' U' a b = fun _ => (0 : ℝ) := by
        funext ω
        rw [streamEntry', dif_pos h, dif_neg hb]
      rw [hfun]
      exact Filter.Eventually.of_forall fun ω => by simp [adjGradient]
  · rw [streamEntry'_of_free U' h b]
    exact Filter.Eventually.of_forall fun ω => by simp [adjGradient]

/-- **the free-direction identity of Proposition 2.2**: for a pure flux datum supported in
the free directions, the coarse-grained form of a cell whose plaquette field is built from the
stream coefficients of `(fourier)` is `⟨q, σ^{-1} q⟩_U`, for almost every environment. This is
`σ_{R,*}^{-1}(U) e_j = ν^{-1} e_j`. -/
theorem ae_coarseForm_pure_flux_eq_free (U : Box 3) {σ : Site 3 → Fin 3 → ℝ}
    (hσpos : ∀ x i, 0 < σ x i) {s : Fin 3 → ℝ} (hσ : ∀ x i, σ x i = s i)
    (hU : ∀ (i : OrientedAxis dfix) (j : {l : Axis // l ≠ i.1}), fieldGradStar i.1 (U' i j) = 0)
    {q : Fin 3 → ℝ} (hq : ∀ l : Axis, (l : ℕ) < dfix → q l = 0) :
    ∀ᵐ ω ∂(environmentLaw dfix),
      U.coarseForm σ (stationaryPlaquette (streamCoeff U') ω) 0 q
        = U.edgeInner (constField q) (Box.mulHom (fun x i => (σ x i)⁻¹) (constField q)) := by
  refine ae_coarseForm_pure_flux_eq_of_stationary U hσpos hσ q (fun i l => ?_) (fun i k => ?_)
  · by_cases hl : (l : ℕ) < dfix
    · exact Filter.Eventually.of_forall fun ω => by rw [hq l hl]; ring
    · filter_upwards [ae_adjGradient_streamEntry' U' hU i l] with ω hω
      have hfun : streamCoeff U' i l = fun ω => (-2) * streamEntry' U' i l ω := by
        funext ω
        rw [streamCoeff, streamEntry'_of_free U' hl i]
        ring
      rw [hfun, adjGradient_const_mul, hω]
      ring
  · by_cases hk : (k : ℕ) < dfix
    · exact Filter.Eventually.of_forall fun ω => by rw [hq k hk]; ring
    · filter_upwards [ae_adjGradient_streamEntry' U' hU i k] with ω hω
      have hfun : streamCoeff U' k i = fun ω => 2 * streamEntry' U' i k ω := by
        funext ω
        rw [streamCoeff, streamEntry'_of_free U' hk i]
        ring
      rw [hfun, adjGradient_const_mul, hω]
      ring


/-! ### Curl and the relaxed potentials for the concrete Fourier stream -/

section CutoffStream

open OrientedLines.Analysis

variable {T : ℝ} [Fact (0 < T)]

private theorem ae_adjGradient_re_fieldGradStar (j : Axis)
    (f : Lp ℂ 2 (environmentLaw dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix, adjGradient j (fun ω => (f ω).re) ω =
      (fieldGradStar j f ω).re := by
  have h := Lp.coeFn_sub (translateLpC (-unitVec j) f) f
  filter_upwards [h, coeFn_translateLpC (-unitVec j) f] with ω h₁ h₂
  change (f (translate (-unitVec j) ω)).re - (f ω).re =
    ((translateLpC (-unitVec j) f - f) ω).re
  rw [h₁, Pi.sub_apply, Complex.sub_re, h₂, Function.comp_apply]

private theorem ae_sum_lp {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℂ 2 (environmentLaw dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix, (∑ j ∈ s, f j) ω = ∑ j ∈ s, f j ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (f j) (∑ k ∈ s, f k), ih] with ω h h'
    rw [h, Pi.add_apply,h', Finset.sum_insert hj]

private theorem ae_sum_adjGradient_cutoff (i : OrientedAxis dfix)
    (σ : {l : Axis // l ≠ i.1} → ℝ) (K : Cutoff σ T) :
    ∀ᵐ ω ∂environmentLaw dfix,
      (∑ j : {l : Axis // l ≠ i.1},
        adjGradient j.1 (fun ω => (multiplierField i (cutLp K j) ω).re) ω) =
      -((lineDrift i - lowFreqDrift i K) ω).re := by
  have h := ae_all_iff.2 fun j : {l : Axis // l ≠ i.1} =>
    ae_adjGradient_re_fieldGradStar j.1 (multiplierField i (cutLp K j))
  have hs := ae_sum_lp Finset.univ
    (fun j : {l : Axis // l ≠ i.1} => fieldGradStar j.1 (multiplierField i (cutLp K j)))
  rw [sum_fieldGradStar_cutLp_sub σ K] at hs
  filter_upwards [h,hs,Lp.coeFn_neg (lineDrift i - lowFreqDrift i K)] with ω hω hsω hnω
  simp only [hω, ← Complex.re_sum, ← hsω, hnω, Pi.neg_apply, Complex.neg_re]

/-- Half of the fine drift in the generator representation for the truncated stream. -/
noncomputable def cutoffFineDrift (σ : ∀ i : OrientedAxis dfix, {l : Axis // l ≠ i.1} → ℝ)
    (K : ∀ i, Cutoff (σ i) T) (a : Axis) (ω : Environment dfix) : ℝ :=
  if h : (a : ℕ) < dfix then
    ((lineDrift ⟨a,h⟩ - lowFreqDrift ⟨a,h⟩ (K ⟨a,h⟩)) ω).re / 2
  else 0

variable (σ : ∀ i : OrientedAxis dfix, {l : Axis // l ≠ i.1} → ℝ)
variable (K : ∀ i, Cutoff (σ i) T)

private theorem ae_cutoffFineDrift_adjGradient (a : Axis) :
    ∀ᵐ ω ∂environmentLaw dfix, adjGradient a (cutoffFineDrift σ K a) ω = 0 := by
  by_cases h : (a : ℕ) < dfix
  · let i : OrientedAxis dfix := ⟨a,h⟩
    have he : fieldGradStar a (lineDrift i - lowFreqDrift i (K i)) = 0 := by
      change fieldGradStar i.1 _ = _
      rw [fieldGradStar_sub, lineDrift, ← multiplierField_torusCharLp_zero (T := T) (i := i),
        lowFreqDrift, fieldGradStar_self_multiplierField, fieldGradStar_self_multiplierField, sub_self]
    filter_upwards [ae_adjGradient_re_eq_zero he] with ω hω
    simp only [adjGradient,cutoffFineDrift,dif_pos h] at hω ⊢
    linarith only [hω]
  · exact Filter.Eventually.of_forall fun ω => by simp [adjGradient,cutoffFineDrift,h]

private theorem ae_cutoff_stream_row (a : Axis) :
    ∀ᵐ ω ∂environmentLaw dfix,
      (∑ j : Axis, adjGradient j
        (streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) a j) ω)
        = -2 * cutoffFineDrift σ K a ω := by
  classical
  by_cases h : (a : ℕ) < dfix
  · let i : OrientedAxis dfix := ⟨a,h⟩
    filter_upwards [ae_sum_adjGradient_cutoff i (σ i) (K i)] with ω hω
    let f : Axis → ℝ := fun j => adjGradient j
      (streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) a j) ω
    have hfa : f a = 0 := by simp [f,adjGradient,streamEntry',h]
    have hs : ∑ j, f j = ∑ j : {l : Axis // l ≠ a}, f j.1 := by
      calc
        _ = ∑ j ∈ Finset.univ.filter (fun j : Axis => j ≠ a), f j := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j ≠ a
          · rw [if_pos hj]
          · rw [if_neg hj,not_ne_iff.mp hj,hfa]
        _ = _ := Finset.sum_subtype _ (by simp) _
    have ht (j : {l : Axis // l ≠ a}) :
        f j.1 = adjGradient j.1
          (fun η => (multiplierField i (cutLp (K i) j) η).re) ω := by
      simp [f,adjGradient,streamEntry',h,j.2,i]
    change ∑ j, f j = _
    rw [hs,Finset.sum_congr rfl (fun j _ => ht j), hω]
    simp only [cutoffFineDrift,dif_pos h]
    ring
  · exact Filter.Eventually.of_forall fun ω => by simp [streamEntry'_of_free _ h,adjGradient,cutoffFineDrift,h]

/-- The concrete Fourier stream has the curl and invariance properties needed
for the finite-cell generator, simultaneously at every lattice vertex. -/
theorem ae_cutoff_stream_curl :
    ∀ᵐ ω ∂environmentLaw dfix,
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
      let v := fun x i => cutoffFineDrift σ K i (translate x ω)
      (∀ x i j, κ x i j = -κ x j i) ∧
      (∀ x i, v (x + unit i) i = v x i) ∧
      (∀ x i, (∑ j, (κ x i j - κ (x - unit j) i j)) = -4 * v x i) := by
  let U' := fun (i : OrientedAxis dfix) (j : {l : Axis // l ≠ i.1}) =>
    multiplierField i (cutLp (K i) j)
  have hself : ∀ i j, fieldGradStar i.1 (U' i j) = 0 :=
    fun _ _ => fieldGradStar_self_multiplierField _
  have hcol := ae_all_iff.2 fun i : Axis => ae_all_iff.2 fun j : Axis =>
    ae_adjGradient_streamEntry' U' hself j i
  have hrow := ae_all_iff.2 fun i : Axis => ae_cutoff_stream_row σ K i
  have hc : ∀ᵐ ω ∂environmentLaw dfix, ∀ i : Axis,
      (∑ j, adjGradient j (streamCoeff U' i j) ω) = 4 * cutoffFineDrift σ K i ω := by
    filter_upwards [hcol,hrow] with ω hcol hrow i
    have ht (j : Axis) : adjGradient j (streamCoeff U' i j) ω =
        2 * (adjGradient j (streamEntry' U' j i) ω -
          adjGradient j (streamEntry' U' i j) ω) := by
      unfold adjGradient streamCoeff
      ring
    rw [Finset.sum_congr rfl (fun j _ => ht j),← Finset.mul_sum,Finset.sum_sub_distrib,
      Finset.sum_congr rfl (fun j _ => hcol i j),Finset.sum_const_zero]
    change 2 * (0 - ∑ j, adjGradient j (streamEntry'
      (fun i j => multiplierField i (cutLp (K i) j)) i j) ω) = _
    rw [hrow i]
    ring
  have hcx := ae_all_iff.2 fun x : Site 3 =>
    (measurePreserving_translate (dfix := dfix) x).quasiMeasurePreserving.ae hc
  have hv := ae_all_iff.2 fun i : Axis =>
    ae_forall_stationaryField_sub_unit_of_adjGradient (ae_cutoffFineDrift_adjGradient σ K i)
  filter_upwards [hcx,hv] with ω hcx hv
  dsimp only
  refine ⟨fun x i j => ?_, fun x i => ?_, fun x i => ?_⟩
  · unfold stationaryPlaquette streamCoeff
    ring
  · have h := hv i (x + unit i)
    rw [add_sub_cancel_right] at h
    exact h.symm
  · have hsum :
      (∑ j, (stationaryPlaquette (streamCoeff U') ω x i j -
        stationaryPlaquette (streamCoeff U') ω (x - unit j) i j)) =
        -(∑ j, adjGradient j (streamCoeff U' i j) (translate x ω)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [adjGradient,translate_neg_unitVec]
      unfold stationaryPlaquette
      ring
    change (∑ j, (stationaryPlaquette (streamCoeff U') ω x i j -
        stationaryPlaquette (streamCoeff U') ω (x - unit j) i j)) = _
    rw [hsum,hcx x i]
    ring

/-- The rate drift is half of the high-frequency part of the original line drift. -/
theorem ae_cutoffFineDrift_eq :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ (x : Site 3) (i : OrientedAxis dfix),
      cutoffFineDrift σ K i.1 (translate x ω) =
        ((drift ω x i.1 : ℝ) - realPartLp (lowFreqDrift i (K i)) (translate x ω)) / 2 := by
  have h : ∀ i : OrientedAxis dfix, ∀ᵐ ω ∂environmentLaw dfix,
      cutoffFineDrift σ K i.1 ω =
        ((drift ω 0 i.1 : ℝ) - realPartLp (lowFreqDrift i (K i)) ω) / 2 := by
    intro i
    filter_upwards [Lp.coeFn_sub (lineDrift i) (lowFreqDrift i (K i)),
      coeFn_realPartLp (lineDrift i), coeFn_realPartLp (lowFreqDrift i (K i)),
      ae_realPartLp_lineDrift i] with ω h₁ h₂ h₃ h₄
    simp only [cutoffFineDrift,dif_pos i.2]
    change ((lineDrift i - lowFreqDrift i (K i)) ω).re / 2 = _
    rw [h₁,Pi.sub_apply,Complex.sub_re,← h₂,← h₃,h₄]
  have h' := ae_all_iff.2 fun x : Site 3 =>
    (measurePreserving_translate (dfix := dfix) x).quasiMeasurePreserving.ae (ae_all_iff.2 h)
  filter_upwards [h'] with ω h' x i
  simpa using h' x i

/-- The concrete Fourier coefficients satisfy the pointwise relaxed potential
bounds on the bounded-drift event in Lemma 4.3. -/
theorem ae_cutoff_relaxed_potential_bounds (U : Box 3) (hU : 0 < U.volume)
    {ν : ℝ} (hν : 0 < ν) :
    ∀ᵐ ω ∂environmentLaw dfix,
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
      (∀ x ∈ U.interior, ∀ i, |cutoffFineDrift σ K i (translate x ω)| < ν / 2) →
      ∀ (p : Axis → ℝ) (z : EdgePair 3), U.IsInteriorRelaxed p z →
      (∀ z', U.IsInteriorRelaxed p z' →
        U.energy (fun _ _ => ν) κ z ≤ U.energy (fun _ _ => ν) κ z') →
      ∃ u ∈ U.zeroBoundary, ∃ ψ ∈ U.zeroBoundary,
        z.1 = constField p + grad u ∧ grad ψ = ν⁻¹ • U.residualHom κ z ∧
        ∀ x ∈ U.vertices,
          |u x| ≤ 2 * (∑ j : Axis, (if (j : ℕ) < dfix then |p j| else 0) * (U.size j : ℝ)) ∧
          |ψ x| ≤ ∑ j : Axis, (if (j : ℕ) < dfix then |p j| else 0) * (U.size j : ℝ) := by
  filter_upwards [ae_cutoff_stream_curl σ K] with ω h
  dsimp only
  intro hbound p z hz hmin
  let p₀ : Axis → ℝ := fun j => if (j : ℕ) < dfix then 0 else p j
  have hfree : ∀ x ∈ U.interior, ∀ j,
      cutoffFineDrift σ K j (translate x ω) * p₀ j = 0 := by
    intro x hx j
    by_cases hj : (j : ℕ) < dfix
    · simp [p₀,hj]
    · rw [cutoffFineDrift,dif_neg hj,zero_mul]
  have hb := U.interior_relaxed_potential_bounds 0 hU hν _ h.1 _ h.2.1 h.2.2 hbound p₀ hfree hz hmin
  have he : (∑ j, |p j - p₀ j| * (U.size j : ℝ)) =
      ∑ j : Axis, (if (j : ℕ) < dfix then |p j| else 0) * (U.size j : ℝ) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (j : ℕ) < dfix <;> simp [p₀,hj]
  rw [he] at hb
  exact hb

end CutoffStream

/-! ### Probability of the complementary event in Lemma 4.3 -/

section CutoffEvent

open OrientedLines.Analysis ProbabilityTheory

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem lowFreqDrift_tail_disk_threshold (i : OrientedAxis dfix)
    {σ : {j : Axis // j ≠ i.1} → ℝ} (hσ : ∀ j, 0 < σ j)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    let K := ballComplCutoff (T := 2 * Real.pi) hσ (Real.sqrt_pos.2 ha)
    (environmentLaw dfix).real {ω | t < |realPartLp (lowFreqDrift i K) ω|} ≤
      2 * Real.exp (-2 * Real.pi * t^2 / a) := by
  let K := ballComplCutoff (T := 2 * Real.pi) hσ (Real.sqrt_pos.2 ha)
  let X := realPartLp (lowFreqDrift i K)
  have hJ : Fintype.card {j : Axis // j ≠ i.1} = 2 := by
    change Fintype.card {j : Axis // ¬ j = i.1} = 2
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    decide
  have hK : ∀ θ, -θ ∈ K.set ↔ θ ∈ K.set := ballComplCutoff_neg_mem _ _
  have hmass : (torusMeasure {j : Axis // j ≠ i.1} (2 * Real.pi)).real K.setᶜ =
      a / (4 * Real.pi) := by
    have h := cutoff_compl_measure_real hJ ha ha1
    simpa only [ballComplCutoff_set,K] using h
  have hnorm : ‖X‖ ^ 2 = a / (4 * Real.pi) := by
    change ‖realPartLp (lowFreqDrift i K)‖ ^ 2 = _
    rw [norm_sq_realLowFreqDrift K hK,hmass]
  have hmgf : HasSubgaussianMGF X (‖X‖₊ ^ 2) (environmentLaw dfix) :=
    hasSubgaussianMGF_realPartLp_multiplierField _
  have hp := hmgf.measure_ge_le (ε := t) ht
  have hm := hmgf.neg.measure_ge_le (ε := t) ht
  have he : -t ^ 2 / (2 * (a / (4 * Real.pi))) = -2 * Real.pi * t^2 / a := by
    field_simp
    ring
  simp only [NNReal.coe_pow,coe_nnnorm,hnorm,he] at hp hm
  exact measureReal_abs_gt_le
    ((measureReal_mono (fun ω (h : t < X ω) => h.le)).trans hp)
    ((measureReal_mono (fun ω (h : t < -X ω) => h.le)).trans hm)

theorem lowFreqDrift_tail_disk (i : OrientedAxis dfix)
    {σ : {j : Axis // j ≠ i.1} → ℝ} (hσ : ∀ j, 0 < σ j)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    let K := ballComplCutoff (T := 2 * Real.pi) hσ (Real.sqrt_pos.2 ha)
    (environmentLaw dfix).real {ω | 1 < |realPartLp (lowFreqDrift i K) ω|} ≤
      2 * Real.exp (-2 * Real.pi / a) := by
  simpa using lowFreqDrift_tail_disk_threshold i hσ ha ha1 1 zero_le_one

theorem cutoffFineDrift_bad_event_threshold (U : Box 3)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (hσ : ∀ i j, 0 < σ i j) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (t : ℝ) (ht₀ : 0 ≤ t) :
    let K := fun i => ballComplCutoff (T := 2 * Real.pi) (hσ i) (Real.sqrt_pos.2 ha)
    (environmentLaw dfix).real {ω | ∃ x ∈ U.interior, ∃ j : Axis,
      1 / 2 + t / 2 < |cutoffFineDrift σ K j (translate x ω)|} ≤
      (U.interior.card : ℝ) * Fintype.card (OrientedAxis dfix) *
        (2 * Real.exp (-2 * Real.pi * t^2 / a)) := by
  classical
  let K := fun i => ballComplCutoff (T := 2 * Real.pi) (hσ i) (Real.sqrt_pos.2 ha)
  let S := U.interior.product (Finset.univ : Finset (OrientedAxis dfix))
  let A : Site 3 × OrientedAxis dfix → Set (Environment dfix) :=
    fun q => {ω | t < |realPartLp (lowFreqDrift q.2 (K q.2)) (translate q.1 ω)|}
  have htail (q : Site 3 × OrientedAxis dfix) :
      (environmentLaw dfix).real (A q) ≤ 2 * Real.exp (-2 * Real.pi * t^2 / a) := by
    let X := realPartLp (lowFreqDrift q.2 (K q.2))
    let E : Set (Environment dfix) := {ω | t < |X ω|}
    have hE : NullMeasurableSet E (environmentLaw dfix) :=
      nullMeasurableSet_lt aemeasurable_const (Lp.aestronglyMeasurable X).aemeasurable.abs
    change (environmentLaw dfix).real (translate q.1 ⁻¹' E) ≤ _
    rw [(measurePreserving_translate q.1).measureReal_preimage hE]
    exact lowFreqDrift_tail_disk_threshold q.2 (hσ q.2) ha ha1 t ht₀
  have hsub : ∀ᵐ ω ∂environmentLaw dfix,
      (∃ x ∈ U.interior, ∃ j : Axis, 1 / 2 + t / 2 < |cutoffFineDrift σ K j (translate x ω)|) →
        ω ∈ ⋃ q ∈ S, A q := by
    filter_upwards [ae_cutoffFineDrift_eq σ K] with ω hω
    rintro ⟨x,hx,j,hj⟩
    by_cases hi : (j : ℕ) < dfix
    · let i : OrientedAxis dfix := ⟨j,hi⟩
      have heq := hω x i
      change cutoffFineDrift σ K j (translate x ω) = _ at heq
      have hd := abs_drift_le ω x j
      rw [heq,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hj
      have ht : |(drift ω x i.1 : ℝ) - realPartLp (lowFreqDrift i (K i)) (translate x ω)| ≤
          |(drift ω x j : ℝ)| + |realPartLp (lowFreqDrift i (K i)) (translate x ω)| := by
        simpa only [sub_eq_add_neg,abs_neg] using
          abs_add_le (drift ω x j : ℝ) (-realPartLp (lowFreqDrift i (K i)) (translate x ω))
      have hh : t < |realPartLp (lowFreqDrift i (K i)) (translate x ω)| := by
        linarith only [hj, hd, ht]
      exact Set.mem_iUnion₂.mpr ⟨(x,i),Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩,hh⟩
    · simp [cutoffFineDrift,hi] at hj
      linarith only [hj,ht₀]
  change (environmentLaw dfix).real {ω | ∃ x ∈ U.interior, ∃ j : Axis,
    1 / 2 + t / 2 < |cutoffFineDrift σ K j (translate x ω)|} ≤ _
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
  have h := measureReal_biUnion_le_card_mul (μ := environmentLaw dfix) S A (fun q _ => htail q)
  have hcard : S.card = U.interior.card * Fintype.card (OrientedAxis dfix) := by
    exact Finset.card_product _ _
  rw [hcard, Nat.cast_mul] at h
  exact h

theorem cutoffFineDrift_bad_event (U : Box 3)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (hσ : ∀ i j, 0 < σ i j) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    let K := fun i => ballComplCutoff (T := 2 * Real.pi) (hσ i) (Real.sqrt_pos.2 ha)
    (environmentLaw dfix).real {ω | ∃ x ∈ U.interior, ∃ j : Axis,
      1 < |cutoffFineDrift σ K j (translate x ω)|} ≤
      (U.interior.card : ℝ) * Fintype.card (OrientedAxis dfix) *
        (2 * Real.exp (-2 * Real.pi / a)) := by
  simpa only [show (1:ℝ)/2+1/2=1 by norm_num,one_pow,mul_one] using cutoffFineDrift_bad_event_threshold U σ hσ ha ha1 1 zero_le_one

end CutoffEvent

end OrientedLines

/-! ### Moments of the minimizing potentials -/

namespace OrientedLines

open Discrete Analysis ProbabilityTheory MeasureTheory
open scoped ENNReal NNReal

variable {dfix : ℕ}
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
variable (σ : ∀ i : OrientedAxis dfix, {l : Axis // l ≠ i.1} → ℝ)
variable (K : ∀ i, Cutoff (σ i) (2 * Real.pi))

theorem measurable_streamEntry_cutoff (a b : Axis) :
    Measurable (streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) a b) := by
  by_cases ha : (a : ℕ) < dfix
  · by_cases hb : b ≠ a
    · have he : streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) a b =
          fun ω => (multiplierField ⟨a,ha⟩ (cutLp (K ⟨a,ha⟩) ⟨b,hb⟩) ω).re := by
        funext ω
        rw [streamEntry',dif_pos ha,dif_pos hb]
      rw [he]
      exact Complex.measurable_re.comp (Lp.stronglyMeasurable _).measurable
    · have he : streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) a b =
          fun _ => (0 : ℝ) := by
        funext ω
        rw [streamEntry',dif_pos ha,dif_neg hb]
      rw [he]
      exact measurable_const
  · rw [streamEntry'_of_free _ ha]
    exact measurable_const

theorem memLp_streamEntry_cutoff_all (r : ℝ≥0) (a b : Axis) :
    MemLp (streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) a b) r (environmentLaw dfix) := by
  by_cases ha : (a : ℕ) < dfix
  · by_cases hb : b ≠ a
    · let f := multiplierField ⟨a,ha⟩ (cutLp (K ⟨a,ha⟩) ⟨b,hb⟩)
      have h : MemLp (realPartLp f) r (environmentLaw dfix) :=
        (hasSubgaussianMGF_realPartLp_multiplierField _).memLp r
      have he : streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) a b =
          fun ω => (f ω).re := by
        funext ω
        rw [streamEntry',dif_pos ha,dif_pos hb]
      rw [he]
      exact h.ae_eq (coeFn_realPartLp f)
    · have he : streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) a b =
          fun _ => (0 : ℝ) := by
        funext ω
        rw [streamEntry',dif_pos ha,dif_neg hb]
      rw [he]
      exact memLp_const _
  · rw [streamEntry'_of_free _ ha]
    exact memLp_const _

theorem memLp_streamEntry_cutoff (a b : Axis) :
    MemLp (streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) a b) 4 (environmentLaw dfix) :=
  memLp_streamEntry_cutoff_all σ K 4 a b

theorem measurable_cutoff_plaquette (x : Site 3) (k l : Axis) :
    Measurable fun ω => stationaryPlaquette
      (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω x k l :=
  (measurable_const.mul ((measurable_streamEntry_cutoff σ K l k).sub
    (measurable_streamEntry_cutoff σ K k l))).comp (measurable_translate x)

theorem memLp_cutoff_plaquette_all (r : ℝ≥0) (x : Site 3) (k l : Axis) :
    MemLp (fun ω => stationaryPlaquette
      (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω x k l) r (environmentLaw dfix) :=
  (((memLp_streamEntry_cutoff_all σ K r l k).sub
    (memLp_streamEntry_cutoff_all σ K r k l)).const_mul 2).comp_measurePreserving
      (measurePreserving_translate x)

theorem memLp_cutoff_plaquette (x : Site 3) (k l : Axis) :
    MemLp (fun ω => stationaryPlaquette
      (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω x k l) 4 (environmentLaw dfix) :=
  memLp_cutoff_plaquette_all σ K 4 x k l

theorem measurable_cutoffFineDrift (j : Axis) : Measurable (cutoffFineDrift σ K j) := by
  by_cases h : (j : ℕ) < dfix
  · have he : cutoffFineDrift σ K j = fun ω =>
        ((lineDrift ⟨j,h⟩ - lowFreqDrift ⟨j,h⟩ (K ⟨j,h⟩)) ω).re / 2 := by
      funext ω
      rw [cutoffFineDrift,dif_pos h]
    rw [he]
    exact (Complex.measurable_re.comp (Lp.stronglyMeasurable _).measurable).div_const 2
  · have he : cutoffFineDrift σ K j = fun _ => (0 : ℝ) := by
      funext ω
      rw [cutoffFineDrift,dif_neg h]
    rw [he]
    exact measurable_const

theorem measurableSet_cutoff_bad (U : Box 3) :
    MeasurableSet {ω | ∃ x ∈ U.interior, ∃ j : Axis, 1 < |cutoffFineDrift σ K j (translate x ω)|} := by
  have he : {ω | ∃ x ∈ U.interior, ∃ j : Axis, 1 < |cutoffFineDrift σ K j (translate x ω)|} =
      ⋃ x ∈ U.interior, ⋃ j : Axis, {ω | 1 < |cutoffFineDrift σ K j (translate x ω)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨x,hx,j,hj⟩; exact ⟨x,hx,j,hj⟩
    · rintro ⟨x,hx,j,hj⟩; exact ⟨x,hx,j,hj⟩
  rw [he]
  exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun j => measurableSet_lt measurable_const
      ((measurable_cutoffFineDrift σ K j).comp (measurable_translate x)).abs



/-- The expectation comparison for the actual cutoff environment in Lemma 4.3. -/
theorem integral_cutoff_pair_potential_le (U : Box 3)
    (i : Axis) (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {ν : ℝ} (hν : 3 ≤ ν) (p q : Axis → ℝ) :
    let bad := {ω | ∃ x ∈ U.interior, ∃ j : Axis,
      1 < |cutoffFineDrift σ K j (translate x ω)|}
    let κ := fun ω => stationaryPlaquette
      (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
    let hσ : ∀ (x : Site 3) (i : Axis), 0 < (fun _ _ => ν) x i := fun _ _ => by linarith
    let E := fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p 0 +
      U.coarseForm (fun _ _ => ν) (κ ω) 0 q
    let X := fun ω => U.inner (U.minimisingPotential hU hσ (κ ω) (p,0))
        (U.minimisingPotential hU hσ (κ ω) (p,0)) +
      U.inner (U.minimisingPotential hU hσ (κ ω) (0,q))
        (U.minimisingPotential hU hσ (κ ω) (0,q))
    let L := (U.size i : ℝ) * (U.size i + 1)
    Integrable X (environmentLaw dfix) ∧ ν * (∫ ω, X ω ∂environmentLaw dfix) ≤
      10*L*((∫ ω, E ω ∂environmentLaw dfix) - 2*∑ j, p j*q j) +
      10*ν*(∑ j : Axis, (if (j : ℕ) < dfix then |p j| else 0) * (U.size j : ℝ))^2 +
      L*(Real.sqrt ((environmentLaw dfix).real bad) *
        Real.sqrt (∫ ω, (E ω)^2 ∂environmentLaw dfix)) := by
  dsimp only
  have hn : 0 < ν := by linarith
  let κ := fun ω => stationaryPlaquette
    (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
  have hm := measurable_cutoff_plaquette σ K
  have h4 := memLp_cutoff_plaquette σ K
  have hp := U.memLp_coarseForm_two (σ := fun _ _ => ν) (fun _ _ => hn.le) hm h4 (p,0)
  have hq := U.memLp_coarseForm_two (σ := fun _ _ => ν) (fun _ _ => hn.le) hm h4 (0,q)
  let bad := {ω | ∃ x ∈ U.interior, ∃ j : Axis,
    1 < |cutoffFineDrift σ K j (translate x ω)|}
  have hb : MeasurableSet bad := measurableSet_cutoff_bad σ K U
  refine U.integral_pair_potential_le i hsize hU hn hm p q bad hb _ (hp.add hq) ?_
  filter_upwards [ae_cutoff_relaxed_potential_bounds σ K U hU hn] with ω hω
  intro hw
  have hd : ∀ x ∈ U.interior, ∀ j, |cutoffFineDrift σ K j (translate x ω)| < ν/2 := by
    intro x hx j
    have h := fun hh : 1 < |cutoffFineDrift σ K j (translate x ω)| =>
      hw ⟨x,hx,j,hh⟩
    linarith only [le_of_not_gt h,hν]
  obtain ⟨z,hz,_⟩ := U.existsUnique_interiorRelaxed_min hU (fun _ _ => hn) (κ ω) p
  exact ⟨z,hz.1,hz.2,hω hd p z hz.1 hz.2⟩

end OrientedLines

namespace OrientedLines

open MeasureTheory Analysis Discrete
open scoped ENNReal NNReal

variable {dfix : ℕ}
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem norm_realPartLp_le (f : Lp ℂ 2 (environmentLaw dfix)) :
    ‖realPartLp f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coeFn_realPartLp f] with ω hω
  rw [hω, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

theorem integral_streamEntry_cutoff_pow_four_le
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    {s a : ℝ} (hσ : ∀ i j, 1 ≤ σ i j) (hs : ∀ i j, σ i j ≤ s)
    (hs0 : 0 ≤ s) (ha : 0 < a) (ha1 : a ≤ 1) (k l : Axis) :
    let K := fun i => ballComplCutoff (T := 2*Real.pi)
      (fun j => zero_lt_one.trans_le (hσ i j)) (Real.sqrt_pos.2 ha)
    ∫ ω, (streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) k l ω)^4
        ∂environmentLaw dfix ≤ 256 * (s * (Real.pi⁻¹ * Real.log (1/a) + Real.pi^2))^2 := by
  dsimp only
  let K := fun i => ballComplCutoff (T := 2*Real.pi)
      (fun j => zero_lt_one.trans_le (hσ i j)) (Real.sqrt_pos.2 ha)
  by_cases hk : (k : ℕ) < dfix
  · by_cases hl : l ≠ k
    · let i : OrientedAxis dfix := ⟨k,hk⟩
      let j : {j : Axis // j ≠ i.1} := ⟨l,hl⟩
      let f := multiplierField i (cutLp (K i) j)
      have hcard : Fintype.card {j : Axis // j ≠ i.1} = 2 := by
        change Fintype.card {j : Axis // ¬ j = i.1} = 2
        rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
        decide
      have hm := norm_sq_cutLp_le hcard (hσ i) (hs i) hs0 ha ha1 j
      have hn : ‖realPartLp f‖ ^ 2 ≤ s * (Real.pi⁻¹ * Real.log (1/a) + Real.pi^2) := by
        have h := norm_realPartLp_le f
        have h' : ‖realPartLp f‖ ^ 2 ≤ ‖f‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h _
        exact h'.trans (by simpa only [f, norm_multiplierField_eq] using hm)
      have heq : (fun ω => (streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) k l ω)^4) =ᵐ[environmentLaw dfix]
          fun ω => |realPartLp f ω| ^ (4 : ℕ) := by
        filter_upwards [coeFn_realPartLp f] with ω hω
        rw [streamEntry',dif_pos hk,dif_pos hl,hω, (by decide : Even 4).pow_abs]
      change ∫ ω, (streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) k l ω)^4 ∂environmentLaw dfix ≤ _
      rw [integral_congr_ae heq]
      have h := integral_abs_realPartLp_multiplierField_pow_le (i := i) (cutLp (K i) j) (by decide : (4:ℕ) ≠ 0)
      norm_num [Nat.factorial] at h
      refine h.trans ?_
      have hsq := pow_le_pow_left₀ (sq_nonneg ‖realPartLp f‖) hn 2
      have hexp : Real.exp (1/2 : ℝ) ≤ 3 := (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans (by norm_num)
      change 2 * Real.exp (1/2) * 24 * ‖realPartLp f‖ ^ 4 ≤ _
      calc
        _ ≤ 144 * (‖realPartLp f‖ ^ 2)^2 := by nlinarith only [mul_le_mul_of_nonneg_right hexp (pow_nonneg (norm_nonneg (realPartLp f)) 4)]
        _ ≤ 144 * (s * (Real.pi⁻¹ * Real.log (1/a) + Real.pi^2))^2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ ≤ _ := by nlinarith only [sq_nonneg (s * (Real.pi⁻¹ * Real.log (1/a) + Real.pi^2))]
    · change ∫ ω, (streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) k l ω)^4 ∂environmentLaw dfix ≤ _
      simp only [streamEntry',dif_pos hk,dif_neg hl,zero_pow (by decide : (4:ℕ) ≠ 0),integral_zero]
      positivity
  · change ∫ ω, (streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) k l ω)^4 ∂environmentLaw dfix ≤ _
    simp only [streamEntry',dif_neg hk,zero_pow (by decide : (4:ℕ) ≠ 0),integral_zero]
    positivity


/-- Every positive even moment of a cutoff stream coefficient is uniformly
bounded by its Fourier variance scale. -/
theorem lpNorm_streamEntry_cutoff_le
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    {s a : ℝ} (hσ : ∀ i j, 1 ≤ σ i j) (hs : ∀ i j, σ i j ≤ s)
    (hs0 : 0 ≤ s) (ha : 0 < a) (ha1 : a ≤ 1)
    (n : ℕ) (hn : n ≠ 0) (heven : Even n) (k l : Axis) :
    let K := fun i => ballComplCutoff (T := 2*Real.pi)
      (fun j => zero_lt_one.trans_le (hσ i j)) (Real.sqrt_pos.2 ha)
    lpNorm (streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) k l)
      (n:ℝ≥0∞) (environmentLaw dfix) ≤ 6*n*Real.sqrt (s*(Real.pi⁻¹*Real.log (1/a)+Real.pi^2)) := by
  dsimp only
  let K := fun i => ballComplCutoff (T := 2*Real.pi)
      (fun j => zero_lt_one.trans_le (hσ i j)) (Real.sqrt_pos.2 ha)
  let V := s*(Real.pi⁻¹*Real.log (1/a)+Real.pi^2)
  have hV : 0 ≤ V := mul_nonneg hs0 (by
    have hl : 0 ≤ Real.log (1/a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
    positivity)
  let F := streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) k l
  change lpNorm F (n:ℝ≥0∞) (environmentLaw dfix) ≤ 6*n*Real.sqrt V
  have hF : MemLp F (n:ℝ≥0∞) (environmentLaw dfix) := by
    simpa [F] using memLp_streamEntry_cutoff_all σ K (n:ℝ≥0) k l
  apply le_of_pow_le_pow_left₀ hn (by positivity)
  rw [lpNorm_pow_eq_integral_even hn heven hF.aestronglyMeasurable]
  by_cases hk : (k : ℕ) < dfix
  · by_cases hl : l ≠ k
    · let i : OrientedAxis dfix := ⟨k,hk⟩
      let j : {j : Axis // j ≠ i.1} := ⟨l,hl⟩
      let f := multiplierField i (cutLp (K i) j)
      have hcard : Fintype.card {j : Axis // j ≠ i.1} = 2 := by
        change Fintype.card {j : Axis // ¬ j = i.1} = 2
        rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
        decide
      have hm := norm_sq_cutLp_le hcard (hσ i) (hs i) hs0 ha ha1 j
      have hsq : ‖realPartLp f‖ ^ 2 ≤ V := by
        have h := norm_realPartLp_le f
        exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by simpa only [f,norm_multiplierField_eq,V] using hm)
      have hnorm : ‖realPartLp f‖ ≤ Real.sqrt V := by
        apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Real.sqrt_nonneg V)
        rwa [Real.sq_sqrt hV]
      have heq : (fun ω => (F ω)^n) =ᵐ[environmentLaw dfix]
          fun ω => |realPartLp f ω| ^ n := by
        filter_upwards [coeFn_realPartLp f] with ω hω
        dsimp only [F]
        rw [streamEntry',dif_pos hk,dif_pos hl,hω,heven.pow_abs]
      rw [integral_congr_ae heq]
      have h := integral_abs_realPartLp_multiplierField_pow_le (i := i) (cutLp (K i) j) hn
      have hexp : Real.exp (1/2 : ℝ) ≤ 3 :=
        (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans (by norm_num)
      have hfact : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
      have hsix : (6:ℝ) ≤ 6^n := by
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) (Nat.one_le_iff_ne_zero.mpr hn)
      refine h.trans ?_
      calc
        2 * Real.exp (1/2) * (n.factorial:ℝ) * ‖realPartLp f‖^n
          ≤ 6 * (n:ℝ)^n * (Real.sqrt V)^n := by
            gcongr
            · linarith
        _ ≤ 6^n * (n:ℝ)^n * (Real.sqrt V)^n := by gcongr
        _ = _ := by rw [mul_pow,mul_pow]
    · dsimp only [F]
      simp only [streamEntry',dif_pos hk,dif_neg hl,zero_pow hn,integral_zero]
      positivity
  · dsimp only [F]
    simp only [streamEntry',dif_neg hk,zero_pow hn,integral_zero]
    positivity

/-- Uniform L4 estimate for plaquette coefficients of the actual cutoff stream. -/
theorem lpNorm_cutoff_plaquette_four_le
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    {s a : ℝ} (hσ : ∀ i j, 1 ≤ σ i j) (hs : ∀ i j, σ i j ≤ s)
    (hs0 : 0 ≤ s) (ha : 0 < a) (ha1 : a ≤ 1) (x : Site 3) (k l : Axis) :
    let K := fun i => ballComplCutoff (T := 2*Real.pi)
      (fun j => zero_lt_one.trans_le (hσ i j)) (Real.sqrt_pos.2 ha)
    lpNorm (fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω x k l)
      4 (environmentLaw dfix) ≤ 16 * Real.sqrt (s * (Real.pi⁻¹ * Real.log (1/a) + Real.pi^2)) := by
  dsimp only
  let K := fun i => ballComplCutoff (T := 2*Real.pi)
    (fun j => zero_lt_one.trans_le (hσ i j)) (Real.sqrt_pos.2 ha)
  let V := s * (Real.pi⁻¹ * Real.log (1/a) + Real.pi^2)
  have hV : 0 ≤ V := mul_nonneg hs0 (by
    have hl : 0 ≤ Real.log (1/a) := Real.log_nonneg (by
      rw [le_div_iff₀ ha]; linarith)
    positivity)
  let f := streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) l k
  let g := streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) k l
  have hf : MemLp f 4 (environmentLaw dfix) := memLp_streamEntry_cutoff σ K l k
  have hg : MemLp g 4 (environmentLaw dfix) := memLp_streamEntry_cutoff σ K k l
  have hf' : lpNorm f 4 (environmentLaw dfix) ≤ 4 * Real.sqrt V := by
    have h := integral_streamEntry_cutoff_pow_four_le σ hσ hs hs0 ha ha1 l k
    have h' := lpNorm_pow_eq_integral_even (n := 4) (by decide) (by decide) hf.aestronglyMeasurable
    norm_num at h'
    change ∫ ω, f ω ^ 4 ∂environmentLaw dfix ≤ 256*V^2 at h
    rw [← h'] at h
    have he : (4*Real.sqrt V)^4 = 256*V^2 := by
      rw [mul_pow,show Real.sqrt V ^ 4 = (Real.sqrt V ^ 2)^2 by ring,Real.sq_sqrt hV]
      norm_num
    rw [← he] at h
    exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity) h
  have hg' : lpNorm g 4 (environmentLaw dfix) ≤ 4 * Real.sqrt V := by
    have h := integral_streamEntry_cutoff_pow_four_le σ hσ hs hs0 ha ha1 k l
    have h' := lpNorm_pow_eq_integral_even (n := 4) (by decide) (by decide) hg.aestronglyMeasurable
    norm_num at h'
    change ∫ ω, g ω ^ 4 ∂environmentLaw dfix ≤ 256*V^2 at h
    rw [← h'] at h
    have he : (4*Real.sqrt V)^4 = 256*V^2 := by
      rw [mul_pow,show Real.sqrt V ^ 4 = (Real.sqrt V ^ 2)^2 by ring,Real.sq_sqrt hV]
      norm_num
    rw [← he] at h
    exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity) h
  let H := fun ω => 2 * (f ω - g ω)
  let Hx := fun ω => H (translate x ω)
  have hH : MemLp H 4 (environmentLaw dfix) := (hf.sub hg).const_mul 2
  have hHx : MemLp Hx 4 (environmentLaw dfix) := hH.comp_measurePreserving (measurePreserving_translate x)
  have htrans : lpNorm Hx 4 (environmentLaw dfix) = lpNorm H 4 (environmentLaw dfix) := by
    have he₁ := lpNorm_pow_eq_integral_even (n := 4) (by decide) (by decide) hHx.aestronglyMeasurable
    have he₂ := lpNorm_pow_eq_integral_even (n := 4) (by decide) (by decide) hH.aestronglyMeasurable
    norm_num at he₁ he₂
    have hm : AEStronglyMeasurable (fun ω => H ω ^ 4)
        (Measure.map (translate x) (environmentLaw dfix)) := by
      rw [(measurePreserving_translate x).map_eq]
      exact hH.aestronglyMeasurable.pow 4
    have hmap := integral_map (μ := environmentLaw dfix) (φ := translate x)
      (f := fun ω => H ω ^ 4) (measurable_translate x).aemeasurable hm
    rw [(measurePreserving_translate x).map_eq] at hmap
    change (∫ ω, H ω ^ 4 ∂environmentLaw dfix) = ∫ ω, Hx ω ^ 4 ∂environmentLaw dfix at hmap
    rw [← he₁,← he₂] at hmap
    exact (pow_left_inj₀ lpNorm_nonneg lpNorm_nonneg (by decide : (4:ℕ) ≠ 0)).mp hmap.symm
  change lpNorm Hx 4 (environmentLaw dfix) ≤ 16*Real.sqrt V
  rw [htrans]
  have he : H = (2:ℝ) • (f-g) := rfl
  rw [he, lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith only [lpNorm_sub_le hf (g := g) (by norm_num : (1:ℝ≥0∞) ≤ 4),hf',hg']


/-- Uniform bounds at every positive even exponent for plaquette coefficients of the actual cutoff stream. -/
theorem lpNorm_cutoff_plaquette_le
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    {s a : ℝ} (hσ : ∀ i j, 1 ≤ σ i j) (hs : ∀ i j, σ i j ≤ s)
    (hs0 : 0 ≤ s) (ha : 0 < a) (ha1 : a ≤ 1) (n : ℕ) (hn : n ≠ 0) (heven : Even n) (x : Site 3) (k l : Axis) :
    let K := fun i => ballComplCutoff (T := 2*Real.pi)
      (fun j => zero_lt_one.trans_le (hσ i j)) (Real.sqrt_pos.2 ha)
    lpNorm (fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω x k l)
      (n:ℝ≥0∞) (environmentLaw dfix) ≤ 24*n*Real.sqrt (s * (Real.pi⁻¹ * Real.log (1/a) + Real.pi^2)) := by
  dsimp only
  let K := fun i => ballComplCutoff (T := 2*Real.pi)
    (fun j => zero_lt_one.trans_le (hσ i j)) (Real.sqrt_pos.2 ha)
  let V := s * (Real.pi⁻¹ * Real.log (1/a) + Real.pi^2)
  have hV : 0 ≤ V := mul_nonneg hs0 (by
    have hl : 0 ≤ Real.log (1/a) := Real.log_nonneg (by
      rw [le_div_iff₀ ha]; linarith)
    positivity)
  let f := streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) l k
  let g := streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) k l
  have hf : MemLp f (n:ℝ≥0∞) (environmentLaw dfix) := by simpa using memLp_streamEntry_cutoff_all σ K (n:ℝ≥0) l k
  have hg : MemLp g (n:ℝ≥0∞) (environmentLaw dfix) := by simpa using memLp_streamEntry_cutoff_all σ K (n:ℝ≥0) k l
  have hf' : lpNorm f (n:ℝ≥0∞) (environmentLaw dfix) ≤ 6*n*Real.sqrt V :=
    lpNorm_streamEntry_cutoff_le σ hσ hs hs0 ha ha1 n hn heven l k
  have hg' : lpNorm g (n:ℝ≥0∞) (environmentLaw dfix) ≤ 6*n*Real.sqrt V :=
    lpNorm_streamEntry_cutoff_le σ hσ hs hs0 ha ha1 n hn heven k l
  let H := fun ω => 2 * (f ω - g ω)
  let Hx := fun ω => H (translate x ω)
  have hH : MemLp H (n:ℝ≥0∞) (environmentLaw dfix) := (hf.sub hg).const_mul 2
  have hHx : MemLp Hx (n:ℝ≥0∞) (environmentLaw dfix) := hH.comp_measurePreserving (measurePreserving_translate x)
  have htrans : lpNorm Hx (n:ℝ≥0∞) (environmentLaw dfix) = lpNorm H (n:ℝ≥0∞) (environmentLaw dfix) := by
    have he₁ := lpNorm_pow_eq_integral_even (n := n) hn heven hHx.aestronglyMeasurable
    have he₂ := lpNorm_pow_eq_integral_even (n := n) hn heven hH.aestronglyMeasurable
    have hm : AEStronglyMeasurable (fun ω => H ω ^ n)
        (Measure.map (translate x) (environmentLaw dfix)) := by
      rw [(measurePreserving_translate x).map_eq]
      exact hH.aestronglyMeasurable.pow n
    have hmap := integral_map (μ := environmentLaw dfix) (φ := translate x)
      (f := fun ω => H ω ^ n) (measurable_translate x).aemeasurable hm
    rw [(measurePreserving_translate x).map_eq] at hmap
    change (∫ ω, H ω ^ n ∂environmentLaw dfix) = ∫ ω, Hx ω ^ n ∂environmentLaw dfix at hmap
    rw [← he₁,← he₂] at hmap
    exact (pow_left_inj₀ lpNorm_nonneg lpNorm_nonneg hn).mp hmap.symm
  change lpNorm Hx (n:ℝ≥0∞) (environmentLaw dfix) ≤ 24*n*Real.sqrt V
  rw [htrans]
  have he : H = (2:ℝ) • (f-g) := rfl
  rw [he, lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith only [lpNorm_sub_le hf (g := g) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn : (1:ℝ≥0∞) ≤ n),hf',hg']


/-- Uniform moments of the actual cutoff minimum, at every positive integer
exponent and for arbitrary constant gradient and flux data. -/
theorem lpNorm_cutoff_coarseForm_le (U : Box 3) (hsize : ∀ j, 0 < U.size j)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    {s a ν : ℝ} (hσ : ∀ i j, 1 ≤ σ i j) (hs : ∀ i j, σ i j ≤ s)
    (hs0 : 0 ≤ s) (ha : 0 < a) (ha1 : a ≤ 1) (hν : 0 < ν)
    (k : ℕ) (hk : 1 ≤ k) (p q : Axis → ℝ) :
    let K := fun i => ballComplCutoff (T := 2*Real.pi)
      (fun j => zero_lt_one.trans_le (hσ i j)) (Real.sqrt_pos.2 ha)
    let κ := fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
    MemLp (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p q) (k:ℝ≥0∞) (environmentLaw dfix) ∧
    lpNorm (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p q) (k:ℝ≥0∞) (environmentLaw dfix) ≤
      ν*(∑ j, p j^2)+2*ν⁻¹*(∑ j, q j^2)+6*ν⁻¹*
        (8*(∑ j, |p j|)*(24*(2*k:ℕ)*Real.sqrt (s*(Real.pi⁻¹*Real.log (1/a)+Real.pi^2))))^2 := by
  dsimp only
  let K := fun i => ballComplCutoff (T := 2*Real.pi)
      (fun j => zero_lt_one.trans_le (hσ i j)) (Real.sqrt_pos.2 ha)
  have hk' : 2*k ≠ 0 := by omega
  have he : Even (2*k) := ⟨k, by omega⟩
  have hmem (x : Site 3) (i j : Axis) :
      MemLp (fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω x i j)
        ((2*k:ℕ):ℝ≥0∞) (environmentLaw dfix) := by
    simpa using memLp_cutoff_plaquette_all σ K ((2*k:ℕ):ℝ≥0) x i j
  exact U.lpNorm_coarseForm_le k hk hsize hν
    (measurable_cutoff_plaquette σ K) hmem (by positivity)
    (lpNorm_cutoff_plaquette_le σ hσ hs hs0 ha ha1 (2*k) hk' he) p q

/-- The quantitative second-moment estimate for the actual cutoff minimizing energies. -/
theorem sqrt_integral_cutoff_pairEnergy_le (U : Box 3) (hsize : ∀ j, 0 < U.size j)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    {s a ν : ℝ} (hσ : ∀ i j, 1 ≤ σ i j) (hs : ∀ i j, σ i j ≤ s)
    (hs0 : 0 ≤ s) (ha : 0 < a) (ha1 : a ≤ 1) (hν : 0 < ν) (p q : Axis → ℝ) :
    let K := fun i => ballComplCutoff (T := 2*Real.pi)
      (fun j => zero_lt_one.trans_le (hσ i j)) (Real.sqrt_pos.2 ha)
    let κ := fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
    let E := fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p 0 +
      U.coarseForm (fun _ _ => ν) (κ ω) 0 q
    Real.sqrt (∫ ω, (E ω)^2 ∂environmentLaw dfix) ≤
      ν*(∑ j, p j^2) + ν⁻¹*(∑ j,q j^2) +
        98304*ν⁻¹*(∑ j, |p j|)^2 * (s*(Real.pi⁻¹*Real.log (1/a)+Real.pi^2)) := by
  dsimp only
  let K := fun i => ballComplCutoff (T := 2*Real.pi)
      (fun j => zero_lt_one.trans_le (hσ i j)) (Real.sqrt_pos.2 ha)
  let κ := fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
  let E := fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p 0 +
      U.coarseForm (fun _ _ => ν) (κ ω) 0 q
  let V := s*(Real.pi⁻¹*Real.log (1/a)+Real.pi^2)
  have hV : 0 ≤ V := mul_nonneg hs0 (by
    have hl : 0 ≤ Real.log (1/a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
    positivity)
  have hm := measurable_cutoff_plaquette σ K
  have h4 := memLp_cutoff_plaquette σ K
  have hL : MemLp E 2 (environmentLaw dfix) :=
    (U.memLp_coarseForm_two (σ := fun _ _ => ν) (fun _ _ => hν.le) hm h4 (p,0)).add
      (U.memLp_coarseForm_two (σ := fun _ _ => ν) (fun _ _ => hν.le) hm h4 (0,q))
  have h := U.lpNorm_pairEnergy_two_le hsize hν h4 (M := 16*Real.sqrt V) (by positivity)
    (lpNorm_cutoff_plaquette_four_le σ hσ hs hs0 ha ha1) p q
  change lpNorm E 2 (environmentLaw dfix) ≤ _ at h
  have he := lpNorm_pow_eq_integral_even (n := 2) (by decide) (by decide) hL.aestronglyMeasurable
  norm_num at he
  change Real.sqrt (∫ ω, E ω^2 ∂environmentLaw dfix) ≤ _
  rw [← he, Real.sqrt_sq lpNorm_nonneg]
  refine h.trans_eq ?_
  rw [show (8*(∑ j, |p j|)*(16*Real.sqrt V))^2 =
      16384*(∑ j, |p j|)^2 * (Real.sqrt V)^2 by ring, Real.sq_sqrt hV]
  ring

/-- The normalized pair comparison with the explicit complementary-event remainder.
No estimate on the number of vertices is needed for the energy moment. -/
theorem integral_ballCutoff_pair_potential_le (U : Box 3)
    (i : Axis) (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    {s a ν : ℝ} (hσ : ∀ i j, 1 ≤ σ i j) (hs : ∀ i j, σ i j ≤ s)
    (hs0 : 0 ≤ s) (ha : 0 < a) (ha1 : a ≤ 1) (hν : 3 ≤ ν) (p q : Axis → ℝ) :
    let K := fun i => ballComplCutoff (T := 2*Real.pi)
      (fun j => zero_lt_one.trans_le (hσ i j)) (Real.sqrt_pos.2 ha)
    let κ := fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
    let hν' : ∀ (x : Site 3) (i : Axis), 0 < (fun _ _ => ν) x i := fun _ _ => by linarith
    let E := fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p 0 +
      U.coarseForm (fun _ _ => ν) (κ ω) 0 q
    let X := fun ω => U.inner (U.minimisingPotential hU hν' (κ ω) (p,0))
      (U.minimisingPotential hU hν' (κ ω) (p,0)) +
      U.inner (U.minimisingPotential hU hν' (κ ω) (0,q))
      (U.minimisingPotential hU hν' (κ ω) (0,q))
    let L := (U.size i : ℝ) * (U.size i + 1)
    Integrable X (environmentLaw dfix) ∧
      ν * (∫ ω, X ω ∂environmentLaw dfix) ≤
        10*L*((∫ ω, E ω ∂environmentLaw dfix) - 2*∑ j,p j*q j) +
        10*ν*(∑ j : Axis, (if (j : ℕ) < dfix then |p j| else 0)*(U.size j : ℝ))^2 +
        L * (Real.sqrt ((U.interior.card : ℝ)*Fintype.card (OrientedAxis dfix)*
          (2*Real.exp (-2*Real.pi/a))) *
          (ν*(∑ j,p j^2) + ν⁻¹*(∑ j,q j^2) +
            98304*ν⁻¹*(∑ j, |p j|)^2*(s*(Real.pi⁻¹*Real.log (1/a)+Real.pi^2)))) := by
  dsimp only
  let K := fun i => ballComplCutoff (T := 2*Real.pi)
      (fun j => zero_lt_one.trans_le (hσ i j)) (Real.sqrt_pos.2 ha)
  have hp := integral_cutoff_pair_potential_le σ K U i hsize hU hν p q
  obtain ⟨hI,hp⟩ := hp
  refine ⟨hI,hp.trans ?_⟩
  have htail := Real.sqrt_le_sqrt (cutoffFineDrift_bad_event U σ
    (fun i j => zero_lt_one.trans_le (hσ i j)) ha ha1)
  have hmoment := sqrt_integral_cutoff_pairEnergy_le U hsize σ hσ hs hs0 ha ha1
    (show 0 < ν by linarith) p q
  dsimp only at htail hmoment hp
  gcongr

end OrientedLines

open MeasureTheory OrientedLines.Discrete OrientedLines.Analysis
namespace OrientedLines
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]

/-- The actual auxiliary spatial generator has the divergence representation
(cutgen) with the low-frequency drift remaining explicitly. -/
theorem ae_auxLatticeGenerator_cutoff
    (σ : ∀ i : OrientedAxis dfix, {l : Axis // l ≠ i.1} → ℝ)
    (K : ∀ i, Cutoff (σ i) T) :
    ∀ᵐ ω ∂environmentLaw dfix,
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
      ∀ (ν : ℝ) (f : Site 3 → ℝ) (x : Site 3),
      auxLatticeGenerator ν ω f x =
      -(1/2)*adjDivFull (fun y i => ν*grad f y i + streamFull κ (grad f) y i) x +
      ∑ i : Axis, (if hi : (i:ℕ) < dfix then
        realPartLp (lowFreqDrift ⟨i,hi⟩ (K ⟨i,hi⟩)) (translate x ω)/2 else 0) *
        (f (x+unit i)-f (x-unit i)) := by
  filter_upwards [ae_cutoff_stream_curl σ K,ae_cutoffFineDrift_eq σ K] with ω hcurl hfine
  dsimp only at hcurl ⊢
  obtain ⟨hk,hv,hc⟩ := hcurl
  intro ν f x
  rw [auxLatticeGenerator_eq,adjDivFull_alpha _ hk _ hv hc]
  change _ + (∑ i : Axis,(drift ω x i : ℝ)/2*(f (x+unit i)-f (x-unit i))) = _
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (i:ℕ) < dfix
  · rw [dif_pos hi,hfine x ⟨i,hi⟩]
    ring
  · simp [hi,cutoffFineDrift,drift]

end OrientedLines

namespace OrientedLines
open OrientedLines.Analysis MeasureTheory Set
open scoped ENNReal NNReal
local instance streamBandPeriod : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

/-- Parseval bounds the second moment of an actual real line-field representative. -/
theorem integral_streamEntry_cutoff_sq_le
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (K : ∀ i, Cutoff (σ i) (2*Real.pi)) (k l : Axis)
    (hk : (k : ℕ) < dfix) (hl : l ≠ k) :
    ∫ ω, (streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) k l ω)^2
        ∂environmentLaw dfix ≤ ‖cutLp (K ⟨k,hk⟩) ⟨l,hl⟩‖^2 := by
  let f := multiplierField (i:=⟨k,hk⟩) (cutLp (K ⟨k,hk⟩) ⟨l,hl⟩)
  have heq : (fun ω => (streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) k l ω)^2) =ᵐ[environmentLaw dfix]
      fun ω => (realPartLp f ω)^2 := by
    filter_upwards [coeFn_realPartLp f] with ω hω
    rw [streamEntry',dif_pos hk,dif_pos hl,hω]
  rw [integral_congr_ae heq]
  have hnorm : (∫ ω, (realPartLp f ω)^2 ∂environmentLaw dfix) = ‖realPartLp f‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    funext ω
    exact (by simp [pow_two] : (realPartLp f ω)^2 = inner ℝ (realPartLp f ω) (realPartLp f ω))
  rw [hnorm]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_realPartLp_le f) 2).trans_eq (by rw [norm_multiplierField_eq])

/-- A finite annular band of the original line stream, with arbitrary positive transverse weights. -/
theorem integral_streamEntry_annulus_sq_le
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (hσ : ∀ i j, 0 < σ i j) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (k l : Axis) (hk : (k : ℕ) < dfix) (hl : l ≠ k) :
    let K := fun i => annulusCutoff (hσ i) hr R
    ∫ ω, (streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) k l ω)^2
        ∂environmentLaw dfix ≤
      (σ ⟨k,hk⟩ ⟨l,hl⟩ / (8*Real.pi*Real.sqrt (∏ j, σ ⟨k,hk⟩ j))) * Real.pi^2 * Real.log (R/r) := by
  dsimp only
  let K := fun i => annulusCutoff (hσ i) hr R
  have hcard : Fintype.card {j : Axis // j ≠ k} = 2 := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    decide
  exact (integral_streamEntry_cutoff_sq_le σ K k l hk hl).trans (norm_sq_annulusCutLp_le hcard (hσ ⟨k,hk⟩) hr hR ⟨l,hl⟩)

/-- The band estimate for the antisymmetric stream, with the individual entry bounds kept explicit. -/
theorem integral_streamCoeff_annulus_sq_le
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (hσ : ∀ i j, 0 < σ i j) {r R : ℝ} (hr : 0 < r)
    (k l : Axis) {A B : ℝ}
    (hA : let K := fun i => annulusCutoff (hσ i) hr R
      ∫ ω, (streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) l k ω)^2
        ∂environmentLaw dfix ≤ A)
    (hB : let K := fun i => annulusCutoff (hσ i) hr R
      ∫ ω, (streamEntry' (fun i j => multiplierField i (cutLp (K i) j)) k l ω)^2
        ∂environmentLaw dfix ≤ B) :
    let K := fun i => annulusCutoff (hσ i) hr R
    ∫ ω, (streamCoeff (fun i j => multiplierField i (cutLp (K i) j)) k l ω)^2
        ∂environmentLaw dfix ≤ 8*(A+B) := by
  dsimp only at *
  let K := fun i => annulusCutoff (hσ i) hr R
  let U := fun i j => multiplierField i (cutLp (K i) j)
  let f := streamEntry' U l k
  let g := streamEntry' U k l
  have hf : MemLp f 2 (environmentLaw dfix) := (memLp_streamEntry_cutoff σ K l k).mono_exponent (by norm_num)
  have hg : MemLp g 2 (environmentLaw dfix) := (memLp_streamEntry_cutoff σ K k l).mono_exponent (by norm_num)
  have hf2 : Integrable (fun ω => f ω^2) (environmentLaw dfix) := by
    simpa only [Real.norm_eq_abs,sq_abs] using hf.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have hg2 : Integrable (fun ω => g ω^2) (environmentLaw dfix) := by
    simpa only [Real.norm_eq_abs,sq_abs] using hg.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  change (∫ ω, (2*(f ω-g ω))^2 ∂environmentLaw dfix) ≤ _
  calc
    _ ≤ ∫ ω, 8*(f ω^2+g ω^2) ∂environmentLaw dfix := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((hf2.add hg2).const_mul 8)
      exact Filter.Eventually.of_forall fun ω => by
        change (2*(f ω-g ω))^2 ≤ 8*(f ω^2+g ω^2)
        nlinarith only [sq_nonneg (f ω+g ω)]
    _ = 8*((∫ ω, f ω^2 ∂environmentLaw dfix)+(∫ ω, g ω^2 ∂environmentLaw dfix)) := by
      rw [integral_const_mul, integral_add hf2 hg2]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num)
end OrientedLines
namespace OrientedLines
open OrientedLines.Analysis MeasureTheory Set
open scoped ENNReal NNReal
local instance streamBandPeriod2 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

/-- The annular stream with the diagonal coefficients of Proposition 2.2. -/
noncomputable def lineAnnulusStream (dfix : ℕ) {s ν r : ℝ}
    (hs : 0 < s) (hν : 0 < ν) (hr : 0 < r) (R : ℝ) :
    Axis → Axis → Environment dfix → ℝ :=
  let σ := fun (i : OrientedAxis dfix) (j : {j : Axis // j ≠ i.1}) =>
    if (j.1 : ℕ) < dfix then s else ν
  let K := fun i => annulusCutoff (σ:=σ i) (fun j => by dsimp [σ]; split <;> assumption) hr R
  streamCoeff (fun i j => multiplierField i (cutLp (K i) j))

private theorem prod_transverse_two (s ν : ℝ) (i : OrientedAxis 2) :
    (∏ j : {j : Axis // j ≠ i.1}, if (j.1 : ℕ) < 2 then s else ν) = s*ν := by
  classical
  have he : (i.1 : Axis) = 0 ∨ (i.1 : Axis) = 1 := by
    have hi := i.2
    have h : i.1.val = 0 ∨ i.1.val = 1 := by omega
    exact h.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  rw [show (Finset.univ : Finset {j : Axis // j ≠ i.1}) =
      (Finset.univ : Finset Axis).subtype (fun j => j ≠ i.1) by ext j; simp,
    Finset.prod_subtype_eq_prod_filter (fun j : Axis => if j.val < 2 then s else ν),
    Finset.prod_filter, Fin.prod_univ_three]
  rcases he with h|h <;> simp [h]

private theorem prod_transverse_three (s ν : ℝ) (i : OrientedAxis 3) :
    (∏ j : {j : Axis // j ≠ i.1}, if (j.1 : ℕ) < 3 then s else ν) = s^2 := by
  have hc : Fintype.card {j : Axis // j ≠ i.1} = 2 := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]; decide
  simp only [Fin.isLt,if_true,Finset.prod_const,Finset.card_univ,hc]

private theorem weight_ratio_left {s ν : ℝ} (hs : 0 < s) (hν : 0 < ν) :
    s / Real.sqrt (s*ν) = Real.sqrt (s/ν) := by
  rw [Real.sqrt_mul hs.le, Real.sqrt_div hs.le]
  have h := Real.sq_sqrt hs.le
  have hs' := Real.sqrt_pos.2 hs
  have hν' := Real.sqrt_pos.2 hν
  field_simp
  nlinarith
private theorem weight_ratio_right {s ν : ℝ} (hs : 0 < s) (hν : 0 < ν) :
    ν / Real.sqrt (s*ν) = Real.sqrt (ν/s) := by
  rw [mul_comm s ν]
  exact weight_ratio_left hν hs

/-- The band variances in the two-oriented-axis environment, with an explicit common constant. -/
theorem varband_two {s ν r R : ℝ} (hs : 0 < s) (hν : 0 < ν) (hr : 0 < r) (hR : r ≤ R) :
    let κ := lineAnnulusStream 2 hs hν hr R
    (∫ ω, (κ 0 1 ω)^2 ∂environmentLaw 2) ≤ 2*Real.pi*Real.log (R/r)*Real.sqrt (s/ν) ∧
    (∫ ω, (κ 0 2 ω)^2+(κ 1 2 ω)^2 ∂environmentLaw 2) ≤
      2*Real.pi*Real.log (R/r)*Real.sqrt (ν/s) := by
  dsimp only
  let σ := fun (i : OrientedAxis 2) (j : {j : Axis // j ≠ i.1}) =>
    if (j.1 : ℕ) < 2 then s else ν
  have hσ : ∀ i j, 0 < σ i j := fun i j => by dsimp [σ]; split <;> assumption
  let K := fun i => annulusCutoff (hσ i) hr R
  let U := fun i j => multiplierField i (cutLp (K i) j)
  let A := Real.pi*Real.log (R/r)*Real.sqrt (s/ν)/8
  let B := Real.pi*Real.log (R/r)*Real.sqrt (ν/s)/8
  have hentry (k l : Axis) (hk : (k : ℕ) < 2) (hl : l ≠ k) :
      ∫ ω, (streamEntry' U k l ω)^2 ∂environmentLaw 2 ≤ if (l : ℕ) < 2 then A else B := by
    have h := integral_streamEntry_annulus_sq_le σ hσ hr hR k l hk hl
    dsimp only at h
    change (∫ ω, (streamEntry' U k l ω)^2 ∂environmentLaw 2) ≤ _ at h
    refine h.trans_eq ?_
    rw [show (∏ j, σ ⟨k,hk⟩ j) = s*ν from prod_transverse_two s ν ⟨k,hk⟩]
    dsimp [σ]
    split
    · rw [show s/(8*Real.pi*Real.sqrt (s*ν)) = (s/Real.sqrt (s*ν))/(8*Real.pi) by ring,weight_ratio_left hs hν]
      dsimp [A]
      field_simp
    · rw [show ν/(8*Real.pi*Real.sqrt (s*ν)) = (ν/Real.sqrt (s*ν))/(8*Real.pi) by ring,weight_ratio_right hs hν]
      dsimp [B]
      field_simp
  have h01 : ∫ ω, (streamEntry' U 0 1 ω)^2 ∂environmentLaw 2 ≤ A := by
    simpa using hentry 0 1 (by decide) (by decide)
  have h10 : ∫ ω, (streamEntry' U 1 0 ω)^2 ∂environmentLaw 2 ≤ A := by
    simpa using hentry 1 0 (by decide) (by decide)
  have h02 : ∫ ω, (streamEntry' U 0 2 ω)^2 ∂environmentLaw 2 ≤ B := by
    simpa using hentry 0 2 (by decide) (by decide)
  have h12 : ∫ ω, (streamEntry' U 1 2 ω)^2 ∂environmentLaw 2 ≤ B := by
    simpa using hentry 1 2 (by decide) (by decide)
  have hz (k : Axis) : ∫ ω, (streamEntry' U 2 k ω)^2 ∂environmentLaw 2 ≤ 0 := by
    rw [streamEntry'_of_free U (by decide : ¬ (2:Axis).val < 2)]
    simp
  change (∫ ω, (streamCoeff U 0 1 ω)^2 ∂environmentLaw 2) ≤ _ ∧
    (∫ ω, (streamCoeff U 0 2 ω)^2+(streamCoeff U 1 2 ω)^2 ∂environmentLaw 2) ≤ _
  constructor
  · have h := integral_streamCoeff_annulus_sq_le σ hσ hr 0 1 h10 h01
    change (∫ ω, (streamCoeff U 0 1 ω)^2 ∂environmentLaw 2) ≤ _ at h
    dsimp [A] at h
    linarith only [h]
  · have h0 := integral_streamCoeff_annulus_sq_le σ hσ hr 0 2 (hz 0) h02
    have h1 := integral_streamCoeff_annulus_sq_le σ hσ hr 1 2 (hz 1) h12
    change (∫ ω, (streamCoeff U 0 2 ω)^2 ∂environmentLaw 2) ≤ _ at h0
    change (∫ ω, (streamCoeff U 1 2 ω)^2 ∂environmentLaw 2) ≤ _ at h1
    have hm (k l : Axis) : Integrable (fun ω => (streamCoeff U k l ω)^2) (environmentLaw 2) := by
      have hmem : MemLp (streamCoeff U k l) 2 (environmentLaw 2) := by
        have hf := (memLp_streamEntry_cutoff σ K l k).mono_exponent (show (2:ℝ≥0∞) ≤ 4 by norm_num)
        have hg := (memLp_streamEntry_cutoff σ K k l).mono_exponent (show (2:ℝ≥0∞) ≤ 4 by norm_num)
        exact (hf.sub hg).const_mul 2
      simpa only [Real.norm_eq_abs,sq_abs] using hmem.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
    rw [integral_add (hm 0 2) (hm 1 2)]
    dsimp [B] at h0 h1
    linarith only [h0,h1]

/-- The band variances in the three-oriented-axis environment. -/
theorem varband_three {s ν r R : ℝ} (hs : 0 < s) (hν : 0 < ν) (hr : 0 < r) (hR : r ≤ R)
    (k l : Axis) :
    ∫ ω, (lineAnnulusStream 3 hs hν hr R k l ω)^2 ∂environmentLaw 3 ≤
      2*Real.pi*Real.log (R/r) := by
  let σ := fun (i : OrientedAxis 3) (j : {j : Axis // j ≠ i.1}) =>
    if (j.1 : ℕ) < 3 then s else ν
  have hσ : ∀ i j, 0 < σ i j := fun i j => by dsimp [σ]; split <;> assumption
  let K := fun i => annulusCutoff (hσ i) hr R
  let U := fun i j => multiplierField i (cutLp (K i) j)
  let A := Real.pi*Real.log (R/r)/8
  have hentry (k l : Axis) :
      ∫ ω, (streamEntry' U k l ω)^2 ∂environmentLaw 3 ≤ A := by
    by_cases hl : l ≠ k
    · have h := integral_streamEntry_annulus_sq_le σ hσ hr hR k l k.isLt hl
      change (∫ ω, (streamEntry' U k l ω)^2 ∂environmentLaw 3) ≤ _ at h
      refine h.trans_eq ?_
      rw [show (∏ j, σ ⟨k,k.isLt⟩ j) = s^2 from prod_transverse_three s ν ⟨k,k.isLt⟩,
        Real.sqrt_sq hs.le]
      simp only [σ,Fin.isLt,if_true,A]
      field_simp
    · have he : l = k := not_ne_iff.mp hl
      subst l
      simp only [streamEntry',dif_pos k.isLt,dif_neg (not_ne_iff.mpr rfl),zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero]
      dsimp [A]
      have hlog : 0 ≤ Real.log (R/r) := Real.log_nonneg (by rwa [le_div_iff₀ hr,one_mul])
      positivity
  have h := integral_streamCoeff_annulus_sq_le σ hσ hr k l (hentry l k) (hentry k l)
  change (∫ ω, (streamCoeff U k l ω)^2 ∂environmentLaw 3) ≤ _ at h
  change (∫ ω, (streamCoeff U k l ω)^2 ∂environmentLaw 3) ≤ _
  dsimp [A] at h
  linarith only [h]
end OrientedLines
