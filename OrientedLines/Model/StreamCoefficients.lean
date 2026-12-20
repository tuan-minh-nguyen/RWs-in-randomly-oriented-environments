module

public import OrientedLines.Model.StationaryField
public import OrientedLines.Discrete.InteriorRelaxedMinimiser
import OrientedLines.Model.WalkMean
import OrientedLines.Analysis.FourierEnergy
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
          |u x| ≤ 2 * (∑ j, |p j| * (U.size j : ℝ)) ∧
          |ψ x| ≤ ∑ j, |p j| * (U.size j : ℝ) := by
  filter_upwards [ae_cutoff_stream_curl σ K] with ω h
  dsimp only
  intro hbound p z hz hmin
  exact U.interior_relaxed_potential_bounds 0 hU hν _ h.1 _ h.2.1 h.2.2 hbound hz hmin

end CutoffStream

/-! ### Probability of the complementary event in Lemma 4.3 -/

section CutoffEvent

open OrientedLines.Analysis ProbabilityTheory

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem lowFreqDrift_tail_disk (i : OrientedAxis dfix)
    {σ : {j : Axis // j ≠ i.1} → ℝ} (hσ : ∀ j, 0 < σ j)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    let K := ballComplCutoff (T := 2 * Real.pi) hσ (Real.sqrt_pos.2 ha)
    (environmentLaw dfix).real {ω | 1 < |realPartLp (lowFreqDrift i K) ω|} ≤
      2 * Real.exp (-2 * Real.pi / a) := by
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
  have hp := hmgf.measure_ge_le (ε := 1) zero_le_one
  have hm := hmgf.neg.measure_ge_le (ε := 1) zero_le_one
  have he : -(1 : ℝ) ^ 2 / (2 * (a / (4 * Real.pi))) = -2 * Real.pi / a := by
    field_simp
    ring
  simp only [NNReal.coe_pow,coe_nnnorm,hnorm,he] at hp hm
  exact measureReal_abs_gt_le
    ((measureReal_mono (fun ω (h : 1 < X ω) => h.le)).trans hp)
    ((measureReal_mono (fun ω (h : 1 < -X ω) => h.le)).trans hm)

theorem cutoffFineDrift_bad_event (U : Box 3)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (hσ : ∀ i j, 0 < σ i j) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    let K := fun i => ballComplCutoff (T := 2 * Real.pi) (hσ i) (Real.sqrt_pos.2 ha)
    (environmentLaw dfix).real {ω | ∃ x ∈ U.interior, ∃ j : Axis,
      1 < |cutoffFineDrift σ K j (translate x ω)|} ≤
      (U.interior.card : ℝ) * Fintype.card (OrientedAxis dfix) *
        (2 * Real.exp (-2 * Real.pi / a)) := by
  classical
  let K := fun i => ballComplCutoff (T := 2 * Real.pi) (hσ i) (Real.sqrt_pos.2 ha)
  let S := U.interior.product (Finset.univ : Finset (OrientedAxis dfix))
  let A : Site 3 × OrientedAxis dfix → Set (Environment dfix) :=
    fun q => {ω | 1 < |realPartLp (lowFreqDrift q.2 (K q.2)) (translate q.1 ω)|}
  have htail (q : Site 3 × OrientedAxis dfix) :
      (environmentLaw dfix).real (A q) ≤ 2 * Real.exp (-2 * Real.pi / a) := by
    let X := realPartLp (lowFreqDrift q.2 (K q.2))
    let E : Set (Environment dfix) := {ω | 1 < |X ω|}
    have hE : NullMeasurableSet E (environmentLaw dfix) :=
      nullMeasurableSet_lt aemeasurable_const (Lp.aestronglyMeasurable X).aemeasurable.abs
    change (environmentLaw dfix).real (translate q.1 ⁻¹' E) ≤ _
    rw [(measurePreserving_translate q.1).measureReal_preimage hE]
    exact lowFreqDrift_tail_disk q.2 (hσ q.2) ha ha1
  have hsub : ∀ᵐ ω ∂environmentLaw dfix,
      (∃ x ∈ U.interior, ∃ j : Axis, 1 < |cutoffFineDrift σ K j (translate x ω)|) →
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
      have hh : 1 < |realPartLp (lowFreqDrift i (K i)) (translate x ω)| := by
        linarith only [hj, hd, ht]
      exact Set.mem_iUnion₂.mpr ⟨(x,i),Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩,hh⟩
    · simp [cutoffFineDrift,hi] at hj
      linarith
  change (environmentLaw dfix).real {ω | ∃ x ∈ U.interior, ∃ j : Axis,
    1 < |cutoffFineDrift σ K j (translate x ω)|} ≤ _
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
  have h := measureReal_biUnion_le_card_mul (μ := environmentLaw dfix) S A (fun q _ => htail q)
  have hcard : S.card = U.interior.card * Fintype.card (OrientedAxis dfix) := by
    exact Finset.card_product _ _
  rw [hcard, Nat.cast_mul] at h
  exact h

end CutoffEvent

end OrientedLines
