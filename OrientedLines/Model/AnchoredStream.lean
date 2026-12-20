module

public import OrientedLines.Model.StreamCoefficients

/-!
# The full stream with stationary increments (Section 2.2)

For the actual line environment we construct the full stream using
the multiplier with the difference of characters at x and 0. The
anchored coefficients are square-integrable, satisfy the stationary
increment and curl identities simultaneously at all lattice sites,
and give the full divergence representation on the lattice and in
finite-cell interiors.
-/

@[expose] public section

namespace OrientedLines
open MeasureTheory Finset OrientedLines.Analysis
variable {dfix : ℕ}
local instance periodPos : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- The anchored real field of one entry of the full stream. -/
noncomputable def anchoredStreamEntry (a b : Axis) (x : Lattice) : EnvL2 dfix :=
  if h : (a : ℕ) < dfix then
    if hb : b ≠ a then realPartLp (multiplierField ⟨a,h⟩
      (anchoredLp (T := 2*Real.pi) ⟨b,hb⟩ (transversePart a x))) else 0
  else 0

theorem anchoredStreamEntry_sub (a b : Axis) (x y : Lattice) :
    anchoredStreamEntry (dfix := dfix) a b y-anchoredStreamEntry a b x =
      transLp x (anchoredStreamEntry a b (y-x)) := by
  by_cases h : (a : ℕ) < dfix
  · by_cases hb : b ≠ a
    · simp only [anchoredStreamEntry,dif_pos h,dif_pos hb,← map_sub,
        ← realPartLp_translate,translateLpC_multiplierField]
      rw [← multiplierField_sub, anchoredLp_sub]
      rfl
    · simp [anchoredStreamEntry,h,hb]
  · simp [anchoredStreamEntry,h]

theorem anchoredStreamEntry_ownAxis (a b : Axis) (x : Lattice) :
    anchoredStreamEntry (dfix := dfix) a b (x-unitVec a) = anchoredStreamEntry a b x := by
  have ht : transversePart a (x-unitVec a) = transversePart a x := by
    funext j
    change x j.1-unitVec a j.1 = x j.1
    have h : unitVec a j.1 = 0 := by simp [unitVec,j.2]
    rw [h,sub_zero]
  simp [anchoredStreamEntry,ht]

theorem charMul_torusCharLp_zero {ι : Type*} [Fintype ι] (x : ι → ℤ) :
    charMul x (torusCharLp (T := 2*Real.pi) 0) = torusCharLp x := by
  apply Lp.ext
  filter_upwards [coeFn_charMul x (torusCharLp (T := 2*Real.pi) 0),
    (memLp_torusChar (T := 2*Real.pi) (0 : ι → ℤ) 2).coeFn_toLp,
    (memLp_torusChar (T := 2*Real.pi) x 2).coeFn_toLp] with θ h h0 hx
  change (torusCharLp (T := 2*Real.pi) (0 : ι → ℤ)) θ = _ at h0
  change (torusCharLp (T := 2*Real.pi) x) θ = _ at hx
  rw [h,h0,hx,torusChar_zero,mul_one]

theorem sum_anchoredStreamEntry_diff (a : Axis) (x : Lattice) :
    ∑ j : Axis, (anchoredStreamEntry (dfix := dfix) a j x-
      anchoredStreamEntry a j (x-unitVec j)) =
      if h : (a : ℕ) < dfix then transLp x (realPartLp (lineDrift ⟨a,h⟩)) else 0 := by
  classical
  by_cases h : (a : ℕ) < dfix
  · rw [dif_pos h]
    let i : OrientedAxis dfix := ⟨a,h⟩
    let f : Axis → EnvL2 dfix := fun j => anchoredStreamEntry a j x-
      anchoredStreamEntry a j (x-unitVec j)
    have hfa : f a = 0 := by simp [f,anchoredStreamEntry,h]
    have hsum : ∑ j : Axis, f j = ∑ j : {j : Axis // j ≠ a}, f j.1 := by
      calc
        _ = ∑ j ∈ Finset.univ.filter (fun j : Axis => j ≠ a), f j := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j ≠ a
          · rw [if_pos hj]
          · rw [if_neg hj,not_ne_iff.mp hj,hfa]
        _ = _ := Finset.sum_subtype _ (by simp) _
    have ht (j : {j : Axis // j ≠ a}) :
        transversePart a (x-unitVec j.1) = transversePart a x-Pi.single j 1 := by
      funext k
      have he := transversePart_unitVec_of_ne j.2
      change x k.1-unitVec j.1 k.1 = x k.1-(Pi.single j (1:ℤ) : TorusIndex a) k
      rw [← show transversePart a (unitVec j.1) k = unitVec j.1 k.1 from rfl]
      simpa using congrArg (fun t => x k.1-t k) he
    change ∑ j : Axis, f j = _
    rw [hsum]
    have he (j : {j : Axis // j ≠ a}) :
        f j.1 = realPartLp (multiplierField i (anchoredLp (T := 2*Real.pi) j (transversePart a x)-
          anchoredLp j (transversePart a x-Pi.single j 1))) := by
      simp only [f,anchoredStreamEntry,dif_pos h,dif_pos j.2,ht,← map_sub,← multiplierField_sub,i]
    rw [Finset.sum_congr rfl (fun j _ => he j),← map_sum,← multiplierField_sum]
    have : Nonempty {j : Axis // j ≠ a} := by
      have h' : ∃ j : Axis, j ≠ a := by fin_cases a <;> first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩
      exact h'.elim fun j hj => ⟨⟨j,hj⟩⟩
    rw [sum_anchoredLp_diff,← charMul_torusCharLp_zero,← translateLpC_multiplierField,
      multiplierField_torusCharLp_zero,realPartLp_translate]
    rfl
  · simp [anchoredStreamEntry,h]

theorem ae_anchoredStreamEntry_sub (a b : Axis) (x y : Lattice) :
    ∀ᵐ ω ∂environmentLaw dfix, anchoredStreamEntry a b y ω-anchoredStreamEntry a b x ω =
      anchoredStreamEntry a b (y-x) (translate x ω) := by
  have h := Lp.coeFn_sub (anchoredStreamEntry (dfix := dfix) a b y) (anchoredStreamEntry a b x)
  rw [anchoredStreamEntry_sub] at h
  filter_upwards [h,coeFn_transLp x (anchoredStreamEntry (dfix := dfix) a b (y-x))] with ω h₁ h₂
  rw [h₂,Pi.sub_apply] at h₁
  exact h₁.symm

private theorem ae_sum_realLp {ι : Type*} (S : Finset ι) (f : ι → EnvL2 dfix) :
    ∀ᵐ ω ∂environmentLaw dfix, (∑ j ∈ S, f j) ω = ∑ j ∈ S, f j ω := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (f j) (∑ k ∈ S, f k),ih] with ω h h'
    rw [h,Pi.add_apply,h',Finset.sum_insert hj]

theorem ae_sum_anchoredStreamEntry_diff (a : Axis) (x : Lattice) :
    ∀ᵐ ω ∂environmentLaw dfix,
      ∑ j : Axis, (anchoredStreamEntry a j x ω-anchoredStreamEntry a j (x-unitVec j) ω) =
        (drift ω x a : ℝ) := by
  let f : Axis → EnvL2 dfix := fun j => anchoredStreamEntry a j x-
    anchoredStreamEntry a j (x-unitVec j)
  have h := ae_sum_realLp Finset.univ f
  have hh : ∀ᵐ ω ∂environmentLaw dfix, ∀ j : Axis, f j ω =
      anchoredStreamEntry a j x ω-anchoredStreamEntry a j (x-unitVec j) ω := by
    apply ae_all_iff.2
    intro j
    filter_upwards [Lp.coeFn_sub (anchoredStreamEntry (dfix := dfix) a j x)
      (anchoredStreamEntry a j (x-unitVec j))] with ω h
    exact h
  have he : ∑ j : Axis, f j = if h : (a : ℕ) < dfix then
      transLp x (realPartLp (lineDrift ⟨a,h⟩)) else 0 := sum_anchoredStreamEntry_diff a x
  rw [he] at h
  by_cases ha : (a : ℕ) < dfix
  · rw [dif_pos ha] at h
    let i : OrientedAxis dfix := ⟨a,ha⟩
    filter_upwards [h,hh,coeFn_transLp x (realPartLp (lineDrift i)),
      (measurePreserving_translate x).quasiMeasurePreserving.ae (ae_realPartLp_lineDrift i)] with ω h₁ h₂ h₃ h₄
    rw [h₃,h₄] at h₁
    simp only [h₂,drift_translate,add_zero,i] at h₁
    exact h₁.symm
  · rw [dif_neg ha] at h
    filter_upwards [h,hh,Lp.coeFn_zero ℝ 2 (environmentLaw dfix)] with ω h₁ h₂ h₃
    rw [h₃] at h₁
    simp only [h₂] at h₁
    simpa [drift,ha] using h₁.symm

/-- The full stream with stationary increments, anchored at the origin.
This does not require the cited general stream existence theorem. -/
noncomputable def anchoredStream (ω : Environment dfix) (x : Lattice) (a b : Axis) : ℝ :=
  2*(anchoredStreamEntry b a x ω-anchoredStreamEntry a b x ω)

theorem memLp_anchoredStream (x : Lattice) (a b : Axis) :
    MemLp (fun ω : Environment dfix => anchoredStream ω x a b) 2 (environmentLaw dfix) := by
  exact (((Lp.memLp (anchoredStreamEntry (dfix := dfix) b a x)).sub
    (Lp.memLp (anchoredStreamEntry a b x))).const_mul 2)

theorem ae_anchoredStream_properties :
    ∀ᵐ ω ∂environmentLaw dfix,
      (∀ x a b, anchoredStream ω x a b = -anchoredStream ω x b a) ∧
      (∀ x y a b, anchoredStream ω y a b-anchoredStream ω x a b =
        anchoredStream (translate x ω) (y-x) a b) ∧
      (∀ x a, ∑ j : Axis, (anchoredStream ω x a j-anchoredStream ω (x-unitVec j) a j) =
        -2*(drift ω x a : ℝ)) := by
  have hc := ae_all_iff.2 fun a : Axis => ae_all_iff.2 fun b : Axis =>
    ae_all_iff.2 fun x : Lattice => ae_all_iff.2 fun y : Lattice =>
      ae_anchoredStreamEntry_sub (dfix := dfix) a b x y
  have hr := ae_all_iff.2 fun a : Axis => ae_all_iff.2 fun x : Lattice =>
    ae_sum_anchoredStreamEntry_diff (dfix := dfix) a x
  filter_upwards [hc,hr] with ω hc hr
  refine ⟨fun x a b => by unfold anchoredStream; ring,fun x y a b => ?_,fun x a => ?_⟩
  · unfold anchoredStream
    linarith [hc a b x y,hc b a x y]
  · have h (j : Axis) : anchoredStream ω x a j-anchoredStream ω (x-unitVec j) a j =
        -2*(anchoredStreamEntry a j x ω-anchoredStreamEntry a j (x-unitVec j) ω) := by
      unfold anchoredStream
      rw [anchoredStreamEntry_ownAxis]
      ring
    rw [Finset.sum_congr rfl (fun j _ => h j),← Finset.mul_sum,hr a x]


theorem anchoredLp_zero' {ι : Type*} [Fintype ι] (j : ι) :
    anchoredLp (T := 2*Real.pi) j 0 = 0 := by
  have h := anchoredLp_sub (T := 2*Real.pi) j 0 0
  simpa using h.symm

theorem anchoredStreamEntry_zero (a b : Axis) :
    anchoredStreamEntry (dfix := dfix) a b 0 = 0 := by
  by_cases h : (a : ℕ) < dfix
  · by_cases hb : b ≠ a
    · have h0 : transversePart a (0:Lattice) = 0 := rfl
      have hz : multiplierField (⟨a,h⟩ : OrientedAxis dfix)
          (0 : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ a} (2*Real.pi))) = 0 := by
        have h := multiplierField_sub (i := (⟨a,h⟩ : OrientedAxis dfix))
          (T := 2*Real.pi) 0 0
        simpa using h
      simp [anchoredStreamEntry,h,hb,h0,anchoredLp_zero',hz]
    · simp [anchoredStreamEntry,h,hb]
  · simp [anchoredStreamEntry,h]

theorem ae_anchoredStream_origin :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ a b : Axis, anchoredStream ω 0 a b = 0 := by
  filter_upwards [Lp.coeFn_zero ℝ 2 (environmentLaw dfix)] with ω h a b
  simp only [anchoredStream,anchoredStreamEntry_zero,h,Pi.zero_apply,sub_self,mul_zero]

/-- The curl and the stationary-increment identity of Section 2.2 for the
actual full line environment, simultaneously over all lattice points. -/
theorem ae_fullStream_curl_stationary_increments :
    ∀ᵐ ω ∂environmentLaw dfix,
      (∀ x a b, anchoredStream ω x a b = -anchoredStream ω x b a) ∧
      (∀ x y a b, anchoredStream ω y a b-anchoredStream ω x a b =
        anchoredStream (translate x ω) (y-x) a b-anchoredStream (translate x ω) 0 a b) ∧
      (∀ x a, ∑ j : Axis, (anchoredStream ω x a j-anchoredStream ω (x-unitVec j) a j) =
        -2*(drift ω x a : ℝ)) := by
  have h0 := ae_all_iff.2 fun x : Lattice =>
    (measurePreserving_translate (dfix := dfix) x).quasiMeasurePreserving.ae
      (ae_anchoredStream_origin (dfix := dfix))
  filter_upwards [ae_anchoredStream_properties (dfix := dfix),h0] with ω h h0
  refine ⟨h.1,fun x y a b => ?_,h.2.2⟩
  rw [h.2.1 x y a b,h0 x a b,sub_zero]


open OrientedLines.Discrete

/-- The full divergence representation in Section 2.2 for the actual walk,
without the cutoff or a residual drift. -/
theorem ae_auxLatticeGenerator_full_stream :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ (ν : ℝ) (f : Site 3 → ℝ) (x : Site 3),
      auxLatticeGenerator ν ω f x =
        -(1/2)*adjDivFull (fun y i => ν*grad f y i+
          streamFull (anchoredStream ω) (grad f) y i) x := by
  filter_upwards [ae_fullStream_curl_stationary_increments (dfix := dfix)] with ω h
  intro ν f x
  have hv (y : Site 3) (i : Axis) :
      (drift ω (y+unit i) i : ℝ)/2 = (drift ω y i : ℝ)/2 := by
    have hh := drift_add_zsmul_unitVec ω y i 1
    simp [unit,unitVec] at hh ⊢
    exact hh
  have hc (y : Site 3) (i : Axis) :
      ∑ j : Axis, (anchoredStream ω y i j-anchoredStream ω (y-unit j) i j) =
        -4*((drift ω y i : ℝ)/2) := by
    change (∑ j : Axis, (anchoredStream ω y i j-anchoredStream ω (y-unitVec j) i j)) = _
    rw [h.2.2]
    ring
  rw [adjDivFull_alpha _ h.1 _ hv hc,auxLatticeGenerator_eq]
  rfl

/-- Its finite-cell version at every interior vertex. -/
theorem ae_auxLatticeGenerator_full_stream_interior :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ (U : Box 3) (ν : ℝ) (f : Site 3 → ℝ)
      (x : Site 3) (_ : x ∈ U.interior),
      auxLatticeGenerator ν ω f x =
        -(1/2)*U.adjDiv (ν • grad f + U.streamOp (anchoredStream ω) (grad f)) x := by
  filter_upwards [ae_fullStream_curl_stationary_increments (dfix := dfix)] with ω h
  intro U ν f x hx
  have hv (y : Site 3) (i : Axis) :
      (drift ω (y+unit i) i : ℝ)/2 = (drift ω y i : ℝ)/2 := by
    have hh := drift_add_zsmul_unitVec ω y i 1
    simp [unit,unitVec] at hh ⊢
    exact hh
  have hc (y : Site 3) (i : Axis) :
      ∑ j : Axis, (anchoredStream ω y i j-anchoredStream ω (y-unit j) i j) =
        -4*((drift ω y i : ℝ)/2) := by
    change (∑ j : Axis, (anchoredStream ω y i j-anchoredStream ω (y-unitVec j) i j)) = _
    rw [h.2.2]
    ring
  rw [U.adjDiv_alpha_interior hx _ h.1 _ hv hc,auxLatticeGenerator_eq]
  rfl

end OrientedLines
