module

public import OrientedLines.Model.StreamBoundary
public import OrientedLines.Model.DyadicStream

/-!
# Fourier representation of the stream on a band

We establish reality of the Fourier fields for symmetric cutoffs, construct the
multipliers for the full-lattice stream applied to a constant field, and verify
their band support. The single-band projection estimate therefore applies to
the actual Fourier stream whenever its divergence is zero.
-/

@[expose] public section

namespace OrientedLines.Analysis
open MeasureTheory Filter AddCircle
open scoped ENNReal NNReal
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ} [Fact (0<T)] {σ : ι → ℝ}

/-- For arbitrary positive diagonal coefficients the stream multiplier is a real
multiple of a derivative of the inverse symbol. -/
theorem cutLp_eq_gradient_inverseCutLp (K : Cutoff σ T) (j : ι) :
    cutLp K j = (-(σ j : ℂ)) •
      (charMul (Pi.single j 1) (inverseCutLp K)-inverseCutLp K) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (charMul (Pi.single j 1) (inverseCutLp K)) (inverseCutLp K),
    coeFn_charMul_single j (inverseCutLp K),
    (memLp_inverseCutMul K).coeFn_toLp,
    Lp.coeFn_smul (-(σ j:ℂ)) (charMul (Pi.single j 1) (inverseCutLp K)-inverseCutLp K),
    (memLp_cutMul _ K.measurableSet' K.bound_pos K.le_denom j 2).coeFn_toLp]
    with θ h₁ h₂ h₃ h₄ h₅
  rw [h₄,Pi.smul_apply,smul_eq_mul,h₁,Pi.sub_apply,h₂,inverseCutLp,h₃,cutLp,h₅]
  by_cases hθ : θ∈K.set
  · simp only [inverseCutMul,cutMul,Set.indicator_of_mem hθ]
    rw [div_eq_mul_inv]
    ring
  · simp [inverseCutMul,cutMul,Set.indicator_of_notMem hθ]

end OrientedLines.Analysis

namespace OrientedLines
open MeasureTheory Filter Finset Analysis Discrete
open scoped ENNReal NNReal
variable {dfix : ℕ}
local notation "H" => Lp ℂ 2 (environmentLaw dfix)
local notation "μ" => environmentLaw dfix
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem ae_im_complexLp_smul_real (c : ℝ) (f : H)
    (hf : ∀ᵐ ω ∂μ,(f ω).im=0) :
    ∀ᵐ ω ∂μ, (((c:ℂ) • f) ω).im=0 := by
  filter_upwards [Lp.coeFn_smul (c:ℂ) f,hf] with ω h₁ h₂
  rw [h₁,Pi.smul_apply,smul_eq_mul,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,h₂]
  ring

theorem ae_im_complexLp_sub (f g : H)
    (hf : ∀ᵐ ω ∂μ,(f ω).im=0) (hg : ∀ᵐ ω ∂μ,(g ω).im=0) :
    ∀ᵐ ω ∂μ, ((f-g) ω).im=0 := by
  filter_upwards [Lp.coeFn_sub f g,hf,hg] with ω h₁ h₂ h₃
  rw [h₁,Pi.sub_apply,Complex.sub_im,h₂,h₃,sub_zero]

theorem ae_im_complexLp_add (f g : H)
    (hf : ∀ᵐ ω ∂μ,(f ω).im=0) (hg : ∀ᵐ ω ∂μ,(g ω).im=0) :
    ∀ᵐ ω ∂μ, ((f+g) ω).im=0 := by
  filter_upwards [Lp.coeFn_add f g,hf,hg] with ω h₁ h₂ h₃
  rw [h₁,Pi.add_apply,Complex.add_im,h₂,h₃,add_zero]

theorem ae_im_multiplierField_cutLp {T : ℝ} [Fact (0<T)] (i : OrientedAxis dfix)
    {σ : {j : Axis // j≠i.1} → ℝ} (K : Cutoff σ T)
    (hK : ∀ θ,-θ∈K.set ↔ θ∈K.set) (j : {j : Axis // j≠i.1}) :
    ∀ᵐ ω ∂μ,(multiplierField i (cutLp K j) ω).im=0 := by
  rw [cutLp_eq_gradient_inverseCutLp,multiplierField_smul,
    ← transversePart_unitVec_of_ne j.2,← fieldGrad_multiplierField]
  have h : ∀ᵐ ω ∂μ, (multiplierField i (inverseCutLp K) ω).im=0 :=
    ae_im_sliceField_eq_zero _ (inverseCutLp_coeff_im_eq_zero K hK)
  simpa only [Complex.ofReal_neg] using
    ae_im_complexLp_smul_real (-σ j) (fieldGrad j.1 (multiplierField i (inverseCutLp K)))
      (ae_im_fieldGrad_eq_zero j.1 _ h)

theorem ae_im_lineAnnulusMultipliers (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) {r : ℝ} (hr : 0<r) (R : ℝ) (i : OrientedAxis dfix)
    (j : {j : Axis // j≠i.1}) :
    ∀ᵐ ω ∂μ,(multiplierField i (lineAnnulusMultipliers σ hσ hr R i j) ω).im=0 := by
  apply ae_im_multiplierField_cutLp
  intro θ
  simp [annulusCutoff_set,Pi.neg_apply]

theorem ae_im_lineCutoffMultipliers (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) {r : ℝ} (hr : 0<r) (i : OrientedAxis dfix)
    (j : {j : Axis // j≠i.1}) :
    ∀ᵐ ω ∂μ,(multiplierField i (lineCutoffMultipliers σ hσ hr i j) ω).im=0 := by
  apply ae_im_multiplierField_cutLp
  exact ballComplCutoff_neg_mem (hσ i) hr

local notation "M" => TransverseLp
local notation "L" => EnvL2 dfix

/-- The contribution of one oriented family to the entry (U_{kl}). -/
noncomputable def familyStreamEntry (m : StreamMultipliers dfix (2*Real.pi))
    (a : OrientedAxis dfix) (k l : Axis) : M a :=
    if k=a.1 then if h : l≠a.1 then m a ⟨l,h⟩ else 0 else 0

noncomputable def familyStreamCoeff (m : StreamMultipliers dfix (2*Real.pi))
    (a : OrientedAxis dfix) (k l : Axis) : M a :=
    (2:ℂ) • (familyStreamEntry m a l k-familyStreamEntry m a k l)

noncomputable def complexStreamLp (m : StreamMultipliers dfix (2*Real.pi)) (k l : Axis) : H :=
    ∑ a,multiplierField a (familyStreamCoeff m a k l)

theorem multiplierField_zero_fixed (a : OrientedAxis dfix) : multiplierField a (0:M a)=0 :=
  (multiplierFieldHom a (2*Real.pi)).map_zero

theorem sum_familyStreamEntry_eq (m : StreamMultipliers dfix (2*Real.pi)) (k l : Axis) :
    (∑ a,multiplierField a (familyStreamEntry m a k l)) =
      if hk : (k:ℕ)<dfix then if hl : l≠k then multiplierField ⟨k,hk⟩ (m ⟨k,hk⟩ ⟨l,hl⟩) else 0 else 0 := by
  classical
  by_cases hk : (k:ℕ)<dfix
  · by_cases hl : l≠k
    · rw [dif_pos hk,dif_pos hl,Finset.sum_eq_single (⟨k,hk⟩ : OrientedAxis dfix)]
      · simp [familyStreamEntry,hl]
      · intro a _ ha
        have hka : k≠a.1 := fun h=>ha (Subtype.ext h.symm)
        simp [familyStreamEntry,hka,multiplierField_zero_fixed]
      · simp
    · rw [dif_pos hk,dif_neg hl]
      apply Finset.sum_eq_zero
      intro a _
      by_cases hka : k=a.1
      · simp [familyStreamEntry,hka,show l=a.1 from (not_ne_iff.mp hl).trans hka,multiplierField_zero_fixed]
      · simp [familyStreamEntry,hka,multiplierField_zero_fixed]
  · rw [dif_neg hk]
    exact Finset.sum_eq_zero fun a _=>by
      have hka : k≠a.1 := fun h=>hk (h ▸ a.2)
      simp [familyStreamEntry,hka,multiplierField_zero_fixed]

theorem ae_re_sum_familyStreamEntry (m : StreamMultipliers dfix (2*Real.pi)) (k l : Axis) :
    realPartLp (∑ a,multiplierField a (familyStreamEntry m a k l)) =ᵐ[μ]
      streamEntry' (fun a j=>multiplierField a (m a j)) k l := by
  rw [sum_familyStreamEntry_eq]
  unfold streamEntry'
  split_ifs with hk hl
  · exact coeFn_realPartLp _
  · rw [map_zero]; exact Lp.coeFn_zero ℝ 2 μ
  · rw [map_zero]; exact Lp.coeFn_zero ℝ 2 μ

theorem realPartLp_real_smul (c : ℝ) (f : H) :
    realPartLp ((c:ℂ) • f) = c • realPartLp f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_realPartLp ((c:ℂ) • f),Lp.coeFn_smul (c:ℂ) f,
    Lp.coeFn_smul c (realPartLp f),coeFn_realPartLp f] with ω h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    h₃,Pi.smul_apply,h₄,smul_eq_mul]
  ring

theorem ae_realPartLp_complexStreamLp (m : StreamMultipliers dfix (2*Real.pi)) (k l : Axis) :
    realPartLp (complexStreamLp m k l) =ᵐ[μ]
      streamCoeff (fun a j=>multiplierField a (m a j)) k l := by
  unfold complexStreamLp
  simp_rw [familyStreamCoeff,multiplierField_smul,multiplierField_sub]
  rw [← Finset.smul_sum,Finset.sum_sub_distrib]
  have he : realPartLp ((2:ℂ) • ((∑ a,multiplierField a (familyStreamEntry m a l k))-
      (∑ a,multiplierField a (familyStreamEntry m a k l)))) =
      (2:ℝ) • (realPartLp (∑ a,multiplierField a (familyStreamEntry m a l k))-
        realPartLp (∑ a,multiplierField a (familyStreamEntry m a k l))) := by
    rw [← show ((2:ℝ):ℂ)=2 by norm_num,realPartLp_real_smul,map_sub]
  rw [he]
  filter_upwards [Lp.coeFn_smul (2:ℝ) (realPartLp (∑ a,multiplierField a (familyStreamEntry m a l k))-
    realPartLp (∑ a,multiplierField a (familyStreamEntry m a k l))),
    Lp.coeFn_sub (realPartLp (∑ a,multiplierField a (familyStreamEntry m a l k)))
      (realPartLp (∑ a,multiplierField a (familyStreamEntry m a k l))),
    ae_re_sum_familyStreamEntry m l k,ae_re_sum_familyStreamEntry m k l] with ω h₁ h₂ h₃ h₄
  rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄]
  rfl

theorem ae_realPartLp_translate_complexStreamLp (m : StreamMultipliers dfix (2*Real.pi))
    (x : Lattice) (k l : Axis) :
    transLp x (realPartLp (complexStreamLp m k l)) =ᵐ[μ]
      fun ω=>stationaryPlaquette (streamCoeff (fun a j=>multiplierField a (m a j))) ω x k l :=
  (coeFn_transLp x _).trans ((measurePreserving_translate x).quasiMeasurePreserving.ae
      (ae_realPartLp_complexStreamLp m k l))

noncomputable def fullStreamMultiplier (m : StreamMultipliers dfix (2*Real.pi))
    (p : Axis → ℝ) (k : Axis) (a : OrientedAxis dfix) : M a :=
    ∑ l, (((p l/2:ℝ):ℂ)) • (familyStreamCoeff m a k l+
      charMul (transversePart a.1 (-unitVec l)) (familyStreamCoeff m a k l))

noncomputable def fullStreamLp (m : StreamMultipliers dfix (2*Real.pi)) (p : Axis → ℝ) (k : Axis) : L :=
    realPartLp (∑ a,multiplierField a (fullStreamMultiplier m p k a))

theorem sum_fullStreamMultiplier_eq (m : StreamMultipliers dfix (2*Real.pi))
    (p : Axis → ℝ) (k : Axis) :
    (∑ a,multiplierField a (fullStreamMultiplier m p k a)) =
      ∑ l, (((p l/2:ℝ):ℂ)) • (complexStreamLp m k l+
        translateLpC (-unitVec l) (complexStreamLp m k l)) := by
  simp_rw [fullStreamMultiplier,multiplierField_sum,multiplierField_smul,multiplierField_add,
    ← translateLpC_multiplierField]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.smul_sum,Finset.sum_add_distrib,← map_sum]
  rfl

theorem fullStreamLp_eq (m : StreamMultipliers dfix (2*Real.pi)) (p : Axis → ℝ) (k : Axis) :
    fullStreamLp m p k =
      ∑ l,(p l/2) • (realPartLp (complexStreamLp m k l)+transLp (-unitVec l) (realPartLp (complexStreamLp m k l))) := by
  rw [fullStreamLp,sum_fullStreamMultiplier_eq,map_sum]
  simp_rw [realPartLp_real_smul,map_add,realPartLp_translate]

theorem ae_fullStreamLp (m : StreamMultipliers dfix (2*Real.pi)) (p : Axis → ℝ)
    (x : Lattice) (k : Axis) :
    transLp x (fullStreamLp m p k) =ᵐ[μ]
      fun ω=>streamFull (stationaryPlaquette (streamCoeff (fun a j=>multiplierField a (m a j))) ω) (constField p) x k := by
  rw [fullStreamLp_eq,map_sum]
  simp_rw [map_smul,map_add,transLp_transLp]
  have hh (l : Axis) :
      (p l/2) • (transLp x (realPartLp (complexStreamLp m k l))+
        transLp (-unitVec l+x) (realPartLp (complexStreamLp m k l))) =ᵐ[μ]
      fun ω=>(p l/2)*(stationaryPlaquette (streamCoeff (fun a j=>multiplierField a (m a j))) ω x k l+
        stationaryPlaquette (streamCoeff (fun a j=>multiplierField a (m a j))) ω (x-unit l) k l) := by
    filter_upwards [Lp.coeFn_smul (p l/2) (transLp x (realPartLp (complexStreamLp m k l))+
        transLp (-unitVec l+x) (realPartLp (complexStreamLp m k l))),
      Lp.coeFn_add (transLp x (realPartLp (complexStreamLp m k l)))
        (transLp (-unitVec l+x) (realPartLp (complexStreamLp m k l))),
      ae_realPartLp_translate_complexStreamLp m x k l,ae_realPartLp_translate_complexStreamLp m (-unitVec l+x) k l]
      with ω h₁ h₂ h₃ h₄
    rw [h₁,Pi.smul_apply,h₂,Pi.add_apply,h₃,h₄,show -unitVec l+x=x-unit l by change -unitVec l+x=x-unitVec l; abel]
    rfl
  filter_upwards [ae_coeFn_sum univ (fun l=>(p l/2) • (transLp x (realPartLp (complexStreamLp m k l))+
    transLp (-unitVec l+x) (realPartLp (complexStreamLp m k l)))),ae_all_iff.2 hh] with ω h₁ h₂
  rw [h₁,streamFull_constField_eq_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [h₂ l]
  ring


/-- The support condition for the transverse multiplier on a band of scale `ρ`. -/
def supportedOnBand (ρ : ℝ) {a : OrientedAxis dfix} (u : M a) : Prop :=
    ∀ᵐ θ ∂torusMeasure {j : Axis // j≠a.1} (2*Real.pi),
      u θ≠0 → ρ⁻¹≤torusRadius θ ∧ (ρ=1 ∨ torusRadius θ≤2/ρ)

theorem supportedOnBand_zero (ρ : ℝ) (a : OrientedAxis dfix) :
    supportedOnBand ρ (0:M a) := by
  filter_upwards [Lp.coeFn_zero ℂ 2 (torusMeasure {j : Axis // j≠a.1} (2*Real.pi))]
    with θ hθ
  simp

theorem supportedOnBand_add {ρ : ℝ} {a : OrientedAxis dfix} {u v : M a}
    (hu : supportedOnBand ρ u) (hv : supportedOnBand ρ v) : supportedOnBand ρ (u+v) := by
  filter_upwards [Lp.coeFn_add u v,hu,hv] with θ h₁ h₂ h₃ hn
  by_cases h : ρ⁻¹≤torusRadius θ ∧ (ρ=1 ∨ torusRadius θ≤2/ρ)
  · exact h
  · have hu₀ : u θ=0 := by by_contra! hne; exact h (h₂ hne)
    have hv₀ : v θ=0 := by by_contra! hne; exact h (h₃ hne)
    exact False.elim (hn (by rw [h₁,Pi.add_apply,hu₀,hv₀,add_zero]))

theorem supportedOnBand_sub {ρ : ℝ} {a : OrientedAxis dfix} {u v : M a}
    (hu : supportedOnBand ρ u) (hv : supportedOnBand ρ v) : supportedOnBand ρ (u-v) := by
  filter_upwards [Lp.coeFn_sub u v,hu,hv] with θ h₁ h₂ h₃ hn
  by_cases h : ρ⁻¹≤torusRadius θ ∧ (ρ=1 ∨ torusRadius θ≤2/ρ)
  · exact h
  · have hu₀ : u θ=0 := by by_contra! hne; exact h (h₂ hne)
    have hv₀ : v θ=0 := by by_contra! hne; exact h (h₃ hne)
    exact False.elim (hn (by rw [h₁,Pi.sub_apply,hu₀,hv₀,sub_zero]))

theorem supportedOnBand_smul {ρ : ℝ} {a : OrientedAxis dfix} {u : M a}
    (c : ℂ) (hu : supportedOnBand ρ u) : supportedOnBand ρ (c • u) := by
  filter_upwards [Lp.coeFn_smul c u,hu] with θ h₁ h₂ hn
  apply h₂
  intro he
  exact hn (by rw [h₁,Pi.smul_apply,he,smul_zero])

theorem supportedOnBand_charMul {ρ : ℝ} {a : OrientedAxis dfix} {u : M a}
    (z : {j : Axis // j≠a.1}→ℤ) (hu : supportedOnBand ρ u) : supportedOnBand ρ (charMul z u) := by
  filter_upwards [coeFn_charMul z u,hu] with θ h₁ h₂ hn
  apply h₂
  intro he
  exact hn (by rw [h₁,he,mul_zero])

theorem supportedOnBand_sum {ρ : ℝ} {a : OrientedAxis dfix} {J : Type*}
    (s : Finset J) (u : J → M a) (hu : ∀ j∈s,supportedOnBand ρ (u j)) :
    supportedOnBand ρ (∑ j∈s,u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportedOnBand_zero ρ a
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact supportedOnBand_add (hu j (mem_insert_self j s)) (ih fun l hl=>hu l (mem_insert_of_mem hl))

theorem supportedOnBand_familyStreamEntry {ρ : ℝ} (m : StreamMultipliers dfix (2*Real.pi))
    (hm : ∀ a j,supportedOnBand ρ (m a j)) (a : OrientedAxis dfix) (k l : Axis) :
    supportedOnBand ρ (familyStreamEntry m a k l) := by
  unfold familyStreamEntry
  split_ifs
  · exact hm _ _
  · exact supportedOnBand_zero ρ a
  · exact supportedOnBand_zero ρ a

theorem supportedOnBand_familyStreamCoeff {ρ : ℝ} (m : StreamMultipliers dfix (2*Real.pi))
    (hm : ∀ a j,supportedOnBand ρ (m a j)) (a : OrientedAxis dfix) (k l : Axis) :
    supportedOnBand ρ (familyStreamCoeff m a k l) :=
  supportedOnBand_smul 2 (supportedOnBand_sub (supportedOnBand_familyStreamEntry m hm a l k)
    (supportedOnBand_familyStreamEntry m hm a k l))

theorem supportedOnBand_fullStreamMultiplier {ρ : ℝ} (m : StreamMultipliers dfix (2*Real.pi))
    (hm : ∀ a j,supportedOnBand ρ (m a j)) (p : Axis → ℝ) (k : Axis) (a : OrientedAxis dfix) :
    supportedOnBand ρ (fullStreamMultiplier m p k a) := by
  unfold fullStreamMultiplier
  exact supportedOnBand_sum univ _ fun l _=>supportedOnBand_smul _
    (supportedOnBand_add (supportedOnBand_familyStreamCoeff m hm a k l)
      (supportedOnBand_charMul _ (supportedOnBand_familyStreamCoeff m hm a k l)))

theorem ae_im_familyStreamEntry_field (m : StreamMultipliers dfix (2*Real.pi))
    (hm : ∀ a j, ∀ᵐ ω ∂μ,(multiplierField a (m a j) ω).im=0)
    (a : OrientedAxis dfix) (k l : Axis) :
    ∀ᵐ ω ∂μ,(multiplierField a (familyStreamEntry m a k l) ω).im=0 := by
  unfold familyStreamEntry
  split_ifs
  · exact hm _ _
  all_goals
    rw [multiplierField_zero_fixed]
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with ω hω
    simp

theorem ae_im_complexStreamLp (m : StreamMultipliers dfix (2*Real.pi))
    (hm : ∀ a j, ∀ᵐ ω ∂μ,(multiplierField a (m a j) ω).im=0) (k l : Axis) :
    ∀ᵐ ω ∂μ,(complexStreamLp m k l ω).im=0 := by
  apply ae_im_sum_eq_zero
  intro a _
  rw [familyStreamCoeff,multiplierField_smul,multiplierField_sub]
  simpa only [Complex.ofReal_ofNat] using ae_im_complexLp_smul_real 2 _
    (ae_im_complexLp_sub _ _ (ae_im_familyStreamEntry_field m hm a l k) (ae_im_familyStreamEntry_field m hm a k l))

theorem ae_im_sum_fullStreamMultiplier (m : StreamMultipliers dfix (2*Real.pi))
    (hm : ∀ a j, ∀ᵐ ω ∂μ,(multiplierField a (m a j) ω).im=0) (p : Axis → ℝ) (k : Axis) :
    ∀ᵐ ω ∂μ, ((∑ a,multiplierField a (fullStreamMultiplier m p k a)) ω).im=0 := by
  rw [sum_fullStreamMultiplier_eq]
  apply ae_im_sum_eq_zero
  intro l _
  exact ae_im_complexLp_smul_real _ _ (ae_im_complexLp_add _ _
    (ae_im_complexStreamLp m hm k l)
    (ae_im_translateLpC _ _ (ae_im_complexStreamLp m hm k l)))

theorem supportedOnBand_cutLp {ρ : ℝ} {a : OrientedAxis dfix}
    {σ : {j : Axis // j≠a.1} → ℝ} (K : Cutoff σ (2*Real.pi)) (j : {j : Axis // j≠a.1})
    (hK : ∀ θ∈K.set,ρ⁻¹≤torusRadius θ ∧ (ρ=1 ∨ torusRadius θ≤2/ρ)) :
    supportedOnBand ρ (cutLp K j) := by
  filter_upwards [(memLp_cutMul _ K.measurableSet' K.bound_pos K.le_denom j 2).coeFn_toLp]
    with θ hθ hn
  apply hK
  by_contra! h
  exact hn (by rw [cutLp,hθ]; simp [cutMul,h])

theorem supportedOnBand_lineCutoffMultipliers_one
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ) (hσ : ∀ i j,0<σ i j)
    (a : OrientedAxis dfix) (j : {j : Axis // j≠a.1}) :
    supportedOnBand 1 (lineCutoffMultipliers σ hσ (show 0<(1:ℝ) by norm_num) a j) := by
  apply supportedOnBand_cutLp
  intro θ hθ
  rw [ballComplCutoff_set] at hθ
  have hh : 1≤torusRadius θ := by
    have h : (1:ℝ)^2≤torusRadius θ^2 := by rw [torusRadius_sq]; exact hθ
    exact (sq_le_sq₀ zero_le_one (torusRadius_nonneg θ)).mp h
  exact ⟨by simpa using hh,Or.inl rfl⟩

theorem supportedOnBand_lineAnnulusMultipliers
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ) (hσ : ∀ i j,0<σ i j)
    (ρ : ℝ) (hρ : 0<ρ) (a : OrientedAxis dfix) (j : {j : Axis // j≠a.1}) :
    supportedOnBand ρ (lineAnnulusMultipliers σ hσ (inv_pos.mpr hρ) (2/ρ) a j) := by
  apply supportedOnBand_cutLp
  intro θ hθ
  rw [annulusCutoff_set] at hθ
  change (ρ⁻¹)^2 < (∑ l,‖θ l‖^2) ∧ (∑ l,‖θ l‖^2)≤(2/ρ)^2 at hθ
  rw [← torusRadius_sq] at hθ
  exact ⟨(sq_le_sq₀ (by positivity) (torusRadius_nonneg _)).mp hθ.1.le,
    Or.inr ((sq_le_sq₀ (torusRadius_nonneg _) (by positivity)).mp hθ.2)⟩


/-- The stationary plaquette coefficients of the Fourier stream. -/
noncomputable def multiplierPlaquette (m : StreamMultipliers dfix (2*Real.pi))
    (ω : Environment dfix) : Site 3 → Axis → Axis → ℝ :=
    stationaryPlaquette (streamCoeff (fun a j=>multiplierField a (m a j))) ω

theorem multiplierPlaquette_antisymm (m : StreamMultipliers dfix (2*Real.pi))
    (ω : Environment dfix) (x : Site 3) (i j : Axis) :
    multiplierPlaquette m ω x i j = -multiplierPlaquette m ω x j i := by
  unfold multiplierPlaquette stationaryPlaquette streamCoeff
  ring

theorem memLp_multiplierPlaquette (m : StreamMultipliers dfix (2*Real.pi)) (x : Site 3) (i j : Axis) :
    MemLp (fun ω=>multiplierPlaquette m ω x i j) 2 μ :=
  (memLp_congr_ae (ae_lineField_streamLineCoeffs m x i j)).mp (Lp.memLp _)

theorem integral_multiplierPlaquette_sq_stationary (m : StreamMultipliers dfix (2*Real.pi))
    (x : Site 3) (i j : Axis) :
    (∫ ω,(multiplierPlaquette m ω x i j)^2 ∂μ)=∫ ω,(multiplierPlaquette m ω 0 i j)^2 ∂μ := by
  unfold multiplierPlaquette
  rw [integral_stationaryPlaquette_sq,integral_stationaryPlaquette_sq,
    norm_sq_streamLineCoeffs_eq,norm_sq_streamLineCoeffs_eq]

theorem ae_streamFull_multiplierPlaquette (m : StreamMultipliers dfix (2*Real.pi))
    (p : Axis → ℝ) (x : Lattice) (k : Axis) :
    (fun ω=>streamFull (multiplierPlaquette m ω) (constField p) x k)=ᵐ[μ]
      fun ω=>fullStreamLp m p k (translate x ω) :=
  (ae_fullStreamLp m p x k).symm.trans (coeFn_transLp x _)

theorem sum_adjGradientLp_fullStreamLp_eq_zero (m : StreamMultipliers dfix (2*Real.pi))
    (p : Axis → ℝ)
    (hdiv : ∀ᵐ ω ∂μ, adjDivFull (streamFull (multiplierPlaquette m ω) (constField p)) 0=0) :
    (∑ j,adjGradientLp j (fullStreamLp m p j))=0 := by
  apply Lp.ext
  have hterm (j : Axis) : adjGradientLp j (fullStreamLp m p j) =ᵐ[μ]
      fun ω=>streamFull (multiplierPlaquette m ω) (constField p) (0-unit j) j-
        streamFull (multiplierPlaquette m ω) (constField p) 0 j := by
    unfold adjGradientLp
    have h₀ := ae_fullStreamLp m p 0 j
    rw [transLp_zero] at h₀
    filter_upwards [Lp.coeFn_sub (transLp (-unitVec j) (fullStreamLp m p j)) (fullStreamLp m p j),
      ae_fullStreamLp m p (-unitVec j) j,h₀] with ω h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃,zero_sub]
    rfl
  filter_upwards [ae_coeFn_sum univ (fun j=>adjGradientLp j (fullStreamLp m p j)),
    ae_all_iff.2 hterm,hdiv,Lp.coeFn_zero ℝ 2 μ] with ω h₁ h₂ h₃ h₄
  rw [h₁,h₄]
  simpa only [Pi.zero_apply,adjDivFull,Finset.sum_congr rfl (fun j _=>h₂ j)] using h₃

/-- The single-band projection estimate for the actual Fourier stream; only the
band support, reality of the individual Fourier fields, and divergence condition
are required. -/
theorem exists_multiplierPlaquette_band_projection_constant :
    ∃ C : ℝ, 0≤C ∧ ∀ (U : Box 3) (n ρ : ℕ), (∀ i,U.size i=n) → 0<n → 0<ρ →
      ∀ (m : StreamMultipliers dfix (2*Real.pi)) (p : Axis → ℝ),
      (∀ a j,supportedOnBand (ρ:ℝ) (m a j)) →
      (∀ a j, ∀ᵐ ω ∂μ,(multiplierField a (m a j) ω).im=0) →
      (∀ᵐ ω ∂μ,adjDivFull (streamFull (multiplierPlaquette m ω) (constField p)) 0=0) →
      (∫ ω, ‖U.gradientProjection (U.weightedEdgeRestrict
        (U.streamOp (multiplierPlaquette m ω) (constField p)))‖^2 ∂μ)≤
        C*(ρ:ℝ)/(n:ℝ)*∑ i,∑ j,(p j)^2*(∫ ω,(multiplierPlaquette m ω 0 i j)^2 ∂μ) := by
  obtain ⟨C,hC,h⟩ := exists_streamOp_band_projection_constant (dfix:=dfix)
  refine ⟨C,hC,fun U n ρ hn hn₀ hρ m p hm hreal hdiv=>?_⟩
  apply h U n ρ hn hn₀ hρ (multiplierPlaquette m) (multiplierPlaquette_antisymm m)
    (memLp_multiplierPlaquette m) (integral_multiplierPlaquette_sq_stationary m) p
    (fullStreamLp m p) (ae_streamFull_multiplierPlaquette m p) (fullStreamMultiplier m p)
  · intro k a
    have hh : supportedOnBand (ρ:ℝ) (fullStreamMultiplier m p k a) :=
      supportedOnBand_fullStreamMultiplier m hm p k a
    exact hh.mono fun θ hθ hn=>by
      obtain ⟨h₁,h₂⟩ := hθ hn
      exact ⟨h₁,h₂.imp (fun h=>by exact_mod_cast h) id⟩
  · exact ae_im_sum_fullStreamMultiplier m hreal p
  · intro k; rfl
  · exact sum_adjGradientLp_fullStreamLp_eq_zero m p hdiv


end OrientedLines
