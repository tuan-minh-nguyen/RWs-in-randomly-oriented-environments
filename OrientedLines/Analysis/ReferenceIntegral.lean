module

public import OrientedLines.Analysis.FourierEnergy
public import OrientedLines.Analysis.TrigIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import OrientedLines.Analysis.RadialIntegral

/-! # The anisotropic lattice integral in Lemma 4.6 -/

@[expose] public section
open MeasureTheory Set Real
namespace OrientedLines.Analysis

/-- The symbol of the transverse lattice Laplacian in two real variables. -/
noncomputable def weightedSymbol (a b x y : ℝ) : ℝ :=
  a*(1-Real.cos x)+b*(1-Real.cos y)

private theorem weighted_cos_error {x s : ℝ} (hx : x^2 ≤ s) (hs : s ≤ 1) :
    x^2-2*(1-Real.cos x) ≤ s*x^2/4 := by
  have hx' : |x| ≤ 1 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have hh := (abs_le.mp (Real.cos_bound hx')).2
  rw [show |x|^4 = x^4 by rw [← abs_pow,abs_of_nonneg (by positivity)]] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hx (sq_nonneg x),show 0 ≤ x^4 by positivity]

/-- The error is controlled by a radial factor times the reciprocal
quadratic form, uniformly in the two positive weights. -/
theorem inv_weightedSymbol_bounds {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 0 < x^2+y^2) (h' : x^2+y^2 ≤ 1) :
    let Q := a*x^2+b*y^2
    let L := weightedSymbol a b x y
    2*Q⁻¹ ≤ L⁻¹ ∧ L⁻¹ ≤ 2*Q⁻¹+(x^2+y^2)*Q⁻¹ := by
  intro Q L
  have hQ : 0 < Q := by
    have hm := mul_pos (lt_min ha hb) h
    unfold Q
    linarith only [hm,mul_le_mul_of_nonneg_right (min_le_left a b) (sq_nonneg x),
      mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg y)]
  have hu : 2*L ≤ Q := by
    unfold L weightedSymbol Q
    linarith only [mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=x)) ha.le,
      mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=y)) hb.le]
  have he : Q-2*L ≤ (x^2+y^2)*(Q/4) := by
    have hx := weighted_cos_error (le_add_of_nonneg_right (sq_nonneg y)) h'
    have hy := weighted_cos_error (le_add_of_nonneg_left (sq_nonneg x)) h'
    unfold L weightedSymbol Q
    linarith only [mul_le_mul_of_nonneg_left hx ha.le,mul_le_mul_of_nonneg_left hy hb.le]
  have hl : Q/4 ≤ L := by
    linarith only [he,hQ,mul_le_of_le_one_left (by positivity : 0 ≤ Q/4) h']
  have hp : 0 < L := by linarith
  have hd := he.trans (mul_le_mul_of_nonneg_left hl h.le)
  constructor
  · field_simp
    linarith only [hu]
  · rw [← add_mul]
    field_simp
    linarith only [hd]

/-- The sharp leading logarithm on a planar annulus. The remainder
retains the factor 1/√(ab), including for very unequal weights. -/
theorem weightedSymbol_integral_bounds {a b r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hR : r ≤ R) (hR' : R ≤ 1) :
    let A := {p : ℝ × ℝ | p.1^2+p.2^2 ∈ Icc (r^2) (R^2)}
    let I := ∫ p in A, (weightedSymbol a b p.1 p.2)⁻¹
    let c := 2*Real.pi/Real.sqrt (a*b)
    0 ≤ I-2*Real.log (R/r)*c ∧ I-2*Real.log (R/r)*c ≤ R^2/2*c := by
  intro A I c
  let Q := fun p : ℝ × ℝ => (a*p.1^2+b*p.2^2)⁻¹
  let F := fun p : ℝ × ℝ => (weightedSymbol a b p.1 p.2)⁻¹
  let H := fun p : ℝ × ℝ => (p.1^2+p.2^2)*Q p
  have hA : MeasurableSet A :=
    (measurable_fst.pow_const 2 |>.add (measurable_snd.pow_const 2)) measurableSet_Icc
  have hiQ : IntegrableOn Q A := (integrable_indicator_iff hA).mp
    (integrable_anisotropic_annulus ha hb hr hR)
  have hQ (p : ℝ × ℝ) : 0 ≤ Q p := by unfold Q; positivity
  have hrad (p : ℝ × ℝ) (hp : p ∈ A) : p.1^2+p.2^2 ≤ 1 :=
    hp.2.trans (by nlinarith : R^2 ≤ 1)
  have hiH : IntegrableOn H A := by
    refine hiQ.mono' (by unfold H Q; fun_prop) ?_
    filter_upwards [ae_restrict_mem hA] with p hp
    have hH : 0 ≤ H p := mul_nonneg (by positivity) (hQ p)
    rw [Real.norm_eq_abs,abs_of_nonneg hH]
    exact mul_le_of_le_one_left (hQ p) (hrad p hp)
  have hcmp (p : ℝ × ℝ) (hp : p ∈ A) : 2*Q p ≤ F p ∧ F p ≤ 2*Q p+H p :=
    inv_weightedSymbol_bounds ha hb ((sq_pos_of_pos hr).trans_le hp.1) (hrad p hp)
  have hiU := (hiQ.const_mul (2:ℝ)).add hiH
  have hiF : IntegrableOn F A := by
    refine hiU.mono' (by unfold F weightedSymbol; fun_prop) ?_
    filter_upwards [ae_restrict_mem hA] with p hp
    have hF : 0 ≤ F p := (mul_nonneg (by norm_num) (hQ p)).trans (hcmp p hp).1
    rw [Real.norm_eq_abs,abs_of_nonneg hF]
    exact (hcmp p hp).2
  have h₁ := setIntegral_mono_on (hiQ.const_mul (2:ℝ)) hiF hA fun p hp => (hcmp p hp).1
  have h₂ := setIntegral_mono_on hiF hiU hA fun p hp => (hcmp p hp).2
  have heQ : (∫ p in A, Q p) = Real.log (R/r)*c := integral_inv_anisotropic_annulus ha hb hr hR
  have heH : (∫ p in A, H p) = (R^2-r^2)/2*c :=
    integral_radius_sq_inv_anisotropic_annulus ha hb hr hR
  change (∫ p in A, 2*Q p) ≤ I at h₁
  change I ≤ ∫ p in A, 2*Q p+H p at h₂
  rw [integral_const_mul,heQ] at h₁
  rw [integral_add (hiQ.const_mul _) hiH,integral_const_mul,heQ,heH] at h₂
  have hc : 0 ≤ c := by unfold c; positivity
  constructor
  · linarith only [h₁]
  · linarith only [h₂,mul_nonneg (sq_nonneg r) hc]


local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {ι : Type*} [Fintype ι] {σ : ι → ℝ} {r R : ℝ}

/-- The integral of 1/λ on the transverse torus. In the multiplier
definitions the denominator is twice the lattice symbol λ. -/
noncomputable def referenceIntegral (hσ : ∀ j, 0 < σ j) (hr : 0 < r) (R : ℝ) : ℝ :=
  ∫ θ in (annulusCutoff hσ hr R).set, 2/denom σ θ ∂torusMeasure ι (2*Real.pi)

theorem referenceIntegral_plane (e : Fin 2 ≃ ι) (hσ : ∀ j, 0 < σ j)
    (hr : 0 < r) (hR : r ≤ R) (hR' : R ≤ 1) :
    (2*Real.pi)^2 * referenceIntegral hσ hr R =
    ∫ p in {p : ℝ × ℝ | p.1^2+p.2^2 ∈ Icc (r^2) (R^2)},
      (weightedSymbol (σ (e 0)) (σ (e 1)) p.1 p.2)⁻¹ := by
  classical
  have hι : Fintype.card ι = 2 := by rw [← Fintype.card_congr e,Fintype.card_fin]
  let E : (ι → ℝ) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) e.symm).trans (MeasurableEquiv.piFinTwo (fun _ => ℝ))
  have hE : MeasurePreserving E volume volume :=
    (volume_preserving_piFinTwo (fun _ => ℝ)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => ℝ) e.symm)
  have hE1 (x : ι → ℝ) : (E x).1 = x (e 0) := by simp [E,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft]
  have hE2 (x : ι → ℝ) : (E x).2 = x (e 1) := by simp [E,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft]
  let A := {p : ℝ × ℝ | p.1^2+p.2^2 ∈ Icc (r^2) (R^2)}
  let G := A.indicator (fun p => (weightedSymbol (σ (e 0)) (σ (e 1)) p.1 p.2)⁻¹)
  have hA : MeasurableSet A :=
    (measurable_fst.pow_const 2 |>.add (measurable_snd.pow_const 2)) measurableSet_Icc
  let Q := Set.univ.pi (fun _ : ι => Ioc (-Real.pi) Real.pi)
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  let K := annulusCutoff hσ hr R
  let F := K.set.indicator (fun θ => 2/denom σ θ)
  have hF : Measurable F := (measurable_const.div (continuous_denom _).measurable).indicator K.measurableSet'
  have hbox := integral_symmetricBox (P:=2*Real.pi) F hF
  rw [show 2*Real.pi/2=Real.pi by ring,hι] at hbox
  unfold referenceIntegral
  rw [← integral_indicator K.measurableSet',← integral_indicator hA]
  change (2*Real.pi)^2 * (∫ θ, F θ ∂torusMeasure ι (2*Real.pi)) = ∫ p, G p
  rw [← hbox,← hE.integral_comp' G,← integral_indicator hQ]
  have hne : ∀ᵐ x : ι → ℝ ∂volume, (∑ j, x j^2) ≠ r^2 := ae_iff.mpr
    (by simpa only [not_ne_iff] using volume_sum_sq_eq_zero hι (r^2))
  apply integral_congr_ae
  filter_upwards [hne] with x hx
  have hsq : (E x).1^2+(E x).2^2 = ∑ j, x j^2 := by
    rw [hE1,hE2,← Equiv.sum_comp e (fun k => x k^2),Fin.sum_univ_two]
  by_cases hxQ : x ∈ Q
  · rw [indicator_of_mem hxQ]
    let θ : ι → AddCircle (2*Real.pi) := fun k => x k
    have hnorm (k : ι) : ‖θ k‖ = |x k| := by
      have hh := Set.mem_univ_pi.mp hxQ k
      apply (AddCircle.norm_coe_eq_abs_iff _ (by positivity : 2*Real.pi ≠ 0)).2
      have hh' := abs_le.mpr ⟨hh.1.le,hh.2⟩
      simpa [abs_of_pos (show 0 < 2*Real.pi by positivity)] using hh'
    have hmem : θ ∈ K.set ↔ E x ∈ A := by
      change (∑ j, ‖θ j‖^2) ∈ Ioc (r^2) (R^2) ↔ (E x).1^2+(E x).2^2 ∈ Icc (r^2) (R^2)
      simp only [hnorm,sq_abs,hsq,mem_Icc,mem_Ioc]
      exact and_congr ⟨fun h => h.le, fun h => h.lt_of_ne hx.symm⟩ Iff.rfl
    change F θ = G (E x)
    unfold F G
    by_cases hmem' : θ ∈ K.set
    · rw [indicator_of_mem hmem',indicator_of_mem (hmem.mp hmem'),hE1,hE2]
      have hd : denom σ θ = 2*weightedSymbol (σ (e 0)) (σ (e 1)) (x (e 0)) (x (e 1)) := by
        unfold denom θ weightedSymbol
        rw [← Equiv.sum_comp e,Fin.sum_univ_two]
        simp only [norm_fourier_sub_sq_coe]
        ring
      rw [hd,div_eq_mul_inv,mul_inv,← mul_assoc]
      norm_num
    · rw [indicator_of_notMem hmem',indicator_of_notMem (mt hmem.mpr hmem')]
  · have hn : E x ∉ A := by
      intro h
      have h1 : (∑ j, x j^2) ≤ R^2 := hsq ▸ h.2
      apply hxQ
      apply Set.mem_univ_pi.mpr
      intro k
      have h2 := (Finset.single_le_sum (f:=fun j => x j^2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)).trans h1
      exact ⟨by nlinarith [Real.pi_gt_three],by nlinarith [Real.pi_gt_three]⟩
    rw [indicator_of_notMem hxQ]
    exact (indicator_of_notMem hn _).symm

/-- The upper and lower radial cutoffs can coincide. The estimate is
uniform over the anisotropy and over both cutoff lengths. -/
theorem referenceIntegral_bounds (hι : Fintype.card ι = 2) (hσ : ∀ j, 0 < σ j)
    (hr : 0 < r) (hR : r ≤ R) (hR' : R ≤ 1) :
    let c := (Real.pi*Real.sqrt (∏ j, σ j))⁻¹
    0 ≤ referenceIntegral hσ hr R - c*Real.log (R/r) ∧
      referenceIntegral hσ hr R - c*Real.log (R/r) ≤ c*R^2/4 := by
  intro c
  let e := (Fintype.equivFinOfCardEq hι).symm
  have hp : ∏ j, σ j = σ (e 0)*σ (e 1) := by rw [← Equiv.prod_comp e σ,Fin.prod_univ_two]
  have h := weightedSymbol_integral_bounds (hσ (e 0)) (hσ (e 1)) hr hR hR'
  dsimp only at h
  rw [← referenceIntegral_plane e hσ hr hR hR'] at h
  have hc : (2*Real.pi)^2*c = 2*(2*Real.pi/Real.sqrt (σ (e 0)*σ (e 1))) := by
    unfold c
    rw [hp]
    have ha := hσ (e 0)
    have hb := hσ (e 1)
    field_simp
  have hpos : 0 < (2*Real.pi)^2 := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hpos
    linarith only [h.1,congrArg (fun x : ℝ => x*Real.log (R/r)) hc]
  · apply le_of_mul_le_mul_left _ hpos
    linarith only [h.2,congrArg (fun x : ℝ => x*Real.log (R/r)) hc,
      congrArg (fun x : ℝ => x*R^2) hc]

end OrientedLines.Analysis
