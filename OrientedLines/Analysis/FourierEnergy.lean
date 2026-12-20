module

public import OrientedLines.Analysis.CutoffMultiplier
public import OrientedLines.Analysis.TorusVolume
import OrientedLines.Analysis.RadialIntegral
import OrientedLines.Analysis.TransverseSymbol
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Quantitative Fourier integrals for the one-direction corrector

The period is `2π`. The transverse index has two elements. The estimates
use the Euclidean radial integral on the unit disk and compare the lattice
symbol to its quadratic approximation there.
-/

@[expose] public section

open MeasureTheory Set AddCircle
open scoped ENNReal

namespace OrientedLines.Analysis

local instance positivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {ι : Type*} [Fintype ι]

/-- At period `2π` and symmetric rate one, the Fourier denominator is the
sum of the two nearest-neighbour symbols on the transverse plane. -/
theorem denom_half_coe (x : ι → ℝ) :
    denom (T := 2 * Real.pi) (fun _ => (1 / 2 : ℝ))
      (fun j => (x j : AddCircle (2 * Real.pi))) = ∑ j, (1 - Real.cos (x j)) := by
  unfold denom
  apply Finset.sum_congr rfl
  intro j _
  rw [fourier_coe_apply]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (x j : ℂ) /
      ((2 * Real.pi : ℝ) : ℂ) = (x j : ℂ) * Complex.I := by
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    field_simp
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith only [Real.sin_sq_add_cos_sq (x j)]

private noncomputable def squaredRadius (x : ι → ℝ) : ℝ := ∑ j, x j ^ 2

private noncomputable def latticeSymbol (x : ι → ℝ) : ℝ := ∑ j, (1 - Real.cos (x j))

private def fundamentalSquare (ι : Type*) : Set (ι → ℝ) :=
  Set.univ.pi fun _ => Ioc (-Real.pi) Real.pi

private theorem measurable_fundamentalSquare : MeasurableSet (fundamentalSquare ι) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

omit [Fintype ι] in
private theorem abs_le_pi_of_mem_square {x : ι → ℝ} (hx : x ∈ fundamentalSquare ι)
    (j : ι) : |x j| ≤ Real.pi := by
  have hj := Set.mem_univ_pi.mp hx j
  exact abs_le.mpr ⟨hj.1.le, hj.2⟩

private theorem sqRadius_le_one_mem_square {x : ι → ℝ} (hx : squaredRadius x ≤ 1) :
    x ∈ fundamentalSquare ι := by
  classical
  apply Set.mem_univ_pi.mpr
  intro j
  have hj : x j ^ 2 ≤ squaredRadius x :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun k _ => sq_nonneg (x k))
      (Finset.mem_univ j)
  have habs : |x j| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [hj.trans hx]
  exact ⟨by linarith [(abs_le.mp habs).1, Real.pi_gt_three],
    (abs_le.mp habs).2.trans (by linarith [Real.pi_gt_three])⟩

private theorem compare_lattice_reciprocal (hι : Fintype.card ι = 2)
    {x : ι → ℝ} (hx : x ∈ fundamentalSquare ι) (hpos : 0 < squaredRadius x) :
    (0 ≤ (latticeSymbol x)⁻¹ - 2 * (squaredRadius x)⁻¹ ∧
      (latticeSymbol x)⁻¹ - 2 * (squaredRadius x)⁻¹ ≤ Real.pi ^ 2 / 2) ∧
    (latticeSymbol x)⁻¹ ≤ Real.pi ^ 2 / 2 * (squaredRadius x)⁻¹ := by
  classical
  let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hι).symm
  have hsq : squaredRadius x = x (e 0) ^ 2 + x (e 1) ^ 2 := by
    unfold squaredRadius
    rw [← Equiv.sum_comp e (fun j => x j ^ 2), Fin.sum_univ_two]
  have hsym : latticeSymbol x = transverseSymbol (x (e 0)) (x (e 1)) := by
    unfold latticeSymbol transverseSymbol
    rw [← Equiv.sum_comp e (fun j => 1 - Real.cos (x j)), Fin.sum_univ_two]
  rw [hsq] at hpos
  rw [hsq, hsym]
  exact ⟨inv_transverseSymbol_sub_le (abs_le_pi_of_mem_square hx _) (abs_le_pi_of_mem_square hx _)
    hpos, inv_transverseSymbol_le (abs_le_pi_of_mem_square hx _) (abs_le_pi_of_mem_square hx _)
    hpos⟩

private theorem volume_fundamentalSquare :
    volume (fundamentalSquare ι) = ENNReal.ofReal (2 * Real.pi) ^ Fintype.card ι := by
  simp only [fundamentalSquare, volume_pi_pi, Real.volume_Ioc]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, Finset.prod_const, Finset.card_univ]

private theorem measurable_squaredRadius : Measurable (squaredRadius (ι := ι)) :=
  (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).measurable

private theorem measurable_latticeSymbol : Measurable (latticeSymbol (ι := ι)) :=
  (continuous_finsetSum _ fun j _ => continuous_const.sub (Real.continuous_cos.comp
    (continuous_apply j))).measurable

private theorem integral_latticeEnergy (hι : Fintype.card ι = 2)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    let Q := fundamentalSquare ι
    let J := ∫ x in Q, ({x | a < squaredRadius x} : Set (ι → ℝ)).indicator
      (fun x => 2 / latticeSymbol x) x
    0 ≤ J - 4 * Real.pi * Real.log (1 / a) ∧
      J - 4 * Real.pi * Real.log (1 / a) ≤ Real.pi ^ 2 * (2 * Real.pi) ^ 2 := by
  classical
  let Q := fundamentalSquare ι
  let A : Set (ι → ℝ) := {x | squaredRadius x ∈ Ioc a 1}
  let F : (ι → ℝ) → ℝ := ({x | a < squaredRadius x} : Set (ι → ℝ)).indicator
    (fun x => 2 / latticeSymbol x)
  let G : (ι → ℝ) → ℝ := A.indicator (fun x => 4 * (squaredRadius x)⁻¹)
  have hQ : MeasurableSet Q := measurable_fundamentalSquare
  have hQf : volume Q ≠ ⊤ := by
    rw [show Q = fundamentalSquare ι from rfl, volume_fundamentalSquare]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hA : MeasurableSet A := measurable_squaredRadius measurableSet_Ioc
  have hAQ : A ⊆ Q := fun _ hx => sqRadius_le_one_mem_square hx.2
  have hFm : Measurable F :=
    (measurable_const.div measurable_latticeSymbol).indicator
      (measurable_squaredRadius measurableSet_Ioi)
  have hGm : Measurable G :=
    (measurable_const.mul measurable_squaredRadius.inv).indicator hA
  have hGlim : ∀ x, ‖G x‖ ≤ 4 * a⁻¹ := by
    intro x
    by_cases hx : x ∈ A
    · dsimp only [G]
      rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (by
        have h := ha.trans hx.1
        positivity)]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ ha hx.1.le) (by norm_num)
    · dsimp only [G]
      rw [indicator_of_notMem hx, norm_zero]
      positivity
  have hdiff : ∀ x ∈ Q, 0 ≤ F x - G x ∧ F x - G x ≤ Real.pi ^ 2 := by
    intro x hx
    by_cases hxa : a < squaredRadius x
    · have hh := compare_lattice_reciprocal hι hx (ha.trans hxa)
      have hF : F x = 2 * (latticeSymbol x)⁻¹ := by
        dsimp only [F]
        rw [indicator_of_mem (show x ∈ {y : ι → ℝ | a < squaredRadius y} from hxa),
          div_eq_mul_inv]
      by_cases h1 : squaredRadius x ≤ 1
      · have hG : G x = 4 * (squaredRadius x)⁻¹ := indicator_of_mem (show x ∈ A from ⟨hxa, h1⟩) _
        rw [hF, hG]
        constructor <;> linarith [hh.1.1, hh.1.2]
      · have hG : G x = 0 := indicator_of_notMem (fun h : x ∈ A => h1 h.2) _
        rw [hF, hG, sub_zero]
        constructor
        · apply mul_nonneg (by norm_num)
          linarith [hh.1.1, inv_nonneg.mpr (le_of_lt (ha.trans hxa))]
        · have hi : (squaredRadius x)⁻¹ ≤ 1 := by
            simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1) (le_of_not_ge h1)
          have hbound := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ Real.pi ^ 2 / 2)
          linarith [hh.2]
    · have hF : F x = 0 := indicator_of_notMem
        (show x ∉ {y : ι → ℝ | a < squaredRadius y} from hxa) _
      have hG : G x = 0 := indicator_of_notMem (fun h : x ∈ A => hxa h.1) _
      rw [hF, hG, sub_zero]
      exact ⟨le_rfl, sq_nonneg _⟩
  have hGi : IntegrableOn G Q :=
    Measure.integrableOn_of_bounded hQf hGm.aestronglyMeasurable
      (Filter.Eventually.of_forall hGlim)
  have hDi : IntegrableOn (fun x => F x - G x) Q := by
    refine Measure.integrableOn_of_bounded (M := Real.pi ^ 2) hQf (hFm.sub hGm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hQ] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hdiff x hx).1]
    exact (hdiff x hx).2
  have hFi : IntegrableOn F Q := by
    have heq : (fun x => F x - G x) + G = F := by
      funext x
      exact sub_add_cancel _ _
    rw [← heq]
    exact hDi.add hGi
  have hGint : (∫ x in Q, G x) = 4 * Real.pi * Real.log (1 / a) := by
    dsimp only [G]
    rw [setIntegral_indicator hA, inter_eq_right.mpr hAQ, integral_const_mul]
    rw [show A = {x : ι → ℝ | (∑ j, x j ^ 2) ∈ Ioc a 1} from rfl]
    change 4 * (∫ x in {x : ι → ℝ | (∑ j, x j ^ 2) ∈ Ioc a 1},
      (∑ j, x j ^ 2)⁻¹) = _
    rw [integral_inv_sum_sq_annulus hι ha ha1]
    ring
  have hC : (∫ _ : ι → ℝ in Q, Real.pi ^ 2) = Real.pi ^ 2 * (2 * Real.pi) ^ 2 := by
    rw [setIntegral_const, measureReal_def, show Q = fundamentalSquare ι from rfl,
      volume_fundamentalSquare, hι, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, mul_comm]
  have hlo : 0 ≤ ∫ x in Q, F x - G x :=
    setIntegral_nonneg hQ (fun x hx => (hdiff x hx).1)
  have hhi : (∫ x in Q, F x - G x) ≤ ∫ _ : ι → ℝ in Q, Real.pi ^ 2 :=
    setIntegral_mono_on hDi (integrableOn_const hQf) hQ (fun x hx => (hdiff x hx).2)
  rw [integral_sub hFi hGi, hGint] at hlo hhi
  rw [hC] at hhi
  exact ⟨hlo, hhi⟩

private theorem integral_latticeCutoff (hι : Fintype.card ι = 2)
    {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) (hg : Measurable g) :
    let K := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : ι => by norm_num : ∀ _ : ι, 0 < (1 / 2 : ℝ)) (Real.sqrt_pos.2 ha)
    (∫ x in fundamentalSquare ι, ({x | a < squaredRadius x} : Set (ι → ℝ)).indicator
        (fun x => g (latticeSymbol x)) x) =
      (2 * Real.pi) ^ 2 * ∫ θ,
        K.set.indicator (fun θ => g (denom (fun _ => (1 / 2 : ℝ)) θ)) θ
          ∂torusMeasure ι (2 * Real.pi) := by
  classical
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : ι => by norm_num : ∀ _ : ι, 0 < (1 / 2 : ℝ)) (Real.sqrt_pos.2 ha)
  let f : (ι → AddCircle (2 * Real.pi)) → ℝ :=
    K.set.indicator (fun θ => g (denom (fun _ => (1 / 2 : ℝ)) θ))
  let F : (ι → ℝ) → ℝ := ({x | a < squaredRadius x} : Set (ι → ℝ)).indicator
    (fun x => g (latticeSymbol x))
  let Q := fundamentalSquare ι
  have hfm : Measurable f :=
    (hg.comp (continuous_denom _).measurable).indicator K.measurableSet'
  have hsquare : Set.univ.pi (fun _ : ι => Ioc (-(2 * Real.pi / 2)) (2 * Real.pi / 2)) = Q := by
    have heq : 2 * Real.pi / 2 = Real.pi := by ring
    simp only [heq, Q, fundamentalSquare]
  have ht := integral_symmetricBox (P := 2 * Real.pi) f hfm
  rw [hsquare, hι] at ht
  have hQ : MeasurableSet Q := measurable_fundamentalSquare
  have hnull : volume {x : ι → ℝ | squaredRadius x = a} = 0 :=
    volume_sum_sq_eq_zero hι a
  have hne : ∀ᵐ x : ι → ℝ ∂(volume : Measure (ι → ℝ)).restrict Q,
      squaredRadius x ≠ a :=
    ae_restrict_of_ae (show ∀ᵐ x : ι → ℝ ∂(volume : Measure (ι → ℝ)),
      squaredRadius x ≠ a from ae_iff.mpr (by simpa only [not_ne_iff] using hnull))
  have heq : (∫ x in Q, f (fun j => (x j : AddCircle (2 * Real.pi)))) =
      ∫ x in Q, F x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hQ, hne] with x hx hxa
    have hmem : (fun j => (x j : AddCircle (2 * Real.pi))) ∈ K.set ↔ a < squaredRadius x := by
      have h := ballComplCutoff_coe_mem (T := 2 * Real.pi)
        (fun _ : ι => by norm_num : ∀ _ : ι, 0 < (1 / 2 : ℝ))
        (Real.sqrt_pos.2 ha) x (fun j => by
          simpa only [show 2 * Real.pi / 2 = Real.pi by ring] using abs_le_pi_of_mem_square hx j)
      change _ ∈ K.set ↔ (Real.sqrt a) ^ 2 ≤ squaredRadius x at h
      rw [Real.sq_sqrt ha.le] at h
      exact h.trans ⟨fun hh => lt_of_le_of_ne hh (Ne.symm hxa), le_of_lt⟩
    by_cases hh : a < squaredRadius x
    · dsimp only [f, F]
      rw [indicator_of_mem (hmem.mpr hh), indicator_of_mem
        (show x ∈ {y : ι → ℝ | a < squaredRadius y} from hh), denom_half_coe]
      rfl
    · dsimp only [f, F]
      rw [indicator_of_notMem (fun hh' => hh (hmem.mp hh')),
        indicator_of_notMem (show x ∉ {y : ι → ℝ | a < squaredRadius y} from hh)]
  rw [heq] at ht
  exact ht

/-- The sharp cutoff with squared radius `a` has gradient energy
`(1/π) log(1/a)` up to a nonnegative bounded error. -/
theorem cutoff_gradientEnergy (hι : Fintype.card ι = 2)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    let K := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : ι => by norm_num : ∀ _ : ι, 0 < (1 / 2 : ℝ)) (Real.sqrt_pos.2 ha)
    let E := ∫ θ, K.set.indicator (fun θ => 2 / denom (fun _ => (1 / 2 : ℝ)) θ) θ
      ∂torusMeasure ι (2 * Real.pi)
    0 ≤ E - Real.pi⁻¹ * Real.log (1 / a) ∧
      E - Real.pi⁻¹ * Real.log (1 / a) ≤ Real.pi ^ 2 := by
  classical
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : ι => by norm_num : ∀ _ : ι, 0 < (1 / 2 : ℝ)) (Real.sqrt_pos.2 ha)
  let f : (ι → AddCircle (2 * Real.pi)) → ℝ :=
    K.set.indicator (fun θ => 2 / denom (fun _ => (1 / 2 : ℝ)) θ)
  let F : (ι → ℝ) → ℝ := ({x | a < squaredRadius x} : Set (ι → ℝ)).indicator
    (fun x => 2 / latticeSymbol x)
  let Q := fundamentalSquare ι
  have ht := integral_latticeCutoff hι ha (fun s => 2 / s)
    (measurable_const.div measurable_id)
  have h := integral_latticeEnergy hι ha ha1
  change (0 ≤ (∫ x in Q, F x) - 4 * Real.pi * Real.log (1 / a)) ∧
    ((∫ x in Q, F x) - 4 * Real.pi * Real.log (1 / a) ≤ Real.pi ^ 2 * (2 * Real.pi) ^ 2) at h
  rw [ht] at h
  change 0 ≤ (∫ θ, f θ ∂torusMeasure ι (2 * Real.pi)) -
      Real.pi⁻¹ * Real.log (1 / a) ∧ _
  have hp : 0 < (2 * Real.pi) ^ 2 := by positivity
  have hlog : (2 * Real.pi) ^ 2 * (Real.pi⁻¹ * Real.log (1 / a)) =
      4 * Real.pi * Real.log (1 / a) := by
    field_simp
    ring
  constructor
  · apply nonneg_of_mul_nonneg_right _ hp
    rw [mul_sub, hlog]
    exact h.1
  · apply le_of_mul_le_mul_left _ hp
    rw [mul_sub, hlog, mul_comm ((2 * Real.pi) ^ 2) (Real.pi ^ 2)]
    exact h.2

private theorem zpow_neg_two_eq_inv_sq (x : ℝ) :
    x ^ (-(2 : ℤ)) = x⁻¹ ^ (2 : ℕ) := by
  rw [zpow_neg]
  change (x ^ (2 : ℕ))⁻¹ = _
  exact (inv_pow x 2).symm

/-- The squared inverse cutoff multiplier is integrable with the explicit
order `a⁻¹` required for the corrector norm. -/
theorem cutoff_inverseEnergy_le (hι : Fintype.card ι = 2)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    let K := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : ι => by norm_num : ∀ _ : ι, 0 < (1 / 2 : ℝ)) (Real.sqrt_pos.2 ha)
    (∫ θ, K.set.indicator (fun θ => (denom (fun _ => (1 / 2 : ℝ)) θ)⁻¹ ^ 2) θ
      ∂torusMeasure ι (2 * Real.pi)) ≤ Real.pi ^ 3 / 16 * a⁻¹ := by
  classical
  let Q := fundamentalSquare ι
  let b := 2 * Real.pi ^ 2
  let A : Set (ι → ℝ) := {x | squaredRadius x ∈ Ioc a b}
  let F : (ι → ℝ) → ℝ := ({x | a < squaredRadius x} : Set (ι → ℝ)).indicator
    (fun x => (latticeSymbol x)⁻¹ ^ 2)
  let G : (ι → ℝ) → ℝ := A.indicator
    (fun x => Real.pi ^ 4 / 4 * (squaredRadius x) ^ (-(2 : ℤ)))
  have hQ : MeasurableSet Q := measurable_fundamentalSquare
  have hQf : volume Q ≠ ⊤ := by
    rw [show Q = fundamentalSquare ι from rfl, volume_fundamentalSquare]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hA : MeasurableSet A := measurable_squaredRadius measurableSet_Ioc
  have hab : a ≤ b := ha1.trans (by dsimp only [b]; nlinarith [Real.pi_gt_three])
  have hsq : ∀ x ∈ Q, squaredRadius x ≤ b := by
    intro x hx
    unfold squaredRadius
    calc
      _ ≤ ∑ _j : ι, Real.pi ^ 2 := Finset.sum_le_sum fun j _ => by
        nlinarith [abs_le_pi_of_mem_square hx j, abs_nonneg (x j), sq_abs (x j)]
      _ = b := by simp [b, hι, two_mul]
  have hFm : Measurable F :=
    (measurable_latticeSymbol.inv.pow_const 2).indicator
      (measurable_squaredRadius measurableSet_Ioi)
  have hGm : Measurable G :=
    (measurable_const.mul (measurable_squaredRadius.pow_const (-(2 : ℤ)))).indicator hA
  have hG_nonneg : ∀ x, 0 ≤ G x := by
    intro x
    dsimp only [G]
    apply indicator_nonneg
    intro y hy
    have h := ha.trans hy.1
    positivity
  have hbound : ∀ x, ‖G x‖ ≤ Real.pi ^ 4 / 4 * a⁻¹ ^ 2 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hG_nonneg x)]
    by_cases hx : x ∈ A
    · dsimp only [G]
      rw [indicator_of_mem hx, zpow_neg_two_eq_inv_sq]
      have h₁ := inv_anti₀ ha hx.1.le
      have h₂ : 0 ≤ (squaredRadius x)⁻¹ := inv_nonneg.mpr (ha.trans hx.1).le
      gcongr
    · dsimp only [G]
      rw [indicator_of_notMem hx]
      positivity
  have hcompare : ∀ x ∈ Q, 0 ≤ F x ∧ F x ≤ G x := by
    intro x hx
    by_cases hh : a < squaredRadius x
    · have hfx : F x = (latticeSymbol x)⁻¹ ^ 2 :=
        indicator_of_mem (show x ∈ {y : ι → ℝ | a < squaredRadius y} from hh) _
      have hgx : G x = Real.pi ^ 4 / 4 * (squaredRadius x) ^ (-(2 : ℤ)) :=
        indicator_of_mem (show x ∈ A from ⟨hh, hsq x hx⟩) _
      have hpos := ha.trans hh
      have h := compare_lattice_reciprocal hι hx hpos
      have hn : 0 ≤ (latticeSymbol x)⁻¹ := by
        linarith [h.1.1, inv_nonneg.mpr hpos.le]
      rw [hfx, hgx, zpow_neg_two_eq_inv_sq]
      refine ⟨sq_nonneg _, ?_⟩
      calc
        _ ≤ (Real.pi ^ 2 / 2 * (squaredRadius x)⁻¹) ^ 2 := by gcongr; exact h.2
        _ = _ := by ring
    · have hfx : F x = 0 := indicator_of_notMem
        (show x ∉ {y : ι → ℝ | a < squaredRadius y} from hh) _
      rw [hfx]
      exact ⟨le_rfl, hG_nonneg x⟩
  have hGi : IntegrableOn G Q := Measure.integrableOn_of_bounded hQf
    hGm.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hFi : IntegrableOn F Q := by
    refine Measure.integrableOn_of_bounded (M := Real.pi ^ 4 / 4 * a⁻¹ ^ 2)
      hQf hFm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hQ] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hcompare x hx).1]
    exact (hcompare x hx).2.trans ((le_abs_self _).trans (hbound x))
  have hGi_all : Integrable G := by
    have hfin : volume A ≠ ⊤ := by
      have hm := map_sum_sq_volume_of_card_two hι
      have hpre : volume A =
          (Measure.map (fun x : ι → ℝ => ∑ j, x j ^ 2) volume) (Ioc a b) :=
        (Measure.map_apply measurable_squaredRadius measurableSet_Ioc).symm
      rw [hpre, hm, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc]
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono inter_subset_left)
    have hGres : IntegrableOn G A :=
      Measure.integrableOn_of_bounded hfin hGm.aestronglyMeasurable
        (Filter.Eventually.of_forall hbound)
    rw [← integrable_indicator_iff hA] at hGres
    simpa only [G, indicator_indicator, inter_self] using hGres
  have hGint : (∫ x, G x) = Real.pi ^ 4 / 4 * (Real.pi * (a⁻¹ - b⁻¹)) := by
    dsimp only [G]
    rw [integral_indicator hA, integral_const_mul]
    exact congrArg (fun x => Real.pi ^ 4 / 4 * x) (integral_inv_four_annulus hι ha hab)
  have hmain := (setIntegral_mono_on hFi hGi hQ fun x hx => (hcompare x hx).2).trans
    (setIntegral_le_integral hGi_all (Filter.Eventually.of_forall hG_nonneg))
  rw [hGint] at hmain
  have ht := integral_latticeCutoff hι ha (fun s => s⁻¹ ^ 2) (measurable_id.inv.pow_const 2)
  rw [show (∫ x in Q, F x) = _ from ht] at hmain
  have hp : 0 < (2 * Real.pi) ^ 2 := by positivity
  apply le_of_mul_le_mul_left _ hp
  refine hmain.trans ?_
  calc
    _ ≤ Real.pi ^ 4 / 4 * (Real.pi * a⁻¹) := by gcongr; exact sub_le_self _ (by positivity)
    _ = _ := by ring

private theorem latticeSymbol_lower {x : ι → ℝ} (hx : x ∈ fundamentalSquare ι) :
    2 / Real.pi ^ 2 * squaredRadius x ≤ latticeSymbol x := by
  unfold squaredRadius latticeSymbol
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    have h := Real.cos_le_one_sub_mul_cos_sq (abs_le_pi_of_mem_square hx j)
    linarith

/-- A heat integral for the two-dimensional transverse symbol. This is the
Fourier-side bound; the walk's transition kernel is not used in this proof. -/
theorem transverse_heat_integral_le (hι : Fintype.card ι = 2)
    {t : ℝ} (ht : 0 < t) :
    (∫ θ : ι → AddCircle (2 * Real.pi),
      Real.exp (-t * denom (fun _ => (1 / 2 : ℝ)) θ) ∂torusMeasure ι (2 * Real.pi))
      ≤ Real.pi / (8 * t) := by
  classical
  let f : (ι → AddCircle (2 * Real.pi)) → ℝ :=
    fun θ => Real.exp (-t * denom (fun _ => (1 / 2 : ℝ)) θ)
  let c : ℝ := -(t * (2 / Real.pi ^ 2))
  let g := fun s : ℝ => Real.exp (c * s)
  have hc : c < 0 := by dsimp only [c]; exact neg_neg_of_pos (by positivity)
  have hf : Measurable f :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (continuous_denom _).measurable)
  have hg : Measurable g :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have hQ : MeasurableSet (fundamentalSquare ι) := measurable_fundamentalSquare
  have hsquare :
      Set.univ.pi (fun _ : ι => Ioc (-(2 * Real.pi / 2)) (2 * Real.pi / 2)) =
        fundamentalSquare ι := by
    have heq : 2 * Real.pi / 2 = Real.pi := by ring
    simp only [heq, fundamentalSquare]
  have hmap : Measure.map (squaredRadius (ι := ι)) volume =
      ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Ioi 0) :=
    map_sum_sq_volume_of_card_two hι
  have hg₁ : Integrable g (Measure.map (squaredRadius (ι := ι)) volume) := by
    rw [hmap]
    exact (integrableOn_exp_mul_Ioi hc 0).smul_measure ENNReal.ofReal_ne_top
  have hgis := hg₁.comp_aemeasurable measurable_squaredRadius.aemeasurable
  have hgi : Integrable (fun x : ι → ℝ => g (squaredRadius x)) := hgis
  have hgint : (∫ x : ι → ℝ, g (squaredRadius x)) = -(Real.pi / c) := by
    rw [← integral_map measurable_squaredRadius.aemeasurable hg.aestronglyMeasurable,
      hmap, integral_smul_measure, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
    dsimp only [g]
    rw [integral_exp_mul_Ioi hc]
    simp
    ring
  have h := integral_symmetricBox (P := 2 * Real.pi) f hf
  rw [hsquare, hι] at h
  have hle : (∫ x in fundamentalSquare ι, f (fun j => (x j : AddCircle (2 * Real.pi)))) ≤
      ∫ x : ι → ℝ, g (squaredRadius x) := by
    refine le_trans ?_ (setIntegral_le_integral (s := fundamentalSquare ι) hgi (Filter.Eventually.of_forall
      fun _ => Real.exp_nonneg _))
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
      hgi.integrableOn ?_
    filter_upwards [ae_restrict_mem hQ] with x hx
    dsimp only [f, g, c]
    rw [denom_half_coe]
    apply Real.exp_le_exp.mpr
    have hl := mul_le_mul_of_nonneg_left (latticeSymbol_lower hx) ht.le
    change t * (2 / Real.pi ^ 2 * squaredRadius x) ≤
      t * (∑ j, (1 - Real.cos (x j))) at hl
    nlinarith only [hl]
  rw [h, hgint] at hle
  have hp : 0 < (2 * Real.pi) ^ 2 := by positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ -(Real.pi / c) := hle
    _ = _ := by
      dsimp only [c]
      have hp' := Real.pi_pos.ne'
      field_simp
      ring

/-- The excluded disk has normalized torus mass `a/(4π)` for squared radius
`a ≤ 1`. -/
theorem cutoff_compl_measure_real (hι : Fintype.card ι = 2)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    let K := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : ι => by norm_num : ∀ _ : ι, 0 < (1 / 2 : ℝ)) (Real.sqrt_pos.2 ha)
    (torusMeasure ι (2 * Real.pi)).real K.setᶜ = a / (4 * Real.pi) := by
  classical
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : ι => by norm_num : ∀ _ : ι, 0 < (1 / 2 : ℝ)) (Real.sqrt_pos.2 ha)
  let S : Set (ι → ℝ) := {x | squaredRadius x < a}
  let Q := fundamentalSquare ι
  have hSQ : S ⊆ Q := fun _ hx => sqRadius_le_one_mem_square (hx.le.trans ha1)
  have hpre : (fun x : ι → ℝ => fun i => (x i : AddCircle (2 * Real.pi))) ⁻¹' K.setᶜ ∩ Q =
      S := by
    ext x
    constructor
    · intro hx
      have hb : ∀ j, |x j| ≤ 2 * Real.pi / 2 := by
        intro j
        simpa only [show 2 * Real.pi / 2 = Real.pi by ring] using
          abs_le_pi_of_mem_square hx.2 j
      have hi := ballComplCutoff_coe_mem (T := 2 * Real.pi)
        (fun _ : ι => by norm_num : ∀ _ : ι, 0 < (1 / 2 : ℝ)) (Real.sqrt_pos.2 ha) x hb
      change _ ∈ K.set ↔ (Real.sqrt a) ^ 2 ≤ squaredRadius x at hi
      rw [Real.sq_sqrt ha.le] at hi
      exact lt_of_not_ge (fun hn => hx.1 (hi.mpr hn))
    · intro hs
      refine ⟨?_, hSQ hs⟩
      have hb : ∀ j, |x j| ≤ 2 * Real.pi / 2 := by
        intro j
        simpa only [show 2 * Real.pi / 2 = Real.pi by ring] using
          abs_le_pi_of_mem_square (hSQ hs) j
      have hi := ballComplCutoff_coe_mem (T := 2 * Real.pi)
        (fun _ : ι => by norm_num : ∀ _ : ι, 0 < (1 / 2 : ℝ)) (Real.sqrt_pos.2 ha) x hb
      change _ ∈ K.set ↔ (Real.sqrt a) ^ 2 ≤ squaredRadius x at hi
      rw [Real.sq_sqrt ha.le] at hi
      exact fun hn => (not_le_of_gt hs) (hi.mp hn)
  have hS : volume S = ENNReal.ofReal Real.pi * ENNReal.ofReal a := by
    change volume (squaredRadius ⁻¹' Iio a) = _
    have hmap : Measure.map (squaredRadius (ι := ι)) volume =
      ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Ioi 0) :=
      map_sum_sq_volume_of_card_two hι
    rw [← Measure.map_apply measurable_squaredRadius measurableSet_Iio,
      hmap, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Iio]
    have hI : Iio a ∩ Ioi (0 : ℝ) = Ioo 0 a := by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]
      exact and_comm
    rw [hI, Real.volume_Ioo, sub_zero]
  have hbox := measurePreserving_symmetricBox (ι := ι) (P := 2 * Real.pi)
  have hQ : Set.univ.pi (fun _ : ι => Ioc (-(2 * Real.pi / 2)) (2 * Real.pi / 2)) = Q := by
    have heq : 2 * Real.pi / 2 = Real.pi := by ring
    simp only [heq, Q, fundamentalSquare]
  rw [hQ, hι] at hbox
  have h := congrArg (fun μ : Measure (ι → AddCircle (2 * Real.pi)) => μ K.setᶜ) hbox.map_eq
  rw [Measure.map_apply hbox.measurable K.measurableSet'.compl,
    Measure.restrict_apply (hbox.measurable K.measurableSet'.compl), hpre, hS,
    Measure.smul_apply, smul_eq_mul] at h
  have hre := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal Real.pi_pos.le, ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal (by positivity)] at hre
  change ((torusMeasure ι (2 * Real.pi)) K.setᶜ).toReal = _
  apply (eq_div_iff (by positivity : 4 * Real.pi ≠ 0)).2
  apply mul_left_cancel₀ (a := Real.pi) Real.pi_pos.ne'
  linear_combination -hre

/-- A logarithmic variance bound for any cutoff multiplier with bounded positive weights. -/
theorem norm_sq_cutLp_le (hι : Fintype.card ι = 2)
    {σ : ι → ℝ} {s a : ℝ} (hσ : ∀ j, 1 ≤ σ j) (hs : ∀ j, σ j ≤ s)
    (hs0 : 0 ≤ s) (ha : 0 < a) (ha1 : a ≤ 1) (j : ι) :
    let K := ballComplCutoff (T := 2 * Real.pi) (fun j => lt_of_lt_of_le zero_lt_one (hσ j))
      (Real.sqrt_pos.2 ha)
    ‖cutLp K j‖ ^ 2 ≤ s * (Real.pi⁻¹ * Real.log (1/a) + Real.pi ^ 2) := by
  let K := ballComplCutoff (T := 2 * Real.pi) (fun j => lt_of_lt_of_le zero_lt_one (hσ j))
      (Real.sqrt_pos.2 ha)
  let K₀ := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : ι => by norm_num : ∀ _ : ι, 0 < (1/2 : ℝ)) (Real.sqrt_pos.2 ha)
  let m := cutLp K j
  let μ := torusMeasure ι (2 * Real.pi)
  let F := fun θ => K₀.set.indicator (fun θ => 2 / denom (fun _ => (1/2 : ℝ)) θ) θ
  have hset : K.set = K₀.set := by simp [K,K₀]
  have hFint : Integrable F μ := by
    have hm : Measurable F := (measurable_const.div (continuous_denom _).measurable).indicator K₀.measurableSet'
    refine (integrable_const (2 / K₀.bound)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [] with θ
    by_cases hθ : θ ∈ K₀.set
    · dsimp only [F]
      rw [Set.indicator_of_mem hθ,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (by norm_num)
        ((K₀.bound_pos.le).trans (K₀.le_denom θ hθ)))]
      exact div_le_div_of_nonneg_left (by norm_num) K₀.bound_pos (K₀.le_denom θ hθ)
    · dsimp only [F]
      rw [Set.indicator_of_notMem hθ,norm_zero]
      exact div_nonneg (by norm_num) K₀.bound_pos.le
  have hnorm : ‖m‖ ^ 2 = ∫ θ, ‖m θ‖ ^ 2 ∂μ := by
    apply Complex.ofReal_injective
    calc
      ((‖m‖ ^ 2 : ℝ) : ℂ) = inner ℂ m m := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) m).symm
      _ = _ := by
        rw [L2.inner_def, ← integral_complex_ofReal]
        exact integral_congr_ae (Filter.Eventually.of_forall fun θ => by
          change inner ℂ (m θ) (m θ) = ((‖m θ‖ ^ 2 : ℝ) : ℂ)
          rw [Complex.ofReal_pow]
          exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (m θ))
  have hpoint : ∀ θ, ‖cutMul σ K.set j θ‖ ^ 2 ≤ s * F θ := by
    intro θ
    by_cases hθ : θ ∈ K.set
    · have hθ₀ : θ ∈ K₀.set := hset ▸ hθ
      have hD : 0 < denom σ θ := K.bound_pos.trans_le (K.le_denom θ hθ)
      have hD₀ : 0 < denom (fun _ => (1/2 : ℝ)) θ := K₀.bound_pos.trans_le (K₀.le_denom θ hθ₀)
      have hj : σ j * ‖1 - fourier (T := 2 * Real.pi) 1 (θ j)‖ ^ 2 ≤ denom σ θ := by
        unfold denom
        exact Finset.single_le_sum (fun k _ => mul_nonneg (zero_le_one.trans (hσ k)) (sq_nonneg ‖1 - fourier (T := 2 * Real.pi) 1 (θ k)‖))
          (Finset.mem_univ j)
      have hcompare : 2 * denom (fun _ => (1/2 : ℝ)) θ ≤ denom σ θ := by
        unfold denom
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k _
        nlinarith only [mul_le_mul_of_nonneg_right (hσ k) (sq_nonneg ‖1 - fourier (T := 2 * Real.pi) 1 (θ k)‖)]
      dsimp only [F]
      rw [cutMul, Set.indicator_of_mem hθ,Set.indicator_of_mem hθ₀,norm_div,norm_mul,
        Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans (hσ j)),abs_of_pos hD,div_pow,mul_pow]
      calc
        _ ≤ σ j / denom σ θ := by
          apply (div_le_div_iff₀ (sq_pos_of_pos hD) hD).2
          have hh := mul_le_mul_of_nonneg_left hj (mul_nonneg (zero_le_one.trans (hσ j)) hD.le)
          nlinarith only [hh]
        _ ≤ s / (2 * denom (fun _ => (1/2 : ℝ)) θ) :=
          div_le_div₀ hs0 (hs j) (by positivity) hcompare
        _ ≤ s * (2 / denom (fun _ => (1/2 : ℝ)) θ) := by
          rw [show s / (2 * denom (fun _ => (1/2 : ℝ)) θ) = (s / denom (fun _ => (1/2 : ℝ)) θ) / 2 by ring,
            show s * (2 / denom (fun _ => (1/2 : ℝ)) θ) = 2 * (s / denom (fun _ => (1/2 : ℝ)) θ) by ring]
          linarith only [div_nonneg hs0 hD₀.le]
    · have hθ₀ : θ ∉ K₀.set := hset ▸ hθ
      dsimp only [F]
      rw [cutMul,Set.indicator_of_notMem hθ,Set.indicator_of_notMem hθ₀,norm_zero,zero_pow (by decide),mul_zero]
  change ‖m‖ ^ 2 ≤ _
  rw [hnorm]
  have hm : MemLp (⇑m) 2 μ := Lp.memLp m
  have hmul : Integrable (fun θ => ‖m θ‖ ^ 2) μ := hm.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hcoe : ⇑m =ᵐ[μ] cutMul σ K.set j :=
    (memLp_cutMul σ K.measurableSet' K.bound_pos K.le_denom j 2).coeFn_toLp
  have hle := integral_mono_ae hmul (hFint.const_mul s) (show ∀ᵐ θ ∂μ, ‖m θ‖ ^ 2 ≤ s * F θ from by
    filter_upwards [hcoe] with θ hθ
    rw [hθ]
    exact hpoint θ)
  rw [integral_const_mul] at hle
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ hs0)
  have h := (cutoff_gradientEnergy hι ha ha1).2
  change (∫ θ, F θ ∂μ) - Real.pi⁻¹ * Real.log (1 / a) ≤ Real.pi ^ 2 at h
  linarith only [h]

end OrientedLines.Analysis
