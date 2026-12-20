module

public import OrientedLines.Analysis.FourierTail
public import OrientedLines.Analysis.FourierEnergy
public import OrientedLines.Analysis.Profiles
public import OrientedLines.Analysis.Oscillation
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Real.Pi.Bounds
/-! # Translation estimates for the cutoff stream multiplier

The translation of the rational multiplier is controlled by the mass of
the difference of the two disks and the inverse-energy bound. The resulting
Fourier coefficient tail is the analytic estimate in Lemma 3.2.
-/

@[expose] public section

open MeasureTheory Set Finset AddCircle
open scoped ENNReal Topology
namespace OrientedLines.Analysis
local instance positiveCutPeriod : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {ι : Type*} [Fintype ι]

noncomputable def torusRadius (θ : ι → AddCircle (2*Real.pi)) : ℝ :=
  Real.sqrt (∑ j, ‖θ j‖^2)

theorem torusRadius_nonneg (θ : ι → AddCircle (2*Real.pi)) : 0≤torusRadius θ := Real.sqrt_nonneg _
theorem torusRadius_sq (θ : ι → AddCircle (2*Real.pi)) : torusRadius θ^2=∑ j,‖θ j‖^2 :=
  Real.sq_sqrt (by positivity)

theorem norm_coord_le_torusRadius (θ : ι → AddCircle (2*Real.pi)) (j : ι) :
    ‖θ j‖≤torusRadius θ := by
  apply (sq_le_sq₀ (norm_nonneg _) (torusRadius_nonneg _)).mp
  rw [torusRadius_sq]
  exact Finset.single_le_sum (fun k _=>sq_nonneg ‖θ k‖) (mem_univ j)

theorem torusRadius_eq_norm (θ : ι → AddCircle (2*Real.pi)) :
    torusRadius θ=‖WithLp.toLp 2 θ‖ := by
  rw [torusRadius,PiLp.norm_eq_of_L2]

theorem torusRadius_add_le (θ t : ι → AddCircle (2*Real.pi)) :
    torusRadius (θ+t)≤torusRadius θ+torusRadius t := by
  simp only [torusRadius_eq_norm]
  exact norm_add_le (WithLp.toLp 2 θ) (WithLp.toLp 2 t)

theorem torusRadius_neg (t : ι → AddCircle (2*Real.pi)) : torusRadius (-t)=torusRadius t := by
  simp [torusRadius,Pi.neg_apply]

theorem torusRadius_shift_lower (θ t : ι → AddCircle (2*Real.pi)) :
    torusRadius θ-torusRadius t≤torusRadius (θ+t) := by
  have h := torusRadius_add_le (θ+t) (-t)
  rw [add_neg_cancel_right,torusRadius_neg] at h
  linarith

theorem norm_one_sub_fourier_le (θ : AddCircle (2*Real.pi)) :
    ‖1-fourier 1 θ‖≤‖θ‖ := by
  rw [norm_sub_rev,fourier_profileRepresentative,show ((1:ℤ):ℂ)=1 by norm_num,mul_one,mul_comm Complex.I,
    ← abs_profileRepresentative_eq_norm]
  exact norm_exp_mul_I_sub_one_le _

theorem norm_fourier_shift_sub_le (θ t : AddCircle (2*Real.pi)) :
    ‖fourier 1 (θ+t)-fourier 1 θ‖≤‖t‖ := by
  have h : fourier 1 (θ+t)=fourier 1 θ*fourier 1 t := by
    simp_rw [fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul]
  rw [h,show fourier 1 θ*fourier 1 t-fourier 1 θ=fourier 1 θ*(fourier 1 t-1) by ring,norm_mul,show ‖fourier 1 θ‖=1 from Circle.norm_coe _,one_mul,norm_sub_rev]
  exact norm_one_sub_fourier_le t

theorem denom_torusRadius_lower (σ : ι→ℝ) (hσ : ∀ j, 1≤σ j) (θ : ι → AddCircle (2*Real.pi)) :
    torusRadius θ^2/4≤denom σ θ := by
  let x := fun j=>profileRepresentative (θ j)
  have hx (j : ι) : |x j|≤Real.pi := by
    have h := (AddCircle.measurableEquivIoc (2*Real.pi) (-Real.pi) (θ j)).property
    apply abs_le.mpr
    constructor
    · exact h.1.le
    · have hh : x j≤-Real.pi+2*Real.pi := h.2
      linarith
  have hh := denom_coe_lower (fun j => zero_lt_one.trans_le (hσ j)) x hx
  simp only [x,coe_profileRepresentative] at hh
  rw [torusRadius_sq]
  refine le_trans ?_ hh
  have hcoef : (1/4:ℝ)≤4/Real.pi^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    nlinarith [Real.pi_lt_four,Real.pi_pos]
  rw [div_eq_mul_inv,mul_comm,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hx' : (x j)^2=‖θ j‖^2 := by rw [← sq_abs (x j),show |x j|=‖θ j‖ from abs_profileRepresentative_eq_norm _]
  rw [← hx',← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [one_div] using hcoef.trans ((le_mul_of_one_le_right (by positivity) (hσ j)))


theorem abs_sq_norm_sub_le (a b : ℂ) :
    |‖a‖^2-‖b‖^2| ≤ ‖a-b‖*(‖a‖+‖b‖) := by
  calc
    _ = |‖a‖-‖b‖| * (‖a‖+‖b‖) := by
      rw [show ‖a‖^2-‖b‖^2=(‖a‖-‖b‖)*(‖a‖+‖b‖) by ring,
        abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
    _ ≤ _ := mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b) (add_nonneg (norm_nonneg a) (norm_nonneg b))

theorem denom_shift_sub_le (σ : ι→ℝ) {S : ℝ} (hσ : ∀ j, 0≤σ j ∧ σ j≤S)
    (hS : 0≤S) (θ t : ι→AddCircle (2*Real.pi)) :
    |denom σ (θ+t)-denom σ θ| ≤ Fintype.card ι*S*torusRadius t*(torusRadius (θ+t)+torusRadius θ) := by
  rw [denom,denom,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hh (j : ι) : |σ j*‖1-fourier 1 ((θ+t) j)‖^2-σ j*‖1-fourier 1 (θ j)‖^2| ≤
      S*torusRadius t*(torusRadius (θ+t)+torusRadius θ) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (hσ j).1]
    have he : (1-fourier 1 ((θ+t) j))-(1-fourier 1 (θ j)) =
      -(fourier 1 (θ j+t j)-fourier 1 (θ j)) := by simp [Pi.add_apply]
    have hdiff : ‖(1-fourier 1 ((θ+t) j))-(1-fourier 1 (θ j))‖ ≤torusRadius t := by
      rw [he,norm_neg]
      exact (norm_fourier_shift_sub_le _ _).trans (norm_coord_le_torusRadius _ _)
    have h₁ := (norm_one_sub_fourier_le ((θ+t) j)).trans (norm_coord_le_torusRadius (θ+t) j)
    have h₂ := (norm_one_sub_fourier_le (θ j)).trans (norm_coord_le_torusRadius θ j)
    calc
      _ ≤ σ j*(‖(1-fourier 1 ((θ+t) j))-(1-fourier 1 (θ j))‖*
          (‖1-fourier 1 ((θ+t) j)‖+‖1-fourier 1 (θ j)‖)) :=
        mul_le_mul_of_nonneg_left (abs_sq_norm_sub_le _ _) (hσ j).1
      _ ≤ S*(torusRadius t*(torusRadius (θ+t)+torusRadius θ)) := by
        gcongr
        · exact (hσ j).2
        · exact torusRadius_nonneg _
      _ = _ := by ring
  calc
    _ ≤ ∑ _j : ι, S*torusRadius t*(torusRadius (θ+t)+torusRadius θ) := Finset.sum_le_sum fun j _ => hh j
    _ = _ := by simp [mul_assoc]

theorem norm_div_sub_div_le (a b : ℂ) {d e : ℝ} (hd : 0<d) (he : 0<e) :
    ‖a/(d:ℂ)-b/(e:ℂ)‖ ≤ ‖a-b‖/d+‖b‖*|e-d|/(d*e) := by
  have hd' : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have he' : (e:ℂ)≠0 := by exact_mod_cast he.ne'
  have h : a/(d:ℂ)-b/(e:ℂ) = (a-b)/(d:ℂ)+b*((e:ℂ)-d)/((d:ℂ)*e) := by
    field_simp
    ring
  rw [h]
  refine (norm_add_le _ _).trans_eq ?_
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,abs_of_pos he,← Complex.ofReal_sub]

noncomputable def uncutStreamMultiplier (σ : ι→ℝ) (j : ι) (θ : ι→AddCircle (2*Real.pi)) : ℂ :=
  (σ j:ℂ)*(1-fourier 1 (θ j))/(denom σ θ:ℂ)

theorem norm_uncutStreamMultiplier_le (σ : ι→ℝ) {S : ℝ} (hσ : ∀ j,1≤σ j ∧ σ j≤S)
    (θ : ι→AddCircle (2*Real.pi)) (j : ι) (hr : 0<torusRadius θ) :
    ‖uncutStreamMultiplier σ j θ‖≤4*S/torusRadius θ := by
  have hd := denom_torusRadius_lower σ (fun j => (hσ j).1) θ
  have hd0 : 0<denom σ θ := (by positivity : 0<torusRadius θ^2/4).trans_le hd
  rw [uncutStreamMultiplier,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (hσ j).1),abs_of_pos hd0]
  calc
    _ ≤ S*torusRadius θ/(torusRadius θ^2/4) := by
      apply div_le_div₀ (mul_nonneg (zero_le_one.trans ((hσ j).1.trans (hσ j).2)) hr.le) _ (by positivity) hd
      exact mul_le_mul (hσ j).2 ((norm_one_sub_fourier_le _).trans (norm_coord_le_torusRadius _ _)) (norm_nonneg _) (by linarith [(hσ j).1,(hσ j).2])
    _ = _ := by field_simp


theorem norm_uncutStreamMultiplier_shift_sub_le (hι : Fintype.card ι=2)
    (σ : ι→ℝ) {S : ℝ} (hS : 1≤S) (hσ : ∀ j,1≤σ j ∧ σ j≤S)
    (θ t : ι→AddCircle (2*Real.pi)) (j : ι) (hr : 0<torusRadius θ)
    (ht : torusRadius t≤torusRadius θ/2) :
    ‖uncutStreamMultiplier σ j (θ+t)-uncutStreamMultiplier σ j θ‖≤
      400*S^2*torusRadius t/torusRadius θ^2 := by
  let r := torusRadius θ
  let r' := torusRadius (θ+t)
  let δ := torusRadius t
  let d := denom σ θ
  let d' := denom σ (θ+t)
  let b := (σ j:ℂ)*(1-fourier 1 (θ j))
  let a := (σ j:ℂ)*(1-fourier 1 ((θ+t) j))
  have hδ : 0≤δ := torusRadius_nonneg _
  have hrlo : r/2≤r' := by
    have h := torusRadius_shift_lower θ t
    change r-δ≤r' at h
    change δ≤r/2 at ht
    linarith
  have hrhi : r'≤2*r := by
    have h := torusRadius_add_le θ t
    change r'≤r+δ at h
    change δ≤r/2 at ht
    linarith
  have hd : r^2/4≤d := denom_torusRadius_lower σ (fun j => (hσ j).1) θ
  have hd' : r^2/16≤d' := by
    have h := denom_torusRadius_lower σ (fun j => (hσ j).1) (θ+t)
    change r'^2/4≤d' at h
    have hh := pow_le_pow_left₀ (by linarith : 0≤r/2) hrlo 2
    linarith
  have hd0 : 0<d := (by positivity : 0<r^2/4).trans_le hd
  have hd0' : 0<d' := (by positivity : 0<r^2/16).trans_le hd'
  have hdiff : |d-d'|≤6*S*δ*r := by
    rw [abs_sub_comm]
    have h := denom_shift_sub_le σ (fun j => ⟨zero_le_one.trans (hσ j).1,(hσ j).2⟩)
      (zero_le_one.trans hS) θ t
    rw [hι,Nat.cast_ofNat] at h
    change |d'-d|≤2*S*δ*(r'+r) at h
    refine h.trans ?_
    calc
      _ ≤ 2*S*δ*(2*r+r) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hb : ‖b‖≤S*r := by
    rw [show b=(σ j:ℂ)*(1-fourier 1 (θ j)) from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans (hσ j).1)]
    exact mul_le_mul (hσ j).2 ((norm_one_sub_fourier_le _).trans (norm_coord_le_torusRadius _ _)) (norm_nonneg _) (zero_le_one.trans hS)
  have hab : ‖a-b‖≤S*δ := by
    have he : a-b=-(σ j:ℂ)*(fourier 1 (θ j+t j)-fourier 1 (θ j)) := by
      dsimp [a,b]
      ring
    rw [he,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (hσ j).1)]
    exact mul_le_mul (hσ j).2 ((norm_fourier_shift_sub_le _ _).trans (norm_coord_le_torusRadius _ _)) (norm_nonneg _) (zero_le_one.trans hS)
  change ‖a/(d':ℂ)-b/(d:ℂ)‖≤400*S^2*δ/r^2
  refine (norm_div_sub_div_le a b hd0' hd0).trans ?_
  calc
    _ ≤ (S*δ)/(r^2/16)+(S*r)*(6*S*δ*r)/((r^2/16)*(r^2/4)) := by
      apply add_le_add
      · exact div_le_div₀ (by positivity) hab (by positivity) hd'
      · apply div_le_div₀ (by positivity) (mul_le_mul hb hdiff (abs_nonneg _) (by positivity)) (by positivity)
        exact mul_le_mul hd' hd (by positivity) hd0'.le
    _ = (16*S+384*S^2)*δ/r^2 := by field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hδ
      nlinarith [mul_nonneg (sub_nonneg.mpr hS) (zero_le_one.trans hS)]

theorem continuous_torusRadius :
    Continuous (torusRadius : (ι → AddCircle (2*Real.pi)) → ℝ) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ => ((continuous_apply j).norm).pow 2)

theorem mem_ballComplCutoff_iff_radius {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j)
    {r : ℝ} (hr : 0 < r) (θ : ι → AddCircle (2*Real.pi)) :
    θ ∈ (ballComplCutoff (T := 2*Real.pi) hσ hr).set ↔ r ≤ torusRadius θ := by
  rw [ballComplCutoff_set]
  change (r^2 ≤ ∑ j, ‖θ j‖^2) ↔ _
  rw [← torusRadius_sq]
  exact (sq_le_sq₀ hr.le (torusRadius_nonneg θ))

theorem measureReal_torusRadius_lt (hι : Fintype.card ι=2)
    {r : ℝ} (hr : 0<r) (hr1 : r≤1) :
    (torusMeasure ι (2*Real.pi)).real {θ | torusRadius θ<r}=r^2/(4*Real.pi) := by
  have h := cutoff_compl_measure_real (ι := ι) hι (show 0<r^2 by positivity)
    (show r^2≤1 by nlinarith)
  dsimp only at h
  simp only [ballComplCutoff_set, Real.sq_sqrt (sq_nonneg r)] at h
  convert h using 2
  ext θ
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, ← torusRadius_sq]
  exact (sq_lt_sq₀ (torusRadius_nonneg θ) hr.le).symm

theorem measurableSet_torusRadius_lt (r : ℝ) :
    MeasurableSet {θ : ι→AddCircle (2*Real.pi) | torusRadius θ<r} :=
  measurableSet_lt continuous_torusRadius.measurable measurable_const

theorem measurableSet_torusRadius_ge (r : ℝ) :
    MeasurableSet {θ : ι→AddCircle (2*Real.pi) | r≤torusRadius θ} :=
  measurableSet_le measurable_const continuous_torusRadius.measurable

theorem measureReal_torusRadius_band (hι : Fintype.card ι=2)
    {r δ : ℝ} (hr : 0<r) (hδ : 0≤δ) (hδr : δ<r) (hr1 : r+δ≤1) :
    (torusMeasure ι (2*Real.pi)).real {θ | r-δ≤torusRadius θ ∧ torusRadius θ<r+δ}
      = r*δ/Real.pi := by
  let μ := torusMeasure ι (2*Real.pi)
  let A := {θ : ι→AddCircle (2*Real.pi) | torusRadius θ<r+δ}
  let B := {θ : ι→AddCircle (2*Real.pi) | torusRadius θ<r-δ}
  have hBA : B⊆A := by
    intro θ h
    change torusRadius θ<r-δ at h
    change torusRadius θ<r+δ
    linarith
  have hm : MeasurableSet B := measurableSet_torusRadius_lt _
  have he : {θ : ι→AddCircle (2*Real.pi) | r-δ≤torusRadius θ ∧ torusRadius θ<r+δ}=A\B := by
    ext θ
    simp [A,B,not_lt,and_comm]
  rw [he, measureReal_def, measure_sdiff hBA hm.nullMeasurableSet (measure_ne_top μ B),
    ENNReal.toReal_sub_of_le (measure_mono hBA) (measure_ne_top μ A)]
  change μ.real A-μ.real B=_
  rw [measureReal_torusRadius_lt hι (by linarith) hr1,
    measureReal_torusRadius_lt hι (by linarith) (by linarith)]
  field_simp
  ring


theorem denom_half_le_torusRadius_sq (θ : ι→AddCircle (2*Real.pi)) :
    denom (fun _ => (1/2:ℝ)) θ ≤ torusRadius θ^2 := by
  rw [denom, torusRadius_sq]
  apply Finset.sum_le_sum
  intro j _
  have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_one_sub_fourier_le (θ j))
  linarith [sq_nonneg ‖θ j‖]

theorem norm_sq_inverseCutMul_integral_le (hι : Fintype.card ι=2)
    {r : ℝ} (hr : 0<r) (hr1 : r≤1) :
    let K := ballComplCutoff (T:=2*Real.pi) (fun _ : ι => by norm_num : ∀ _ : ι, 0<(1/2:ℝ)) hr
    (∫ θ, ‖inverseCutMul K θ‖^2 ∂torusMeasure ι (2*Real.pi))≤Real.pi^3/16*(r^2)⁻¹ := by
  dsimp only
  let σ : ι→ℝ := fun _ => 1/2
  let K := ballComplCutoff (T:=2*Real.pi) (show ∀ j,0<σ j from fun _ => by norm_num [σ]) hr
  have h := cutoff_inverseEnergy_le hι (show 0<r^2 by positivity) (show r^2≤1 by nlinarith)
  dsimp only at h
  have he : (ballComplCutoff (T := 2*Real.pi)
      (fun _ : ι => by norm_num : ∀ _ : ι, 0<(1/2:ℝ)) (Real.sqrt_pos.2 (show 0<r^2 by positivity))).set=K.set := by
    simp only [K, ballComplCutoff_set, Real.sq_sqrt (sq_nonneg r)]
  rw [he] at h
  refine le_trans (le_of_eq ?_) h
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun θ => ?_)
  change ‖inverseCutMul K θ‖^2=_
  by_cases ht : θ∈K.set
  · rw [inverseCutMul, indicator_of_mem ht, indicator_of_mem ht,norm_inv,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_pos (K.bound_pos.trans_le (K.le_denom θ ht))]
  · rw [inverseCutMul, indicator_of_notMem ht, indicator_of_notMem ht,norm_zero,zero_pow (by decide : 2≠0)]

theorem inverse_radius_sq_le_norm_inverseCutMul {r : ℝ} (hr : 0<r)
    (θ : ι→AddCircle (2*Real.pi)) (ht : r≤torusRadius θ) :
    (torusRadius θ^2)⁻¹≤‖inverseCutMul (ballComplCutoff (T:=2*Real.pi)
      (fun _ : ι => by norm_num : ∀ _ : ι, 0<(1/2:ℝ)) hr) θ‖ := by
  let K := ballComplCutoff (T:=2*Real.pi) (fun _ : ι => by norm_num : ∀ _ : ι, 0<(1/2:ℝ)) hr
  have hθ : θ∈K.set := (mem_ballComplCutoff_iff_radius _ hr θ).mpr ht
  change _≤‖inverseCutMul K θ‖
  rw [inverseCutMul, indicator_of_mem hθ,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (K.bound_pos.trans_le (K.le_denom θ hθ))]
  apply inv_anti₀ (K.bound_pos.trans_le (K.le_denom θ hθ))
  exact denom_half_le_torusRadius_sq θ


theorem norm_cutMul_shift_sub_sq_le (hι : Fintype.card ι=2)
    (σ : ι→ℝ) {S r : ℝ} (hS : 1≤S) (hσ : ∀ j,1≤σ j ∧ σ j≤S)
    (hr : 0<r) (θ t : ι→AddCircle (2*Real.pi)) (j : ι) (ht : torusRadius t≤r/2) :
    let K := ballComplCutoff (T:=2*Real.pi) (fun j => zero_lt_one.trans_le (hσ j).1) hr
    let K₀ := ballComplCutoff (T:=2*Real.pi) (fun _ : ι => by norm_num : ∀ _ : ι, 0<(1/2:ℝ)) hr
    let δ := torusRadius t
    ‖cutMul σ K.set j (θ+t)-cutMul σ K.set j θ‖^2≤
      {x | r-δ≤torusRadius x ∧ torusRadius x<r+δ}.indicator (fun _ => (4*S/r)^2) θ+
        (400*S^2*δ)^2*‖inverseCutMul K₀ θ‖^2 := by
  dsimp only
  let K := ballComplCutoff (T:=2*Real.pi) (fun j => zero_lt_one.trans_le (hσ j).1) hr
  let K₀ := ballComplCutoff (T:=2*Real.pi) (fun _ : ι => by norm_num : ∀ _ : ι, 0<(1/2:ℝ)) hr
  let δ := torusRadius t
  let A := {x : ι→AddCircle (2*Real.pi) | r-δ≤torusRadius x ∧ torusRadius x<r+δ}
  change ‖cutMul σ K.set j (θ+t)-cutMul σ K.set j θ‖^2≤
    A.indicator (fun _ => (4*S/r)^2) θ+(400*S^2*δ)^2*‖inverseCutMul K₀ θ‖^2
  have hA : 0≤A.indicator (fun _ => (4*S/r)^2) θ := indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hB : 0≤(400*S^2*δ)^2*‖inverseCutMul K₀ θ‖^2 := by positivity
  have hδ : 0≤δ := torusRadius_nonneg _
  have hcut : ∀ x, x∈K.set ↔ r≤torusRadius x := mem_ballComplCutoff_iff_radius _ hr
  have huncut : ∀ x∈K.set, ‖uncutStreamMultiplier σ j x‖≤4*S/r := by
    intro x hx
    have hp := (hcut x).mp hx
    exact (norm_uncutStreamMultiplier_le σ hσ x j (hr.trans_le hp)).trans
      (div_le_div_of_nonneg_left (by positivity) hr hp)
  have hupper := torusRadius_add_le θ t
  have hlower := torusRadius_shift_lower θ t
  by_cases hθ : θ∈K.set <;> by_cases hθt : θ+t∈K.set
  · rw [cutMul,cutMul,indicator_of_mem hθt,indicator_of_mem hθ]
    change ‖uncutStreamMultiplier σ j (θ+t)-uncutStreamMultiplier σ j θ‖^2≤_
    have hh := (hcut θ).mp hθ
    have he := norm_uncutStreamMultiplier_shift_sub_le hι σ hS hσ θ t j (hr.trans_le hh)
      (ht.trans (by linarith))
    have hi := inverse_radius_sq_le_norm_inverseCutMul hr θ hh
    have hb : ‖uncutStreamMultiplier σ j (θ+t)-uncutStreamMultiplier σ j θ‖ ≤
        (400*S^2*δ)*‖inverseCutMul K₀ θ‖ :=
      he.trans (by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hi (by positivity))
    have hbs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb
    rw [mul_pow] at hbs
    linarith
  · rw [cutMul,cutMul,indicator_of_notMem hθt,indicator_of_mem hθ,zero_sub,norm_neg]
    change ‖uncutStreamMultiplier σ j θ‖^2≤_
    have hh := (hcut θ).mp hθ
    have hh' := lt_of_not_ge (fun h => hθt ((hcut (θ+t)).mpr h))
    have hmem : θ∈A := ⟨by linarith,by linarith⟩
    rw [indicator_of_mem hmem]
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (huncut θ hθ)
    linarith
  · rw [cutMul,cutMul,indicator_of_mem hθt,indicator_of_notMem hθ,sub_zero]
    change ‖uncutStreamMultiplier σ j (θ+t)‖^2≤_
    have hh := lt_of_not_ge (fun h => hθ ((hcut θ).mpr h))
    have hh' := (hcut (θ+t)).mp hθt
    have hmem : θ∈A := ⟨by linarith,by linarith⟩
    rw [indicator_of_mem hmem]
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (huncut (θ+t) hθt)
    linarith
  · rw [cutMul,cutMul,indicator_of_notMem hθt,indicator_of_notMem hθ,sub_zero,norm_zero,zero_pow (by decide : 2≠0)]
    exact add_nonneg hA hB


private theorem norm_sq_torusLp_integral (f : Lp ℂ 2 (torusMeasure ι (2*Real.pi))) :
    ‖f‖^2=∫ θ, ‖f θ‖^2 ∂torusMeasure ι (2*Real.pi) := by
  apply Complex.ofReal_injective
  calc
    ((‖f‖^2:ℝ):ℂ) = inner ℂ f f := by
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) f).symm
    _ = _ := by
      rw [L2.inner_def,← integral_complex_ofReal]
      exact integral_congr_ae (Filter.Eventually.of_forall fun θ => by
        change inner ℂ (f θ) (f θ)=((‖f θ‖^2:ℝ):ℂ)
        rw [Complex.ofReal_pow]
        exact inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (f θ))

/-- Squared translation bound for the full cutoff multiplier on the two-dimensional torus. -/
theorem norm_sq_torusTranslate_cutLp_sub_le (hι : Fintype.card ι=2)
    (σ : ι→ℝ) {S r : ℝ} (hS : 1≤S) (hσ : ∀ j,1≤σ j ∧ σ j≤S)
    (hr : 0<r) (hr1 : r≤1/2) (t : ι→AddCircle (2*Real.pi)) (j : ι)
    (ht : torusRadius t≤r/2) :
    let K := ballComplCutoff (T:=2*Real.pi) (fun j => zero_lt_one.trans_le (hσ j).1) hr
    ‖torusTranslate t (cutLp K j)-cutLp K j‖^2≤
      1000000*S^4*(torusRadius t/r+(torusRadius t/r)^2) := by
  dsimp only
  let μ := torusMeasure ι (2*Real.pi)
  let K := ballComplCutoff (T:=2*Real.pi) (fun j => zero_lt_one.trans_le (hσ j).1) hr
  let K₀ := ballComplCutoff (T:=2*Real.pi) (fun _ : ι => by norm_num : ∀ _ : ι, 0<(1/2:ℝ)) hr
  let δ := torusRadius t
  let A := {x : ι→AddCircle (2*Real.pi) | r-δ≤torusRadius x ∧ torusRadius x<r+δ}
  let f := cutLp K j
  let F := torusTranslate t f-f
  let g := A.indicator (fun _ => (4*S/r)^2)
  let h := fun θ => (400*S^2*δ)^2*‖inverseCutMul K₀ θ‖^2
  have hδ : 0≤δ := torusRadius_nonneg _
  change ‖F‖^2≤1000000*S^4*(δ/r+(δ/r)^2)
  have hA : MeasurableSet A := (measurableSet_torusRadius_ge (ι:=ι) (r-δ)).inter
    (measurableSet_torusRadius_lt (r+δ))
  have hgi : Integrable g μ := (integrable_const _).indicator hA
  have hhi : Integrable h μ := by
    apply Integrable.const_mul
    exact (memLp_inverseCutMul K₀).integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hFi : Integrable (fun θ => ‖F θ‖^2) μ :=
    (Lp.memLp F).integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hco : ⇑f=ᵐ[μ] cutMul σ K.set j :=
    (memLp_cutMul σ K.measurableSet' K.bound_pos K.le_denom j 2).coeFn_toLp
  have hmain : ∀ᵐ θ ∂μ, ‖F θ‖^2≤g θ+h θ := by
    filter_upwards [Lp.coeFn_sub (torusTranslate t f) f,coeFn_torusTranslate t f,
      (measurePreserving_torus_add t).quasiMeasurePreserving.ae hco,hco] with θ h1 h2 h3 h4
    change F θ=(torusTranslate t f) θ-f θ at h1
    rw [h1,h2,h3,h4]
    exact norm_cutMul_shift_sub_sq_le hι σ hS hσ hr θ t j ht
  rw [norm_sq_torusLp_integral]
  refine (integral_mono_ae hFi (hgi.add hhi) hmain).trans ?_
  change (∫ θ,g θ+h θ ∂μ)≤_
  rw [integral_add hgi hhi]
  have hg : (∫ θ,g θ ∂μ)=(4*S/r)^2*(r*δ/Real.pi) := by
    rw [show g=A.indicator (fun _ => (4*S/r)^2) from rfl,integral_indicator_const _ hA,
      smul_eq_mul,measureReal_torusRadius_band hι hr hδ (by linarith) (by linarith)]
    ring
  have hh : (∫ θ,h θ ∂μ)≤(400*S^2*δ)^2*(Real.pi^3/16*(r^2)⁻¹) := by
    rw [show h=(fun θ => (400*S^2*δ)^2*‖inverseCutMul K₀ θ‖^2) from rfl,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (norm_sq_inverseCutMul_integral_le hι hr (by linarith)) (sq_nonneg _)
  rw [hg]
  refine (add_le_add le_rfl hh).trans ?_
  have hS0 : 0≤S := zero_le_one.trans hS
  have hS2 : S^2≤S^4 := by nlinarith [mul_nonneg (sq_nonneg S) (show 0≤S^2-1 by nlinarith)]
  have hp := Real.pi_gt_three
  have hp4 := Real.pi_lt_four
  have hp3 : Real.pi^3≤64 := by
    have h1 : Real.pi^2≤16 := by nlinarith
    calc
      _ = Real.pi^2*Real.pi := by ring
      _ ≤ 16*4 := mul_le_mul h1 hp4.le Real.pi_pos.le (by norm_num)
      _ = _ := by norm_num
  have hc : 16/Real.pi≤16 := by
    apply div_le_self (by norm_num)
    linarith
  calc
    _ = (16/Real.pi)*S^2*(δ/r)+160000*S^4*(δ/r)^2*(Real.pi^3/16) := by
      field_simp
      ring
    _ ≤ 16*S^4*(δ/r)+160000*S^4*(δ/r)^2*4 := by
      gcongr
      linarith
    _ ≤ _ := by
      nlinarith [mul_nonneg (pow_nonneg hS0 4) (div_nonneg hδ hr.le),
        mul_nonneg (pow_nonneg hS0 4) (sq_nonneg (δ/r))]


theorem torusRadius_tailShift_le (e : Fin 2≃ι) {D t u : ℝ} (hD : 1≤D)
    (ht : t∈Icc (-1:ℝ) 1) (hu : u∈Icc (-1:ℝ) 1) :
    torusRadius (tailShift e D t u)≤2/D := by
  have hD0 : 0<D := zero_lt_one.trans_le hD
  have hcoord : ∀ j, ‖tailShift e D t u j‖≤1/D := by
    intro j
    have hb : |if e.symm j=0 then t/D else u/D|≤1/D := by
      split_ifs
      · rw [abs_div,abs_of_pos hD0]
        exact div_le_div_of_nonneg_right (abs_le.mpr ht) hD0.le
      · rw [abs_div,abs_of_pos hD0]
        exact div_le_div_of_nonneg_right (abs_le.mpr hu) hD0.le
    rw [tailShift, (AddCircle.norm_coe_eq_abs_iff _ (by positivity : (2*Real.pi)≠0)).mpr]
    · exact hb
    · rw [abs_of_pos (by positivity : 0<2*Real.pi),show 2*Real.pi/2=Real.pi by ring]
      apply hb.trans
      have h := (div_le_one hD0).mpr hD
      linarith [Real.pi_gt_three]
  apply (sq_le_sq₀ (torusRadius_nonneg _) (by positivity)).mp
  rw [torusRadius_sq]
  calc
    _ ≤ ∑ _j : ι, (1/D)^2 := Finset.sum_le_sum fun j _ =>
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hcoord j)
    _ = 2*(1/D)^2 := by simp [Fintype.card_congr e.symm]
    _ ≤ (2/D)^2 := by
      rw [div_pow,div_pow,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- The squared Fourier coefficient tail of the actual stream multiplier
is bounded by a constant times the reciprocal of the restriction distance. -/
theorem exists_cutLp_coeff_tail_bound :
    ∃ C : ℝ, 0<C ∧ ∀ (e : Fin 2≃ι) (σ : ι→ℝ) (S r D : ℝ)
      (_hS : 1≤S) (hσ : ∀ j,1≤σ j ∧ σ j≤S) (hr : 0<r)
      (_hr1 : r≤1/2) (_hD : 4/r≤D) (j : ι),
      let K := ballComplCutoff (T:=2*Real.pi) (fun j => zero_lt_one.trans_le (hσ j).1) hr
      (∑' k : ι→ℤ, if 1<((k (e 0):ℝ)/D)^2+((k (e 1):ℝ)/D)^2
        then ‖torusCoeff (cutLp K j) k‖^2 else 0)≤C*S^4/(D*r) := by
  obtain ⟨C,hC,h⟩ := exists_torusCoeff_tail_bound (ι:=ι)
  refine ⟨3000000*C,by positivity,?_⟩
  intro e σ S r D hS hσ hr hr1 hD j
  dsimp only
  have hι : Fintype.card ι=2 := by rw [Fintype.card_congr e.symm]; rfl
  have hDr : 4≤D*r := (div_le_iff₀ hr).mp hD
  have hD0 : 1≤D := by
    have h : 1≤4/r := (le_div_iff₀ hr).mpr (by linarith)
    exact h.trans hD
  have hDpos : 0<D := zero_lt_one.trans_le hD0
  have hS0 := zero_le_one.trans hS
  let K := ballComplCutoff (T:=2*Real.pi) (fun j => zero_lt_one.trans_le (hσ j).1) hr
  refine (h e (cutLp K j) D (3000000*S^4/(D*r)) ?_).trans_eq (by ring)
  intro t ht u hu
  let x := tailShift e D t u
  have hx := torusRadius_tailShift_le e hD0 ht hu
  have hx' : torusRadius x≤r/2 := hx.trans ((div_le_iff₀ hDpos).mpr (by nlinarith))
  have hy : torusRadius x/r≤2/(D*r) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hx hr.le
  have hy0 : 0≤torusRadius x/r := div_nonneg (torusRadius_nonneg _) hr.le
  have hy1 : torusRadius x/r≤1/2 := (div_le_iff₀ hr).mpr (by linarith)
  refine (norm_sq_torusTranslate_cutLp_sub_le hι σ hS hσ hr hr1 x j hx').trans ?_
  have hz : (torusRadius x/r)^2≤(torusRadius x/r)/2 := by
    nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hy1)]
  calc
    _ ≤ 1000000*S^4*(3/2*(torusRadius x/r)) := by
      gcongr
      linarith
    _ ≤ 1000000*S^4*(3/2*(2/(D*r))) := by gcongr
    _ = _ := by ring

end OrientedLines.Analysis

open MeasureTheory Set
open scoped ENNReal
namespace OrientedLines.Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {ι : Type*} [Fintype ι]
theorem measure_torusRadius_eq_zero (hι : Fintype.card ι=2)
    {r : ℝ} (hr : 0<r) (hr1 : r≤1/2) :
    torusMeasure ι (2*Real.pi) {θ | torusRadius θ=r}=0 := by
  let μ := torusMeasure ι (2*Real.pi)
  let A := {θ : ι→AddCircle (2*Real.pi) | torusRadius θ=r}
  have hA : μ.real A≤0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ := min (r/2) (ε*Real.pi/(2*r))
    have hδ : 0<δ := lt_min (by positivity) (by positivity)
    have hδr : δ≤r/2 := min_le_left ..
    have hδε : δ≤ε*Real.pi/(2*r) := min_le_right ..
    let B := {θ : ι→AddCircle (2*Real.pi) | r-δ≤torusRadius θ ∧ torusRadius θ<r+δ}
    have hAB : A⊆B := fun θ h => by
      change torusRadius θ=r at h
      exact ⟨by linarith,by linarith⟩
    have h := ENNReal.toReal_mono (measure_ne_top μ B) (measure_mono hAB : μ A≤μ B)
    change μ.real A≤μ.real B at h
    rw [measureReal_torusRadius_band hι hr hδ.le (by linarith) (by linarith)] at h
    have hp : 0<2*r := by positivity
    have hδ' := (le_div_iff₀ hp).mp hδε
    refine h.trans ?_
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith [mul_nonneg hε.le Real.pi_pos.le]
  have hAz : μ.real A=0 := le_antisymm hA (by positivity)
  change μ A=0
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  change ENNReal.ofReal (μ.real A)=0
  rw [hAz,ENNReal.ofReal_zero]


/-- The open and closed versions of the radial cutoff have the same multiplier
as elements of the normalized torus L² space. -/
theorem ae_cutMul_strict_ballCompl_eq (hι : Fintype.card ι=2)
    (σ : ι→ℝ) (hσ : ∀ j,0<σ j) {r : ℝ} (hr : 0<r) (hr1 : r≤1/2) (j : ι) :
    cutMul σ (ballComplCutoff (T:=2*Real.pi) hσ hr).set j
      =ᵐ[torusMeasure ι (2*Real.pi)] cutMul σ {θ | r<torusRadius θ} j := by
  have h : ∀ᵐ θ ∂torusMeasure ι (2*Real.pi), torusRadius θ≠r := by
    rw [ae_iff]
    simpa only [not_ne_iff] using measure_torusRadius_eq_zero hι hr hr1
  filter_upwards [h] with θ hθ
  by_cases ht : r≤torusRadius θ
  · have hmem : θ∈(ballComplCutoff (T:=2*Real.pi) hσ hr).set :=
      (mem_ballComplCutoff_iff_radius hσ hr θ).mpr ht
    rw [cutMul,cutMul,indicator_of_mem hmem,
      indicator_of_mem (show θ∈{x | r<torusRadius x} from lt_of_le_of_ne ht (Ne.symm hθ))]
  · have hmem : θ∉(ballComplCutoff (T:=2*Real.pi) hσ hr).set :=
      fun hh => ht ((mem_ballComplCutoff_iff_radius hσ hr θ).mp hh)
    rw [cutMul,cutMul,indicator_of_notMem hmem,indicator_of_notMem (show θ∉{x | r<torusRadius x}
      from fun hh => ht hh.le)]

end OrientedLines.Analysis
