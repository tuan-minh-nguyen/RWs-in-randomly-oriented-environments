module

public import OrientedLines.Model.CorrectorData
public import OrientedLines.Model.CorrectorScale
public import OrientedLines.Model.CorrectorGoodEvent
public import OrientedLines.Model.CutoffMaximum
public import OrientedLines.Model.ExceptionalMoments

/-! # Moments of the maxima of the minimizing potentials -/

@[expose] public section
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

private theorem lpNorm_mul_const_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℝ≥0∞} (c : ℝ) (hc : 0≤c) (f : Ω→ℝ) :
    lpNorm (fun ω=>c*f ω) r μ = c*lpNorm f r μ := by
  simpa only [Pi.smul_def,smul_eq_mul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hc] using
    lpNorm_const_smul (p:=r) c f μ

/-- The maximum moment estimate of Proposition 5.1 at all positive even integer orders. -/
theorem exists_corrector_maximum_even_moment {dfix : ℕ} (hd : dfix=2∨dfix=3)
    (k : ℕ) (hk : 1≤k) :
    ∃ A > 0, ∀ᶠ l : ℕ in atTop,
      let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
      let m := dyadicMultipliers (S:=S) dfix (by exact dyadicDiffusivity_pos _ _ _) (by norm_num : (0:ℝ)<1) l
      ∀ (U : Box 3) (_hs : ∀ i, U.size i=2^l) (hU : 0<U.volume)
        (p q : Axis→ℝ), CorrectorDatum dfix S p q →
        let M := fun ω=>U.correctorMaximum hU (multiplierPlaquette m ω) (p,q)
        MemLp M ((2*k:ℕ):ℝ≥0∞) (environmentLaw dfix) ∧
          lpNorm M ((2*k:ℕ):ℝ≥0∞) (environmentLaw dfix) ≤ A*(2:ℝ)^l*S^2 := by
  obtain ⟨C,hC,hRange⟩ := exists_corrector_scale_range hd
  obtain ⟨D,hD,hgood⟩ := Box.exists_correctorMaximum_good_constant
  obtain ⟨B,hB,hK⟩ := exists_cutoff_maximum_moment_constant C hC (2*k) (by omega)
  let H := 8*(2+2304*(Real.exp 2)^2*(2*Real.pi*(5*C)))
  let A := D*(6*Real.sqrt (H*k)+48*B+7)+24*Real.sqrt (H*(2*k:ℕ))
  refine ⟨A,by dsimp [A,H]; positivity,?_⟩
  filter_upwards [hRange,eventually_corrector_moser_small,eventually_corrector_bad_probability (8*k)] with l hr hsmall hprob
  dsimp only
  intro U hs hU p q hP
  let R : ℝ := (2:ℝ)^l
  let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<S) (by norm_num : (0:ℝ)<1) l
  let κ := multiplierPlaquette m
  let M := fun ω=>U.correctorMaximum hU (κ ω) (p,q)
  let E := fun ω=>U.coarseForm (fun _ _=>1) (κ ω) p q
  let K := fun ω=>U.maxPlaquetteAbs (κ ω)
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  have hS0 : 0<S := by linarith
  have hS2 : S≤S^2 := by nlinarith only [hS,sq_nonneg (S-1)]
  have hR : 0<R := by dsimp [R]; positivity
  have hR1 : 1≤R := one_le_pow₀ (by norm_num)
  have hE0 (ω) : 0≤E ω := U.coarseForm_nonneg (fun _ _=>zero_le_one) _ _ _
  have hK0 (ω) : 0≤K ω := U.maxPlaquetteAbs_nonneg _
  have hM0 (ω) : 0≤M ω := U.correctorMaximum_nonneg _ _ _
  have hM : Measurable M := U.measurable_correctorMaximum hU (measurable_multiplierPlaquette m) (p,q)
  have hE (n : ℕ) (hn : 1≤n) : MemLp E n (environmentLaw dfix) ∧
      lpNorm E n (environmentLaw dfix) ≤ H*(n:ℝ)*S^2 := corrector_energy_moments hd C hC U l hs S hS hr n hn p q hP
  have hK' : MemLp K ((2*k:ℕ):ℝ≥0∞) (environmentLaw dfix) ∧
      lpNorm K ((2*k:ℕ):ℝ≥0∞) (environmentLaw dfix) ≤ B*S^2 := hK hd l U hs S hS hr
  have hP' := correctorDatum_bounds hS hP
  let Z := fun ω=>Real.sqrt (E ω)
  have hZ (n : ℕ) (hn : 1≤n) : MemLp Z ((2*n:ℕ):ℝ≥0∞) (environmentLaw dfix) ∧
      lpNorm Z ((2*n:ℕ):ℝ≥0∞) (environmentLaw dfix) ≤ Real.sqrt (H*(n:ℝ))*S := by
    have hh := lpNorm_sqrt_nonneg_nat hn (hE n hn).1 hE0
    refine ⟨hh.1,?_⟩
    change lpNorm (fun ω=>Real.sqrt (E ω)) _ _ ≤ _
    rw [hh.2]
    exact (Real.sqrt_le_sqrt (hE n hn).2).trans_eq
      (by rw [Real.sqrt_mul (by dsimp [H]; positivity),Real.sqrt_sq hS0.le])
  let σ := lineStreamDiagonal dfix S 1
  let Kc := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi) (σ:=σ i) (lineStreamDiagonal_pos (dfix:=dfix) hS0 (by norm_num) i)
    (show 0<(2:ℝ)⁻¹^l by positivity)
  let t := (Real.sqrt R)⁻¹
  let bad := {ω : Environment dfix | ∃ x ∈ U.interior, ∃ i : Axis,
    1/2+t/2 < |cutoffFineDrift σ Kc i (translate x ω)|}
  have hbad := dyadic_corrector_bad_event (dfix:=dfix) U l hs S hS0
  change MeasurableSet bad ∧ _ at hbad
  have hbadp : (environmentLaw dfix).real bad ≤ (R⁻¹)^(8*k) := hbad.2.trans hprob
  let X := fun ω=>D*R*(6*Z ω+48*K ω+7*S)
  let Y := fun ω=>24*R^3*Z ω
  have hgood' : ∀ᵐ ω ∂environmentLaw dfix, ω∉bad → M ω≤X ω := by
    filter_upwards [ae_cutoff_stream_curl σ Kc] with ω hcurl hω
    let v := fun x i=>cutoffFineDrift σ Kc i (translate x ω)
    have hε (x) (hx : x∈U.interior) (i : Axis) : |v x i|≤1/2+t := by
      have hh : |v x i|≤1/2+t/2 := le_of_not_gt (fun hi=>hω ⟨x,hx,i,hi⟩)
      have ht : 0≤t := by dsimp [t]; positivity
      linarith only [hh,ht]
    have hh := hgood U (2^l) (by positivity) hs hU (κ ω) hcurl.1 v hcurl.2.1 hcurl.2.2
      t (by dsimp [t]; positivity) hε (by simpa only [Nat.cast_pow,Nat.cast_ofNat,t,R] using hsmall) p q
    simp only [Nat.cast_pow,Nat.cast_ofNat] at hh
    change M ω≤D*R*(6*Z ω+((∑ j,|q j|)+8*(∑ j,|p j|)*K ω)+1) at hh
    have hmul := mul_le_mul_of_nonneg_right hP'.2.1 (show 0≤8*K ω by exact mul_nonneg (by norm_num) (hK0 ω))
    exact hh.trans (mul_le_mul_of_nonneg_left
      (by nlinarith only [hmul,hP'.2.2,hS]) (mul_nonneg hD.le hR.le))
  have hbad' : ∀ᵐ ω ∂environmentLaw dfix, ω∈bad → M ω≤Y ω := Filter.Eventually.of_forall fun ω _=>by
    have hh := U.correctorMaximum_bad_le (2^l) (by positivity) hs hU (κ ω) p q
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh
  let μ := environmentLaw dfix
  let r : ℝ≥0∞ := ((2*k:ℕ):ℝ≥0∞)
  have hr1 : 1≤r := by dsimp [r]; exact_mod_cast (show 1≤2*k by omega)
  have hr0 : r≠0 := ne_of_gt (zero_lt_one.trans_le hr1)
  have hZk : MemLp Z r μ := (hZ k hk).1
  have hKr : MemLp K r μ := hK'.1
  have hC0 : 0≤7*S := by positivity
  have hcm : MemLp (fun _ : Environment dfix => 7*S) r μ := memLp_const _
  have hsum : MemLp (fun ω=>6*Z ω+48*K ω+7*S) r μ :=
    ((hZk.const_mul 6).add (hKr.const_mul 48)).add hcm
  have hX : MemLp X r μ := hsum.const_mul _
  have hX0 (ω) : 0≤X ω := mul_nonneg (mul_nonneg hD.le hR.le)
    (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num) (hK0 ω))) hC0)
  have hY : MemLp Y ((2*(2*k):ℕ):ℝ≥0∞) μ := (hZ (2*k) (by omega)).1.const_mul _
  have hY0 (ω) : 0≤Y ω := by dsimp [Y,Z]; positivity
  have he := lpNorm_exceptional_le (k:=2*k) (by omega) hM.aestronglyMeasurable hM0 hX hX0 hY hY0 bad hbad.1 hgood' hbad'
  refine ⟨he.1,he.2.trans ?_⟩
  have hXle : lpNorm X r μ ≤ D*R*(6*Real.sqrt (H*k)+48*B+7)*S^2 := by
    have h1 := lpNorm_add_le (g:=fun ω=>48*K ω) (hZk.const_mul 6) hr1
    have h2 := lpNorm_add_le (g:=fun _=>7*S) ((hZk.const_mul 6).add (hKr.const_mul 48)) hr1
    change lpNorm (fun ω=>6*Z ω+48*K ω) r μ ≤ _ at h1
    change lpNorm (fun ω=>6*Z ω+48*K ω+7*S) r μ ≤
      lpNorm (fun ω=>6*Z ω+48*K ω) r μ + lpNorm (fun _ : Environment dfix=>7*S) r μ at h2
    rw [lpNorm_mul_const_nonneg 6 (by norm_num),lpNorm_mul_const_nonneg 48 (by norm_num)] at h1
    rw [lpNorm_const hr0 (IsProbabilityMeasure.ne_zero μ),Real.norm_eq_abs,abs_of_nonneg hC0] at h2
    simp only [probReal_univ,Real.one_rpow,mul_one] at h2
    change lpNorm (fun ω=>D*R*(6*Z ω+48*K ω+7*S)) r μ ≤ _
    rw [lpNorm_mul_const_nonneg _ (mul_nonneg hD.le hR.le),mul_assoc (D*R)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hD.le hR.le)
    have hh := (hZ k hk).2
    change lpNorm Z r μ≤_ at hh
    have hZle := mul_le_mul_of_nonneg_left hh (show 0≤(6:ℝ) by norm_num)
    have hKle := mul_le_mul_of_nonneg_left hK'.2 (show 0≤(48:ℝ) by norm_num)
    change 48*lpNorm K r μ≤_ at hKle
    have hp1 := mul_le_mul_of_nonneg_left hS2 (show 0≤6*Real.sqrt (H*k) by positivity)
    nlinarith only [h1,h2,hZle,hKle,hp1,hS2]
  have hYle : lpNorm Y ((2*(2*k):ℕ):ℝ≥0∞) μ≤24*R^3*(Real.sqrt (H*(2*k:ℕ))*S) := by
    change lpNorm (fun ω=>24*R^3*Z ω) _ _≤_
    rw [lpNorm_mul_const_nonneg _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (hZ (2*k) (by omega)).2 (by positivity)
  have hroot : (μ.real bad)^(1/(2*((2*k:ℕ):ℝ)))≤(R⁻¹)^2 := by
    have h := Real.rpow_le_rpow measureReal_nonneg hbadp (by positivity : 0≤1/(2*((2*k:ℕ):ℝ)))
    refine h.trans_eq ?_
    rw [← Real.rpow_natCast (R⁻¹) (8*k),← Real.rpow_mul (by positivity : 0≤R⁻¹)]
    rw [show ((8*k:ℕ):ℝ)*(1/(2*((2*k:ℕ):ℝ)))=2 by push_cast; field_simp [show (k:ℝ)≠0 by exact_mod_cast (Nat.ne_of_gt hk)]; ring,
      Real.rpow_two]
  have hYprod := mul_le_mul hYle hroot (Real.rpow_nonneg measureReal_nonneg _) (by positivity : 0≤24*R^3*(Real.sqrt (H*(2*k:ℕ))*S))
  have hcancel : 24*R^3*(Real.sqrt (H*(2*k:ℕ))*S)*(R⁻¹)^2=24*Real.sqrt (H*(2*k:ℕ))*R*S := by
    field_simp [hR.ne']
  rw [hcancel] at hYprod
  change lpNorm X r μ + lpNorm Y ((2*(2*k):ℕ):ℝ≥0∞) μ * (μ.real bad)^(1/(2*((2*k:ℕ):ℝ)))≤A*R*S^2
  dsimp [A]
  have hlast := mul_le_mul_of_nonneg_left hS2 (show 0≤24*Real.sqrt (H*(2*k:ℕ))*R by positivity)
  nlinarith only [hXle,hYprod,hlast]

/-- Proposition 5.1, first assertion, for arbitrary real moment order. -/
theorem exists_corrector_maximum_moment {dfix : ℕ} (hd : dfix=2∨dfix=3)
    (k : ℝ) (hk : 1≤k) :
    ∃ A > 0, ∀ᶠ l : ℕ in atTop,
      let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
      let m := dyadicMultipliers (S:=S) dfix (by exact dyadicDiffusivity_pos _ _ _) (by norm_num : (0:ℝ)<1) l
      ∀ (U : Box 3) (_hs : ∀ i, U.size i=2^l) (hU : 0<U.volume)
        (p q : Axis→ℝ), CorrectorDatum dfix S p q →
        let M := fun ω=>U.correctorMaximum hU (multiplierPlaquette m ω) (p,q)
        MemLp M (ENNReal.ofReal k) (environmentLaw dfix) ∧
          lpNorm M (ENNReal.ofReal k) (environmentLaw dfix) ≤ A*(2:ℝ)^l*S^2 := by
  let n := ⌈k⌉₊
  have hn : 1≤n := by exact_mod_cast hk.trans (Nat.le_ceil k)
  obtain ⟨A,hA,h⟩ := exists_corrector_maximum_even_moment hd n hn
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with l hl
  dsimp only
  intro U hs hU p q hP
  have hh := hl U hs hU p q hP
  have he : ENNReal.ofReal k ≤ ((2*n:ℕ):ℝ≥0∞) :=
    ENNReal.ofReal_le_natCast.2 ((Nat.le_ceil k).trans (by exact_mod_cast (show n≤2*n by omega)))
  refine ⟨hh.1.mono_exponent he,?_⟩
  rw [← toReal_eLpNorm hh.1.aestronglyMeasurable]
  exact (ENNReal.toReal_mono hh.1.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le he hh.1.aestronglyMeasurable)).trans
      ((toReal_eLpNorm hh.1.aestronglyMeasurable).trans_le hh.2)

/-- Proposition 5.1, fourth moments of the gradients of the two minimizing potentials. -/
theorem exists_corrector_gradient_four_moment {dfix : ℕ} (hd : dfix=2∨dfix=3) :
    ∃ A > 0, ∀ᶠ l : ℕ in atTop,
      let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
      let m := dyadicMultipliers (S:=S) dfix (by exact dyadicDiffusivity_pos _ _ _) (by norm_num : (0:ℝ)<1) l
      ∀ (U : Box 3) (_hs : ∀ i, U.size i=2^l) (hU : 0<U.volume)
        (p q : Axis→ℝ), CorrectorDatum dfix S p q →
        let u := fun ω => (U.minimisingPotential hU (fun _ _=>zero_lt_one) (multiplierPlaquette m ω) (p,q) : Site 3→ℝ)
        let ψ := fun ω => U.secondMinimisingPotential hU zero_lt_one (multiplierPlaquette m ω) (p,q)
        let F := fun ω=>U.edgeInner (fun x i=>grad (u ω) x i^2) (fun x i=>grad (u ω) x i^2) +
          U.edgeInner (fun x i=>grad (ψ ω) x i^2) (fun x i=>grad (ψ ω) x i^2)
        Integrable F (environmentLaw dfix) ∧
          (∫ ω,F ω ∂environmentLaw dfix) ≤ A*((2:ℝ)^l)^2*S^6 := by
  obtain ⟨C,hC,hRange⟩ := exists_corrector_scale_range hd
  obtain ⟨B,hB,hMax⟩ := exists_corrector_maximum_even_moment hd 2 (by norm_num)
  let H := 8*(2+2304*(Real.exp 2)^2*(2*Real.pi*(5*C)))*2
  refine ⟨4*B^2*H,by dsimp [H]; positivity,?_⟩
  filter_upwards [hRange,hMax] with l hr hm
  dsimp only
  intro U hs hU p q hP
  let R : ℝ := (2:ℝ)^l
  let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<S) (by norm_num : (0:ℝ)<1) l
  let κ := multiplierPlaquette m
  let M := fun ω=>U.correctorMaximum hU (κ ω) (p,q)
  let E := fun ω=>U.coarseForm (fun _ _=>1) (κ ω) p q
  let u := fun ω => (U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ ω) (p,q) : Site 3→ℝ)
  let ψ := fun ω => U.secondMinimisingPotential hU zero_lt_one (κ ω) (p,q)
  let F := fun ω=>U.edgeInner (fun x i=>grad (u ω) x i^2) (fun x i=>grad (u ω) x i^2) +
          U.edgeInner (fun x i=>grad (ψ ω) x i^2) (fun x i=>grad (ψ ω) x i^2)
  let μ := environmentLaw dfix
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  have hsize : ∀ i, 0<U.size i := by intro i; rw [hs]; positivity
  have hM : MemLp M 4 μ ∧ lpNorm M 4 μ≤B*R*S^2 := by
    simpa only [show (2*2:ℕ)=4 by norm_num,Nat.cast_ofNat] using hm U hs hU p q hP
  have hE : MemLp E 2 μ ∧ lpNorm E 2 μ≤H*S^2 := by
    simpa only [Nat.cast_ofNat,H] using corrector_energy_moments hd C hC U l hs S hS hr 2 (by norm_num) p q hP
  have hsq := lpNorm_sq_eq_double (k:=2) (by norm_num) (show MemLp M ((2*2:ℕ):ℝ≥0∞) μ from hM.1)
  have hsq' : MemLp (fun ω=>M ω^2) ((2*1:ℕ):ℝ≥0∞) μ := by simpa using hsq.1
  have hp := lpNorm_product_le_of_double (k:=1) (by norm_num) hsq' (show MemLp E ((2*1:ℕ):ℝ≥0∞) μ from hE.1)
  let Z := fun ω=> M ω^2*E ω
  have hZ0 (ω) : 0≤Z ω := mul_nonneg (sq_nonneg _) (U.coarseForm_nonneg (fun _ _=>zero_le_one) _ _ _)
  have hZ : Integrable Z μ := hp.1.integrable (by norm_num)
  have hZle : (∫ ω,Z ω ∂μ) ≤ (lpNorm M 4 μ)^2 * lpNorm E 2 μ := by
    have hh := hp.2
    simp only [Nat.cast_one] at hh
    change lpNorm Z 1 μ ≤ _ at hh
    rw [lpNorm_one_eq_integral_norm hp.1.aestronglyMeasurable] at hh
    change (∫ ω,|Z ω| ∂μ) ≤ lpNorm (fun ω=>M ω^2) ((2:ℕ):ℝ≥0∞) μ * lpNorm E ((2:ℕ):ℝ≥0∞) μ at hh
    simp_rw [abs_of_nonneg (hZ0 _)] at hh
    rw [hsq.2] at hh
    simpa only [show (2*2:ℕ)=4 by norm_num,Nat.cast_ofNat] using hh
  have hF0 (ω) : 0≤F ω := add_nonneg (U.edgeInner_self_nonneg _) (U.edgeInner_self_nonneg _)
  have hFle (ω) : F ω≤4*Z ω := by
    have hh := U.corrector_grad_four_le (0:Axis) hsize hU (κ ω) p q
    exact hh.trans_eq (by dsimp [Z,M,E]; ring)
  have hκ := measurable_multiplierPlaquette m
  have hu (x : Site 3) : Measurable fun ω=>u ω x := U.measurable_minimisingPotential_apply hU _ hκ (p,q) x
  have hψ (x : Site 3) : Measurable fun ω=>ψ ω x := U.measurable_secondMinimisingPotential_apply hU zero_lt_one hκ (p,q) x
  have hgu (x : Site 3) (i : Axis) : Measurable fun ω=>grad (u ω) x i^2 := ((hu (x+unit i)).sub (hu x)).pow_const 2
  have hgψ (x : Site 3) (i : Axis) : Measurable fun ω=>grad (ψ ω) x i^2 := ((hψ (x+unit i)).sub (hψ x)).pow_const 2
  have hF : Measurable F := (U.measurable_edgeInner hgu hgu).add (U.measurable_edgeInner hgψ hgψ)
  have hFint : Integrable F μ := (hZ.const_mul 4).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (hF0 ω)]; exact hFle ω)
  refine ⟨hFint,?_⟩
  change (∫ ω,F ω ∂μ) ≤ _
  calc
    _ ≤ ∫ ω,4*Z ω ∂μ := integral_mono hFint (hZ.const_mul 4) hFle
    _ = 4*∫ ω,Z ω ∂μ := integral_const_mul _ _
    _ ≤ 4*((lpNorm M 4 μ)^2*lpNorm E 2 μ) := mul_le_mul_of_nonneg_left hZle (by norm_num)
    _ ≤ 4*((B*R*S^2)^2*(H*S^2)) := by
      gcongr <;> first | exact lpNorm_nonneg | exact hM.2 | exact hE.2
    _ = _ := by dsimp [R]; ring

end OrientedLines
