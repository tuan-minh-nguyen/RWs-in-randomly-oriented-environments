module

public import OrientedLines.Model.CorrectorMoments
public import OrientedLines.Discrete.LocalPairDensity

/-! # Moment estimates for the local bulk densities and currents -/

@[expose] public section
open MeasureTheory Filter Finset
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete Analysis

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem lpNorm_bound_lower {f : Ω→ℝ} {p q : ℝ≥0∞} {B : ℝ}
    (hpq : p≤q) (h : MemLp f q μ ∧ lpNorm f q μ≤B) :
    MemLp f p μ ∧ lpNorm f p μ≤B := by
  refine ⟨h.1.mono_exponent hpq,?_⟩
  rw [← toReal_eLpNorm h.1.aestronglyMeasurable]
  exact (ENNReal.toReal_mono h.1.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hpq h.1.aestronglyMeasurable)).trans
    ((toReal_eLpNorm h.1.aestronglyMeasurable).trans_le h.2)

private theorem lpNorm_bound_const {p : ℝ≥0∞} (hp : p≠0) {c : ℝ} (hc : 0≤c) :
    MemLp (fun _ : Ω=>c) p μ ∧ lpNorm (fun _ : Ω=>c) p μ≤c := by
  refine ⟨memLp_const _,?_⟩
  rw [lpNorm_const hp (IsProbabilityMeasure.ne_zero μ)]
  simp [abs_of_nonneg hc]

omit [IsProbabilityMeasure μ] in
private theorem lpNorm_bound_add {f g : Ω→ℝ} {p : ℝ≥0∞} (hp : 1≤p) {A B : ℝ}
    (hf : MemLp f p μ ∧ lpNorm f p μ≤A) (hg : MemLp g p μ ∧ lpNorm g p μ≤B) :
    MemLp (fun ω=>f ω+g ω) p μ ∧ lpNorm (fun ω=>f ω+g ω) p μ≤A+B :=
  ⟨hf.1.add hg.1,(lpNorm_add_le hf.1 hp).trans (add_le_add hf.2 hg.2)⟩

private theorem lpNorm_bound_mul {f g : Ω→ℝ} {k : ℕ} (hk : 0<k) {A B : ℝ}
    (hf : MemLp f ((2*k:ℕ):ℝ≥0∞) μ ∧ lpNorm f ((2*k:ℕ):ℝ≥0∞) μ≤A)
    (hg : MemLp g ((2*k:ℕ):ℝ≥0∞) μ ∧ lpNorm g ((2*k:ℕ):ℝ≥0∞) μ≤B) :
    MemLp (fun ω=>f ω*g ω) k μ ∧ lpNorm (fun ω=>f ω*g ω) k μ≤A*B := by
  have h := lpNorm_product_le_of_double hk hf.1 hg.1
  exact ⟨h.1,h.2.trans (mul_le_mul hf.2 hg.2 lpNorm_nonneg (lpNorm_nonneg.trans hf.2))⟩

private theorem lpNorm_bound_mul_four {f g : Ω→ℝ} {A B : ℝ}
    (hf : MemLp f 4 μ ∧ lpNorm f 4 μ≤A) (hg : MemLp g 4 μ ∧ lpNorm g 4 μ≤B) :
    MemLp (fun ω=>f ω*g ω) 2 μ ∧ lpNorm (fun ω=>f ω*g ω) 2 μ≤A*B := by
  simpa only [show (2*2:ℕ)=4 by decide,Nat.cast_ofNat] using
    lpNorm_bound_mul (k:=2) (by decide) (by simpa using hf) (by simpa using hg)

private theorem lpNorm_bound_triple {f g h : Ω→ℝ} {A B C : ℝ}
    (hf : MemLp f 8 μ ∧ lpNorm f 8 μ≤A) (hg : MemLp g 8 μ ∧ lpNorm g 8 μ≤B)
    (hh : MemLp h 8 μ ∧ lpNorm h 8 μ≤C) :
    MemLp (fun ω=>f ω*g ω*h ω) 2 μ ∧ lpNorm (fun ω=>f ω*g ω*h ω) 2 μ≤A*B*C := by
  have hf' : MemLp (fun ω=>f ω*g ω) 4 μ ∧ lpNorm (fun ω=>f ω*g ω) 4 μ≤A*B := by
    simpa only [show (2*4:ℕ)=8 by decide,Nat.cast_ofNat] using
      lpNorm_bound_mul (k:=4) (by decide) (by simpa using hf) (by simpa using hg)
  exact lpNorm_bound_mul_four hf' (lpNorm_bound_lower (by norm_num) hh)

private theorem lpNorm_bound_le {f g : Ω→ℝ} {p : ℝ≥0∞} {A c : ℝ}
    (hc : 0≤c) (hf : AEStronglyMeasurable f μ)
    (hg : MemLp g p μ ∧ lpNorm g p μ≤A) (h : ∀ ω,‖f ω‖≤c*g ω) :
    MemLp f p μ ∧ lpNorm f p μ≤c*A := by
  have hb := lpNorm_mono_ae_real hf (hg.1.const_mul c) (Filter.Eventually.of_forall h)
  have he : lpNorm (fun ω=>c*g ω) p μ=c*lpNorm g p μ := by
    simpa only [Pi.smul_def,smul_eq_mul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hc] using
      lpNorm_const_smul (p:=p) c g μ
  exact ⟨hb.1,hb.2.trans (he.trans_le (mul_le_mul_of_nonneg_left hg.2 hc))⟩

/-- Uniform eighth moments for the three factors of the local current. -/
theorem exists_local_corrector_factor_moments {dfix : ℕ} (hd : dfix=2∨dfix=3) :
    ∃ A, 1≤A ∧ ∀ᶠ l : ℕ in atTop,
      let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
      let m := dyadicMultipliers (S:=S) dfix (dyadicDiffusivity_pos _ _ _) (by norm_num : (0:ℝ)<1) l
      ∀ (U : Box 3) (_hs : ∀ i,U.size i=2^l) (hU : 0<U.volume)
          (p q : Axis→ℝ), CorrectorDatum dfix S p q →
        let M := fun ω=>U.correctorMaximum hU (multiplierPlaquette m ω) (p,q)
        let K := fun ω=>U.maxPlaquetteAbs (multiplierPlaquette m ω)
        let E := fun ω=>Real.sqrt (U.coarseForm (fun _ _=>1) (multiplierPlaquette m ω) p q)
        let μ := environmentLaw dfix
        (MemLp M 8 μ ∧ lpNorm M 8 μ≤A*(2:ℝ)^l*S^2) ∧
        (MemLp K 8 μ ∧ lpNorm K 8 μ≤A*S^2) ∧
        (MemLp E 8 μ ∧ lpNorm E 8 μ≤A*S) := by
  obtain ⟨B,hB,hM⟩ := exists_corrector_maximum_even_moment hd 4 (by decide)
  obtain ⟨C,hC,hRange⟩ := exists_corrector_scale_range hd
  obtain ⟨D,hD,hK⟩ := exists_cutoff_maximum_moment_constant C hC 8 (by decide)
  let H := 8*(2+2304*(Real.exp 2)^2*(2*Real.pi*(5*C)))*4
  let A := 1+B+D+Real.sqrt H
  have hA : 1≤A := by dsimp [A]; linarith only [hB,hD,Real.sqrt_nonneg H]
  refine ⟨A,hA,?_⟩
  filter_upwards [hM,hRange] with l hm hr
  dsimp only
  intro U hs hU p q hP
  let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<S) (by norm_num : (0:ℝ)<1) l
  let E := fun ω=>U.coarseForm (fun _ _=>1) (multiplierPlaquette m ω) p q
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  have hM' := hm U hs hU p q hP
  simp only [show (2*4:ℕ)=8 by decide,Nat.cast_ofNat] at hM'
  have hK' := hK hd l U hs S hS hr
  simp only [Nat.cast_ofNat] at hK'
  have hE : MemLp E 4 (environmentLaw dfix) ∧ lpNorm E 4 (environmentLaw dfix)≤H*S^2 := by
    simpa only [H,Nat.cast_ofNat] using corrector_energy_moments hd C hC U l hs S hS hr 4 (by decide) p q hP
  have hE' := lpNorm_sqrt_nonneg_nat (k:=4) (by decide)
    (show MemLp E (4:ℕ) (environmentLaw dfix) from hE.1)
    (fun ω=>U.coarseForm_nonneg (fun _ _=>zero_le_one) _ _ _)
  simp only [show (2*4:ℕ)=8 by decide,Nat.cast_ofNat] at hE'
  refine ⟨⟨hM'.1,hM'.2.trans ?_⟩,⟨hK'.1,hK'.2.trans ?_⟩,⟨hE'.1,?_⟩⟩
  · gcongr
    dsimp [A]; linarith only [hD,Real.sqrt_nonneg H]
  · gcongr
    dsimp [A]; linarith only [hB,Real.sqrt_nonneg H]
  · rw [hE'.2]
    calc
      _ ≤ Real.sqrt (H*S^2) := Real.sqrt_le_sqrt hE.2
      _ = Real.sqrt H*S := by rw [Real.sqrt_mul (by dsimp [H]; positivity),Real.sqrt_sq (by linarith)]
      _ ≤ A*S := by gcongr; dsimp [A]; linarith only [hB,hD]

/-- The cell bulk and current moments in Proposition 5.2. -/
theorem exists_local_corrector_moments {dfix : ℕ} (hd : dfix=2∨dfix=3) :
    ∃ A>0, ∀ᶠ l : ℕ in atTop,
      let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
      let m := dyadicMultipliers (S:=S) dfix (dyadicDiffusivity_pos _ _ _) (by norm_num : (0:ℝ)<1) l
      ∀ (U : Box 3) (_hs : ∀ i,U.size i=2^l) (hU : 0<U.volume)
          (p q : Axis→ℝ), CorrectorDatum dfix S p q →
        let B := fun ω=>‖U.weightedEdgeRestrict (U.localDatumBulk hU (multiplierPlaquette m ω) (p,q))‖
        let J := fun ω=>‖U.weightedEdgeRestrict (U.localDatumCurrent hU (multiplierPlaquette m ω) (p,q))‖
        let μ := environmentLaw dfix
        (MemLp B 2 μ ∧ lpNorm B 2 μ≤A*S^3) ∧
        (MemLp J 2 μ ∧ lpNorm J 2 μ≤A*(2:ℝ)^l*S^5) := by
  obtain ⟨A,hA,hm⟩ := exists_local_corrector_factor_moments hd
  refine ⟨200*(A+2)^3,by positivity,?_⟩
  filter_upwards [hm] with l hl
  dsimp only
  intro U hs hU p q hP
  let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<S) (by norm_num : (0:ℝ)<1) l
  let R : ℝ := (2:ℝ)^l
  let μ := environmentLaw dfix
  let κ := multiplierPlaquette m
  let M := fun ω=>U.correctorMaximum hU (κ ω) (p,q)
  let K := fun ω=>U.maxPlaquetteAbs (κ ω)
  let E := fun ω=>Real.sqrt (U.coarseForm (fun _ _=>1) (κ ω) p q)
  let B := fun ω=>‖U.weightedEdgeRestrict (U.localDatumBulk hU (κ ω) (p,q))‖
  let J := fun ω=>‖U.weightedEdgeRestrict (U.localDatumCurrent hU (κ ω) (p,q))‖
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hS0 : 0≤S := by linarith
  have hS2 : S≤S^2 := by nlinarith only [hS,sq_nonneg (S-1)]
  have h1 : 1≤S^2 := hS.trans hS2
  have h2 : 1≤R*S^2 := one_le_mul_of_one_le_of_one_le hR h1
  have hsize : ∀ i,0<U.size i := by intro i; rw [hs]; positivity
  have hP' := correctorDatum_bounds hS hP
  have hK : ∀ x i j,Measurable fun ω=>κ ω x i j := measurable_multiplierPlaquette m
  obtain ⟨hM,hK',hE⟩ := hl U hs hU p q hP
  let X := fun ω=>M ω+1
  let Y := fun ω=>1+K ω+S
  let Z := fun ω=>E ω+1
  have hconst : MemLp (fun _ : Environment dfix=>(1:ℝ)) 8 μ ∧ lpNorm (fun _ : Environment dfix=>(1:ℝ)) 8 μ≤1 :=
    lpNorm_bound_const (by norm_num) (by norm_num)
  have hconstS : MemLp (fun _ : Environment dfix=>S) 8 μ ∧ lpNorm (fun _ : Environment dfix=>S) 8 μ≤S :=
    lpNorm_bound_const (by norm_num) hS0
  have hX : MemLp X 8 μ ∧ lpNorm X 8 μ≤(A+2)*R*S^2 := by
    have hh := lpNorm_bound_add (by norm_num : (1:ℝ≥0∞)≤8) hM hconst
    refine ⟨hh.1,hh.2.trans ?_⟩
    change A*R*S^2+1≤_
    nlinarith only [h2]
  have hY : MemLp Y 8 μ ∧ lpNorm Y 8 μ≤(A+2)*S^2 := by
    have hh := lpNorm_bound_add (by norm_num : (1:ℝ≥0∞)≤8)
      (lpNorm_bound_add (by norm_num : (1:ℝ≥0∞)≤8) hconst hK') hconstS
    refine ⟨hh.1,hh.2.trans ?_⟩
    change 1+A*S^2+S≤_
    nlinarith only [h1,hS2]
  have hZ : MemLp Z 8 μ ∧ lpNorm Z 8 μ≤(A+2)*S := by
    have hh := lpNorm_bound_add (by norm_num : (1:ℝ≥0∞)≤8) hE hconst
    refine ⟨hh.1,hh.2.trans ?_⟩
    change A*S+1≤_
    nlinarith only [hS]
  have hB := lpNorm_bound_le (f:=B) (c:=100) (by norm_num)
    (U.measurable_weightedEdgeNorm (U.measurable_localDatumBulk hU hK (p,q))).aestronglyMeasurable
    (lpNorm_bound_mul_four (lpNorm_bound_lower (by norm_num) hY) (lpNorm_bound_lower (by norm_num) hE))
    (fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; simpa only [Box.localDatumBulk,Y,K,κ,m,S,mul_assoc] using
      (U.minimiser_local_norm_bounds hsize hU (κ ω) p q hS hP'.2.1 hP'.2.2).1)
  have hJ := lpNorm_bound_le (f:=J) (c:=200) (by norm_num)
    (U.measurable_weightedEdgeNorm (U.measurable_localDatumCurrent hU hK (p,q))).aestronglyMeasurable
    (lpNorm_bound_triple hX hY hZ)
    (fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; simpa only [Box.localDatumCurrent,X,Y,Z,M,K,E,m,κ,S,mul_assoc] using
      (U.minimiser_local_norm_bounds hsize hU (κ ω) p q hS hP'.2.1 hP'.2.2).2)
  refine ⟨⟨hB.1,hB.2.trans ?_⟩,⟨hJ.1,hJ.2.trans ?_⟩⟩
  · calc
      _ = 100*((A+2)*A)*S^3 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith only [hA,sq_nonneg A,mul_nonneg (show 0≤A by linarith) (sq_nonneg A)]
  · change 200*((A+2)*R*S^2*((A+2)*S^2)*((A+2)*S))≤200*(A+2)^3*R*S^5
    ring_nf
    exact le_rfl

/-- The local cross current and the two flux factors also have uniform moments. -/
theorem exists_local_cross_moments {dfix : ℕ} (hd : dfix=2∨dfix=3) :
    ∃ A>0, ∀ᶠ l : ℕ in atTop,
      let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
      let m := dyadicMultipliers (S:=S) dfix (dyadicDiffusivity_pos _ _ _) (by norm_num : (0:ℝ)<1) l
      ∀ (U : Box 3) (_hs : ∀ i,U.size i=2^l) (hU : 0<U.volume)
          (p q p' q' : Axis→ℝ), CorrectorDatum dfix S p q → CorrectorDatum dfix S p' q' →
        let G := fun ω=>‖U.weightedEdgeRestrict ((U.minimiser hU (fun _ _=>zero_lt_one) (multiplierPlaquette m ω) (p,q)).2)‖
        let T := fun ω=>‖U.weightedEdgeRestrict (U.localDatumCrossCurrent hU (multiplierPlaquette m ω) (p,q) (p',q'))‖
        let μ := environmentLaw dfix
        (MemLp G 2 μ ∧ lpNorm G 2 μ≤A*S^3) ∧
        (MemLp T 2 μ ∧ lpNorm T 2 μ≤A*(2:ℝ)^l*S^5) := by
  obtain ⟨A,hA,hm⟩ := exists_local_corrector_factor_moments hd
  refine ⟨100*(2*A+1)^3,by positivity,?_⟩
  filter_upwards [hm] with l hl
  dsimp only
  intro U hs hU p q p' q' hP hP'
  let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<S) (by norm_num : (0:ℝ)<1) l
  let R : ℝ := (2:ℝ)^l
  let μ := environmentLaw dfix
  let κ := multiplierPlaquette m
  let M := fun ω=>U.correctorMaximum hU (κ ω) (p,q)
  let M' := fun ω=>U.correctorMaximum hU (κ ω) (p',q')
  let K := fun ω=>U.maxPlaquetteAbs (κ ω)
  let E := fun ω=>Real.sqrt (U.coarseForm (fun _ _=>1) (κ ω) p q)
  let E' := fun ω=>Real.sqrt (U.coarseForm (fun _ _=>1) (κ ω) p' q')
  let G := fun ω=>‖U.weightedEdgeRestrict ((U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) (p,q)).2)‖
  let T := fun ω=>‖U.weightedEdgeRestrict (U.localDatumCrossCurrent hU (κ ω) (p,q) (p',q'))‖
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hS0 : 0≤S := by linarith
  have h1 : 1≤S^2 := one_le_pow₀ hS
  have h2 : 1≤R*S^2 := one_le_mul_of_one_le_of_one_le hR h1
  have hsize : ∀ i,0<U.size i := by intro i; rw [hs]; positivity
  have hp := (correctorDatum_bounds hS hP).2.1
  have hκ : ∀ x i j,Measurable fun ω=>κ ω x i j := measurable_multiplierPlaquette m
  obtain ⟨hM,hK,hE⟩ := hl U hs hU p q hP
  obtain ⟨hM',_,hE'⟩ := hl U hs hU p' q' hP'
  change MemLp M 8 μ ∧ lpNorm M 8 μ≤A*R*S^2 at hM
  change MemLp M' 8 μ ∧ lpNorm M' 8 μ≤A*R*S^2 at hM'
  change MemLp K 8 μ ∧ lpNorm K 8 μ≤A*S^2 at hK
  change MemLp E 8 μ ∧ lpNorm E 8 μ≤A*S at hE
  change MemLp E' 8 μ ∧ lpNorm E' 8 μ≤A*S at hE'
  let X := fun ω=>M ω+M' ω+1
  let Y := fun ω=>1+K ω
  let Z := fun ω=>E ω+E' ω+1
  have hconst : MemLp (fun _ : Environment dfix=>(1:ℝ)) 8 μ ∧ lpNorm (fun _ : Environment dfix=>(1:ℝ)) 8 μ≤1 :=
    lpNorm_bound_const (by norm_num) (by norm_num)
  have hX : MemLp X 8 μ ∧ lpNorm X 8 μ≤(2*A+1)*R*S^2 := by
    have hh := lpNorm_bound_add (by norm_num : (1:ℝ≥0∞)≤8)
      (lpNorm_bound_add (by norm_num : (1:ℝ≥0∞)≤8) hM hM') hconst
    exact ⟨hh.1,hh.2.trans (by nlinarith only [h2])⟩
  have hY : MemLp Y 8 μ ∧ lpNorm Y 8 μ≤(2*A+1)*S^2 := by
    have hh := lpNorm_bound_add (by norm_num : (1:ℝ≥0∞)≤8) hconst hK
    exact ⟨hh.1,hh.2.trans (by nlinarith only [h1,mul_nonneg (show 0≤A by linarith) (sq_nonneg S)])⟩
  have hZ : MemLp Z 8 μ ∧ lpNorm Z 8 μ≤(2*A+1)*S := by
    have hh := lpNorm_bound_add (by norm_num : (1:ℝ≥0∞)≤8)
      (lpNorm_bound_add (by norm_num : (1:ℝ≥0∞)≤8) hE hE') hconst
    exact ⟨hh.1,hh.2.trans (by nlinarith only [hS])⟩
  have hG := lpNorm_bound_le (f:=G) (c:=12) (by norm_num)
    (U.measurable_weightedEdgeNorm (U.measurable_minimiser_snd_apply hU hκ (p,q))).aestronglyMeasurable
    (lpNorm_bound_mul_four (lpNorm_bound_lower (by norm_num) hY) (lpNorm_bound_lower (by norm_num) hE))
    (fun ω=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      have hh := U.minimiser_flux_norm_le hsize hU (κ ω) p q
      change G ω≤(1+4*(3:ℝ)*K ω)*E ω at hh
      refine hh.trans ?_
      change (1+4*(3:ℝ)*K ω)*E ω≤12*((1+K ω)*E ω)
      nlinarith only [Real.sqrt_nonneg (U.coarseForm (fun _ _=>1) (κ ω) p q)])
  have hT := lpNorm_bound_le (f:=T) (c:=100) (by norm_num)
    (U.measurable_weightedEdgeNorm (U.measurable_localDatumCrossCurrent hU hκ (p,q) (p',q'))).aestronglyMeasurable
    (lpNorm_bound_triple hX hY hZ)
    (fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; simpa only [Box.localDatumCrossCurrent,X,Y,Z,M,M',K,E,E',mul_assoc] using
      U.minimiser_local_cross_norm_bound hsize hU (κ ω) p q p' q' hp)
  refine ⟨⟨hG.1,hG.2.trans ?_⟩,⟨hT.1,hT.2.trans ?_⟩⟩
  · change 12*((2*A+1)*S^2*(A*S))≤100*(2*A+1)^3*S^3
    calc
      _ = (12*(2*A+1)*A)*S^3 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith only [hA,sq_nonneg A,mul_nonneg (show 0≤A by linarith) (sq_nonneg A)]
  · change 100*((2*A+1)*R*S^2*((2*A+1)*S^2)*((2*A+1)*S))≤100*(2*A+1)^3*R*S^5
    ring_nf
    exact le_rfl

/-- Uniform cell moments of the bulk and current of a pair of minimizing data. -/
theorem exists_local_pair_moments {dfix : ℕ} (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
      let m := dyadicMultipliers (S:=S) dfix (dyadicDiffusivity_pos _ _ _) (by norm_num : (0:ℝ)<1) l
      ∀ (U : Box 3) (_hs : ∀ i,U.size i=2^l) (hU : 0<U.volume)
          (p q p' q' : Axis→ℝ), CorrectorDatum dfix S p q → CorrectorDatum dfix S p' q' →
        let B := fun ω=>‖U.weightedEdgeRestrict (U.localPairBulk hU (multiplierPlaquette m ω) (p,q) (p',q'))‖
        let J := fun ω=>‖U.weightedEdgeRestrict (U.localPairCurrent hU (multiplierPlaquette m ω) (p,q) (p',q'))‖
        let μ := environmentLaw dfix
        (MemLp B 2 μ ∧ lpNorm B 2 μ≤C*S^3) ∧
        (MemLp J 2 μ ∧ lpNorm J 2 μ≤C*(2:ℝ)^l*S^5) := by
  obtain ⟨A,hA,ha⟩ := exists_local_corrector_moments hd
  obtain ⟨D,hD,hb⟩ := exists_local_cross_moments hd
  refine ⟨12*(2*A+2*D),by positivity,?_⟩
  filter_upwards [ha,hb] with l ha hb
  dsimp only
  intro U hs hU p q p' q' hP hP'
  let S := dyadicDiffusivity (show 0<dfix by omega) (by norm_num : (0:ℝ)<1) l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<S) (by norm_num : (0:ℝ)<1) l
  let R : ℝ := (2:ℝ)^l
  let μ := environmentLaw dfix
  let κ := multiplierPlaquette m
  let P : Datum 3 := (p,q)
  let Q : Datum 3 := (p',q')
  let B := fun ω=>‖U.weightedEdgeRestrict (U.localDatumBulk hU (κ ω) P)‖
  let B' := fun ω=>‖U.weightedEdgeRestrict (U.localDatumBulk hU (κ ω) Q)‖
  let J := fun ω=>‖U.weightedEdgeRestrict (U.localDatumCurrent hU (κ ω) P)‖
  let J' := fun ω=>‖U.weightedEdgeRestrict (U.localDatumCurrent hU (κ ω) Q)‖
  let T := fun ω=>‖U.weightedEdgeRestrict (U.localDatumCrossCurrent hU (κ ω) P Q)‖
  let G := fun ω=>‖U.weightedEdgeRestrict ((U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) P).2)‖
  let G' := fun ω=>‖U.weightedEdgeRestrict ((U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) Q).2)‖
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  have hκ : ∀ x i j,Measurable fun ω=>κ ω x i j := measurable_multiplierPlaquette m
  have hp (i : Axis) : |p i|≤6 :=
    (Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>|p j|) (fun _ _=>abs_nonneg _) (Finset.mem_univ i)).trans
      (correctorDatum_bounds hS hP).2.1
  have hp' (i : Axis) : |p' i|≤6 :=
    (Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>|p' j|) (fun _ _=>abs_nonneg _) (Finset.mem_univ i)).trans
      (correctorDatum_bounds hS hP').2.1
  obtain ⟨hB,hJ⟩ := ha U hs hU p q hP
  obtain ⟨hB',hJ'⟩ := ha U hs hU p' q' hP'
  obtain ⟨hG,hT⟩ := hb U hs hU p q p' q' hP hP'
  obtain ⟨hG',_⟩ := hb U hs hU p' q' p q hP' hP
  change MemLp B 2 μ ∧ lpNorm B 2 μ≤A*S^3 at hB
  change MemLp B' 2 μ ∧ lpNorm B' 2 μ≤A*S^3 at hB'
  change MemLp J 2 μ ∧ lpNorm J 2 μ≤A*R*S^5 at hJ
  change MemLp J' 2 μ ∧ lpNorm J' 2 μ≤A*R*S^5 at hJ'
  change MemLp G 2 μ ∧ lpNorm G 2 μ≤D*S^3 at hG
  change MemLp G' 2 μ ∧ lpNorm G' 2 μ≤D*S^3 at hG'
  change MemLp T 2 μ ∧ lpNorm T 2 μ≤D*R*S^5 at hT
  let b := fun ω=>‖U.weightedEdgeRestrict (U.localPairBulk hU (κ ω) P Q)‖
  let j := fun ω=>‖U.weightedEdgeRestrict (U.localPairCurrent hU (κ ω) P Q)‖
  have hBsum := lpNorm_bound_add (by norm_num : (1:ℝ≥0∞)≤2)
    (lpNorm_bound_add (by norm_num) hB hB') (lpNorm_bound_add (by norm_num) hG hG')
  have hJsum := lpNorm_bound_add (by norm_num : (1:ℝ≥0∞)≤2)
    (lpNorm_bound_add (by norm_num) hJ hJ') hT
  have hble (ω) : b ω≤12*((B ω+B' ω)+(G ω+G' ω)) := by
    let Z := U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) P
    let W := U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) Q
    have h1 := U.norm_weightedEdge_mul_le (constField p') Z.2 (by norm_num : 0≤(6:ℝ))
      (fun e _=>hp' e.2)
    have h2 := U.norm_weightedEdge_mul_le (constField p) W.2 (by norm_num : 0≤(6:ℝ))
      (fun e _=>hp e.2)
    change ‖U.weightedEdgeRestrict (U.localDatumBulk hU (κ ω) P+U.localDatumBulk hU (κ ω) Q-
      (2:ℝ) • (constField p'*Z.2+constField p*W.2))‖≤_
    rw [map_sub,map_add,map_smul,map_add]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h3 := norm_add_le (U.weightedEdgeRestrict (U.localDatumBulk hU (κ ω) P))
      (U.weightedEdgeRestrict (U.localDatumBulk hU (κ ω) Q))
    have h4 := norm_add_le (U.weightedEdgeRestrict (constField p'*Z.2)) (U.weightedEdgeRestrict (constField p*W.2))
    change ‖U.weightedEdgeRestrict (constField p'*Z.2)‖≤6*G ω at h1
    change ‖U.weightedEdgeRestrict (constField p*W.2)‖≤6*G' ω at h2
    change ‖U.weightedEdgeRestrict (U.localDatumBulk hU (κ ω) P)+
      U.weightedEdgeRestrict (U.localDatumBulk hU (κ ω) Q)‖≤B ω+B' ω at h3
    nlinarith only [h1,h2,h3,h4,norm_nonneg (U.weightedEdgeRestrict (U.localDatumBulk hU (κ ω) P)),
      norm_nonneg (U.weightedEdgeRestrict (U.localDatumBulk hU (κ ω) Q))]
  have hjle (ω) : j ω≤2*((J ω+J' ω)+T ω) := by
    change ‖U.weightedEdgeRestrict (U.localDatumCurrent hU (κ ω) P+U.localDatumCurrent hU (κ ω) Q-
      (2:ℝ) • U.localDatumCrossCurrent hU (κ ω) P Q)‖≤_
    rw [map_sub,map_add,map_smul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := norm_add_le (U.weightedEdgeRestrict (U.localDatumCurrent hU (κ ω) P))
      (U.weightedEdgeRestrict (U.localDatumCurrent hU (κ ω) Q))
    change ‖U.weightedEdgeRestrict (U.localDatumCurrent hU (κ ω) P)+
      U.weightedEdgeRestrict (U.localDatumCurrent hU (κ ω) Q)‖≤J ω+J' ω at h
    change ‖U.weightedEdgeRestrict (U.localDatumCurrent hU (κ ω) P)+
      U.weightedEdgeRestrict (U.localDatumCurrent hU (κ ω) Q)‖+2*T ω≤_
    linarith only [h,show 0≤J ω from norm_nonneg _,show 0≤J' ω from norm_nonneg _]
  have hb' := lpNorm_bound_le (f:=b) (c:=12) (by norm_num)
    (U.measurable_weightedEdgeNorm (U.measurable_localPairBulk hU hκ P Q)).aestronglyMeasurable
    hBsum (fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; exact hble ω)
  have hj' := lpNorm_bound_le (f:=j) (c:=2) (by norm_num)
    (U.measurable_weightedEdgeNorm (U.measurable_localPairCurrent hU hκ P Q)).aestronglyMeasurable
    hJsum (fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; exact hjle ω)
  refine ⟨⟨hb'.1,hb'.2.trans ?_⟩,⟨hj'.1,hj'.2.trans ?_⟩⟩
  · change 12*((A*S^3+A*S^3)+(D*S^3+D*S^3))≤12*(2*A+2*D)*S^3
    ring_nf
    exact le_rfl
  · change 2*((A*R*S^5+A*R*S^5)+D*R*S^5)≤12*(2*A+2*D)*R*S^5
    have hr : 0≤R*S^5 := by dsimp [R]; positivity
    nlinarith only [mul_nonneg hA.le hr,mul_nonneg hD.le hr]

end OrientedLines
