module

public import OrientedLines.Model.FiniteLineConditioning
public import OrientedLines.Model.RestrictionStability
public import OrientedLines.Discrete.LocalRestriction

/-! # Moments of the restriction error in Proposition 5.2 -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem moment_mul_four {f g : Ω→ℝ} {a b : ℝ}
    (hf : MemLp f 4 μ ∧ lpNorm f 4 μ≤a) (hg : MemLp g 4 μ ∧ lpNorm g 4 μ≤b) :
    MemLp (fun ω=>f ω*g ω) 2 μ ∧ lpNorm (fun ω=>f ω*g ω) 2 μ≤a*b := by
  have h := lpNorm_product_le_of_double (k:=2) (by decide)
    (show MemLp f ((2*2:ℕ):ℝ≥0∞) μ from by simpa using hf.1)
    (show MemLp g ((2*2:ℕ):ℝ≥0∞) μ from by simpa using hg.1)
  simp only [show (2*2:ℕ)=4 by decide,Nat.cast_ofNat] at h
  exact ⟨h.1,h.2.trans (mul_le_mul hf.2 hg.2 lpNorm_nonneg (lpNorm_nonneg.trans hf.2))⟩

private theorem moment_add {p : ℝ≥0∞} (hp : 1≤p) {f g : Ω→ℝ} {a b : ℝ}
    (hf : MemLp f p μ ∧ lpNorm f p μ≤a) (hg : MemLp g p μ ∧ lpNorm g p μ≤b) :
    MemLp (fun ω=>f ω+g ω) p μ ∧ lpNorm (fun ω=>f ω+g ω) p μ≤a+b :=
  ⟨hf.1.add hg.1,(lpNorm_add_le hf.1 hp).trans (add_le_add hf.2 hg.2)⟩

private theorem moment_domination {f g : Ω→ℝ} {p : ℝ≥0∞} {a c : ℝ}
    (hc : 0≤c) (hf : AEStronglyMeasurable f μ)
    (hg : MemLp g p μ ∧ lpNorm g p μ≤a) (h : ∀ ω,‖f ω‖≤c*g ω) :
    MemLp f p μ ∧ lpNorm f p μ≤c*a := by
  have hm := lpNorm_mono_ae_real hf (hg.1.const_mul c) (Eventually.of_forall h)
  have he : lpNorm (fun ω=>c*g ω) p μ=c*lpNorm g p μ := by
    simpa only [Pi.smul_def,smul_eq_mul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hc] using
      lpNorm_const_smul (p:=p) c g μ
  exact ⟨hm.1,hm.2.trans (he.trans_le (mul_le_mul_of_nonneg_left hg.2 hc))⟩

private theorem moment_lower {f : Ω→ℝ} {p q : ℝ≥0∞} {a : ℝ}
    (hpq : p≤q) (h : MemLp f q μ ∧ lpNorm f q μ≤a) :
    MemLp f p μ ∧ lpNorm f p μ≤a := by
  refine ⟨h.1.mono_exponent hpq,?_⟩
  rw [← toReal_eLpNorm h.1.aestronglyMeasurable]
  exact (ENNReal.toReal_mono h.1.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hpq h.1.aestronglyMeasurable)).trans
    ((toReal_eLpNorm h.1.aestronglyMeasurable).trans_le h.2)

namespace Discrete.Box
variable {d : ℕ} (U : Box d)

/-- The polynomial norm estimate for the local bulk and flux differences
in terms of the four factors in their deterministic stability bound. -/
theorem lpNorm_localDatum_restriction (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    (P : Datum d) {κ κ' : Ω→Site d→Fin d→Fin d→ℝ}
    (hm : ∀ x i j, Measurable fun ω=>κ ω x i j) (hm' : ∀ x i j, Measurable fun ω=>κ' ω x i j)
    {A B C E : ℝ} :
    let Y := fun ω=>transformedMinimizer (U.responseVariations 1) (U.responseBase 1 P) (1+U.responseCoefficient 1 (κ ω))
    let Y' := fun ω=>transformedMinimizer (U.responseVariations 1) (U.responseBase 1 P) (1+U.responseCoefficient 1 (κ' ω))
    let T := fun ω=>‖U.responseCoefficient 1 (κ ω)‖
    let Δ := fun ω=>‖U.responseCoefficient 1 (κ' ω)-U.responseCoefficient 1 (κ ω)‖
    let e := fun ω=>‖Y' ω-Y ω‖
    let y := fun ω=>‖Y ω‖
    let H := (1+A+B)*C+B*E
    (MemLp T 4 μ ∧ lpNorm T 4 μ≤A) →
    (MemLp Δ 4 μ ∧ lpNorm Δ 4 μ≤B) →
    (MemLp e 4 μ ∧ lpNorm e 4 μ≤C) →
    (MemLp y 4 μ ∧ lpNorm y 4 μ≤E) →
    let F := fun ω=>‖U.weightedEdgeRestrict ((U.minimiser hU (fun _ _=>zero_lt_one) (κ' ω) P).2-
      (U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) P).2)‖
    let b := fun ω=>‖U.weightedEdgeRestrict (U.localDatumBulk hU (κ' ω) P-U.localDatumBulk hU (κ ω) P)‖
    (MemLp F 2 μ ∧ lpNorm F 2 μ≤H) ∧
    (MemLp b 2 μ ∧ lpNorm b 2 μ≤((∑ i,|P.1 i|)+(∑ i,|P.2 i|))*H) := by
  dsimp only
  intro hT hΔ he hy
  let Y := fun ω=>transformedMinimizer (U.responseVariations 1) (U.responseBase 1 P) (1+U.responseCoefficient 1 (κ ω))
  let Y' := fun ω=>transformedMinimizer (U.responseVariations 1) (U.responseBase 1 P) (1+U.responseCoefficient 1 (κ' ω))
  let T := fun ω=>‖U.responseCoefficient 1 (κ ω)‖
  let Δ := fun ω=>‖U.responseCoefficient 1 (κ' ω)-U.responseCoefficient 1 (κ ω)‖
  let e := fun ω=>‖Y' ω-Y ω‖
  let y := fun ω=>‖Y ω‖
  let F := fun ω=>‖U.weightedEdgeRestrict ((U.minimiser hU (fun _ _=>zero_lt_one) (κ' ω) P).2-
      (U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) P).2)‖
  let b := fun ω=>‖U.weightedEdgeRestrict (U.localDatumBulk hU (κ' ω) P-U.localDatumBulk hU (κ ω) P)‖
  have h1 : MemLp (fun _ : Ω=>(1:ℝ)) 4 μ ∧ lpNorm (fun _ : Ω=>(1:ℝ)) 4 μ≤1 := by
    exact ⟨memLp_const _,by rw [lpNorm_const (by norm_num) (IsProbabilityMeasure.ne_zero μ)];simp⟩
  have h := moment_add (by norm_num) (moment_mul_four
    (moment_add (by norm_num) (moment_add (by norm_num) h1 hT) hΔ) he) (moment_mul_four hΔ hy)
  have hab (ω : Ω) := U.localDatum_restriction_bound hsize hU (κ ω) (κ' ω) P
  have hF := U.measurable_weightedEdgeNorm (fun x i=>
    (U.measurable_minimiser_snd_apply hU hm' P x i).sub (U.measurable_minimiser_snd_apply hU hm P x i))
  have hB := U.measurable_weightedEdgeNorm (fun x i=>
    (U.measurable_localDatumBulk hU hm' P x i).sub (U.measurable_localDatumBulk hU hm P x i))
  have hc : 0≤(∑ i,|P.1 i|)+(∑ i,|P.2 i|) := by positivity
  refine ⟨?_,?_⟩
  · simpa only [one_mul] using moment_domination (c:=1) zero_le_one
      (show AEStronglyMeasurable F μ from hF.aestronglyMeasurable) h (fun ω=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),one_mul]
        exact (hab ω).1)
  · exact moment_domination hc (show AEStronglyMeasurable b μ from hB.aestronglyMeasurable) h (fun ω=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact (hab ω).2)

end Discrete.Box

/-- Arbitrary integral moments of the genuine restricted stream coefficients. -/
theorem memLp_restrictedPlaquette (m : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (D : ℝ)
    (k : ℕ) (x : Site 3) (i j : Axis) :
    MemLp (fun ω=>restrictedPlaquette m U D ω x i j) k (environmentLaw dfix) := by
  have h := (hasSubgaussianMGF_lineField (streamLineCoeffs m x i j-
    omittedLineCoeffs (retainedLines U D) (streamLineCoeffs m x i j))).memLp (k:NNReal)
  have he : (fun ω=>restrictedPlaquette m U D ω x i j)=ᵐ[environmentLaw dfix]
      fun ω=>lineField dfix (streamLineCoeffs m x i j-
        omittedLineCoeffs (retainedLines U D) (streamLineCoeffs m x i j)) ω := by
    filter_upwards [ae_restrictedPlaquette_eq m U D] with ω hω
    exact congrFun (congrFun (congrFun hω x) i) j
  apply (memLp_congr_ae he).mpr
  exact_mod_cast h

theorem memLp_multiplierPlaquette_nat (m : StreamMultipliers dfix (2*Real.pi))
    (k : ℕ) (x : Site 3) (i j : Axis) :
    MemLp (fun ω=>multiplierPlaquette m ω x i j) k (environmentLaw dfix) := by
  have h := (hasSubgaussianMGF_lineField (streamLineCoeffs m x i j)).memLp (k:NNReal)
  exact_mod_cast (memLp_congr_ae (ae_lineField_streamLineCoeffs m x i j)).mp h

/-- Uniform polynomial restriction bound for the actual dyadic stream
operators. The finite-sum representative has the same moments. -/
theorem exists_dyadic_restriction_coeff_moments (C₀ : ℝ) (hC₀ : 0<C₀) :
    ∃ C>0, ∀ {dfix : ℕ} (hd : dfix=2∨dfix=3) (U : Box 3) (l : ℕ) (hl : 1≤l)
      (hs : ∀ i,U.size i=2^l) (S : ℝ) (hS : 1≤S) (D : ℝ) (hD : 4*(2:ℝ)^l≤D)
      (hrange : if dfix=2 then 1+Real.log ((2:ℝ)^l)≤C₀*S^(3/2:ℝ) else 1+Real.log ((2:ℝ)^l)≤C₀*S^2)
      (k : ℕ) (hk : 1≤k),
      let m := dyadicMultipliers dfix (by linarith : 0<S) zero_lt_one l
      let Δ := fun ω=>‖U.responseCoefficient 1 (restrictedPlaquette m U D ω)-
        U.responseCoefficient 1 (multiplierPlaquette m ω)‖
      MemLp Δ k (environmentLaw dfix) ∧ lpNorm Δ k (environmentLaw dfix)≤
        C*S^3*(k:ℝ)*Real.sqrt ((2:ℝ)^l/D) := by
  obtain ⟨B,hB,h⟩ := exists_lpNorm_responseCoefficient_restriction_le
  refine ⟨B*Real.sqrt (4+C₀),by positivity,?_⟩
  intro dfix hd U l hl hs S hS D hD hrange k hk
  dsimp only
  let R := 2^l
  let σ := lineStreamDiagonal dfix S 1
  let m := dyadicMultipliers dfix (by linarith : 0<S) zero_lt_one l
  let κ := multiplierPlaquette m
  let κ' := restrictedPlaquette m U D
  let Δ := fun ω=>‖U.responseCoefficient 1 (κ' ω)-U.responseCoefficient 1 (κ ω)‖
  have hR : 2≤R := by dsimp [R]; exact le_self_pow₀ (by decide) (by omega)
  have hRr : (R:ℝ)=(2:ℝ)^l := by dsimp [R]; push_cast; rfl
  have hsize : ∀ i,0<U.size i := fun i=>by rw [hs]; positivity
  have hU := U.volume_pos_iff.mpr hsize
  have hσ (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) : 1≤σ i j ∧ σ i j≤S := by
    dsimp [σ,lineStreamDiagonal]; split <;> constructor <;> linarith
  have hD' : 4*(R:ℝ)≤D := by rw [hRr]; exact hD
  have hr : 0<1/(R:ℝ) := by positivity
  have hh := h U R hR hs (U.plaquettes_nonempty_of_size_pos hsize)
    σ S D 1 hS hσ hD' le_rfl k hk hr
  dsimp only at hh
  have hm : m = lineCutoffMultipliers σ (fun i j=>zero_lt_one.trans_le (hσ i j).1) hr := by
    dsimp only [m]
    rw [dyadicMultipliers_eq_cutoff]
    congr 1
    rw [one_div,hRr]
  let κ'' := fun (ω : Environment dfix) x i j=>lineField dfix
    (streamLineCoeffs m x i j-omittedLineCoeffs (retainedLines U D) (streamLineCoeffs m x i j)) ω
  change lpNorm (fun ω=>‖U.responseCoefficient 1 (multiplierPlaquette
      (lineCutoffMultipliers σ _ hr) ω)-U.responseCoefficient 1 (fun x i j=>lineField dfix
      (streamLineCoeffs (lineCutoffMultipliers σ _ hr) x i j-
      omittedLineCoeffs (retainedLines U D) (streamLineCoeffs (lineCutoffMultipliers σ _ hr) x i j)) ω)‖)
      k (environmentLaw dfix)≤_ at hh
  rw [← hm] at hh
  change lpNorm (fun ω=>‖U.responseCoefficient 1 (κ ω)-U.responseCoefficient 1 (κ'' ω)‖) k _≤_ at hh
  have hμ : MemLp Δ k (environmentLaw dfix) :=
    ((U.memLp_responseCoefficient hU 1 (memLp_restrictedPlaquette m U D k)).sub
      (U.memLp_responseCoefficient hU 1 (memLp_multiplierPlaquette_nat m k))).norm
  have he : (fun ω=>‖U.responseCoefficient 1 (κ ω)-U.responseCoefficient 1 (κ'' ω)‖)=ᵐ[environmentLaw dfix] Δ := by
    filter_upwards [ae_restrictedPlaquette_eq m U D] with ω hω
    change κ' ω=κ'' ω at hω
    rw [← hω,norm_sub_rev]
  rw [lpNorm_congr_ae_line he hμ] at hh
  have hL : 1+Real.log (R:ℝ)≤C₀*S^2 := by
    rw [hRr]
    by_cases h2 : dfix=2
    · rw [if_pos h2] at hrange
      exact hrange.trans (mul_le_mul_of_nonneg_left (by
        rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hS (by norm_num)) hC₀.le)
    · rwa [if_neg h2] at hrange
  refine ⟨hμ,hh.trans ?_⟩
  have ht := restriction_rate_polynomial hB.le hC₀.le hS (by exact_mod_cast hR) hD' hL k hk
  refine (le_trans ?_ ht).trans_eq (by rw [hRr])
  gcongr <;> first | linarith [show 0≤(R:ℝ) by positivity] | exact_mod_cast (show k≤4*k by omega)

private theorem response_restriction_polynomial {A B S t : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hS : 1≤S) (ht : 0≤t) (ht1 : t≤1) :
    (3*(16*B*S^3*t)+(16*B*S^3*t)^2)*(A*S)≤
      ((3*(16*B)+(16*B)^2)*A)*S^7*t := by
  have hs3 : S^3≤S^6 := pow_le_pow_right₀ hS (by decide)
  have ht2 : t^2≤t := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs3 (show 0≤3*(16*B) by positivity)) ht
  have h2 := mul_le_mul_of_nonneg_left ht2 (show 0≤(16*B)^2*S^6 by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right (add_le_add h1 h2) (show 0≤A*S by positivity)]

private theorem bulk_restriction_polynomial {A B C S t : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hS : 1≤S) (ht : 0≤t) (ht1 : t≤1) :
    (1+12*A*S^2+16*B*S^3*t)*(C*S^7*t)+16*B*S^3*t*(A*S)≤
      ((1+12*A+16*B)*C+16*B*A)*S^10*t := by
  have hs2 : S^2≤S^3 := pow_le_pow_right₀ hS (by decide)
  have hs3 : 1≤S^3 := one_le_pow₀ hS
  have hh : 1+12*A*S^2+16*B*S^3*t≤(1+12*A+16*B)*S^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hs2 (show 0≤12*A by positivity),
      mul_le_mul_of_nonneg_left ht1 (show 0≤16*B*S^3 by positivity),hs3]
  have hs4 : S^4≤S^10 := pow_le_pow_right₀ hS (by decide)
  nlinarith only [mul_le_mul_of_nonneg_right hh (show 0≤C*S^7*t by positivity),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs4 (show 0≤16*B*A by positivity)) ht]

-- The dependent moment statements require additional elaboration of the
-- rate-one dyadic coefficients.
set_option maxHeartbeats 400000 in
/-- The restriction error in the two fields used in the bulk densities. -/
theorem exists_local_restriction_moments (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let m := dyadicMultipliers (S:=S) dfix (dyadicDiffusivity_pos _ _ _) zero_lt_one l
      ∀ (U : Box 3) (_hs : ∀ i,U.size i=2^l) (hU : 0<U.volume)
        (D : ℝ), 4*(2:ℝ)^l≤D → ∀ p q,CorrectorDatum dfix S p q →
        let κ := multiplierPlaquette m
        let κ' := restrictedPlaquette m U D
        let F := fun ω=>‖U.weightedEdgeRestrict ((U.minimiser hU (fun _ _=>zero_lt_one) (κ' ω) (p,q)).2-
          (U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) (p,q)).2)‖
        let b := fun ω=>‖U.weightedEdgeRestrict (U.localDatumBulk hU (κ' ω) (p,q)-U.localDatumBulk hU (κ ω) (p,q))‖
        let μ := environmentLaw dfix
        (MemLp F 2 μ ∧ lpNorm F 2 μ≤C*S^10*Real.sqrt ((2:ℝ)^l/D)) ∧
        (MemLp b 2 μ ∧ lpNorm b 2 μ≤C*S^11*Real.sqrt ((2:ℝ)^l/D)) := by
  obtain ⟨A,hA,hm⟩ := exists_local_corrector_factor_moments hd
  obtain ⟨C₀,hC₀,hrange⟩ := exists_corrector_scale_range hd
  obtain ⟨B,hB,hΔ⟩ := exists_dyadic_restriction_coeff_moments C₀ hC₀
  let C := (3*(16*B)+(16*B)^2)*A
  let H := (1+12*A+16*B)*C+16*B*A
  have hApos : 0<A := by linarith
  have hCpos : 0<C := by dsimp [C]; positivity
  have hHpos : 0<H := by dsimp [H]; positivity
  refine ⟨12*H,by dsimp [H,C]; positivity,?_⟩
  filter_upwards [hm,hrange,eventually_ge_atTop (1:ℕ)] with l hl hr hll
  dsimp only
  intro U hs hU D hD p q hP
  let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<S) zero_lt_one l
  let κ := multiplierPlaquette m
  let κ' := restrictedPlaquette m U D
  let μ := environmentLaw dfix
  let t := Real.sqrt ((2:ℝ)^l/D)
  let Y := fun ω=>transformedMinimizer (U.responseVariations 1) (U.responseBase 1 (p,q)) (1+U.responseCoefficient 1 (κ ω))
  let Y' := fun ω=>transformedMinimizer (U.responseVariations 1) (U.responseBase 1 (p,q)) (1+U.responseCoefficient 1 (κ' ω))
  let T := fun ω=>‖U.responseCoefficient 1 (κ ω)‖
  let Δ := fun ω=>‖U.responseCoefficient 1 (κ' ω)-U.responseCoefficient 1 (κ ω)‖
  let e := fun ω=>‖Y' ω-Y ω‖
  let y := fun ω=>‖Y ω‖
  let K := fun ω=>U.maxPlaquetteAbs (κ ω)
  let E := fun ω=>U.coarseForm (fun _ _=>1) (κ ω) p q
  have ht : 0≤t := Real.sqrt_nonneg _
  have ht1 : t≤1 := by
    dsimp [t]
    rw [←Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one (by linarith [show 0<(2:ℝ)^l by positivity])).mpr (by linarith [show 0<(2:ℝ)^l by positivity]))
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  have hsize : ∀ i,0<U.size i := fun i=>by rw [hs]; positivity
  have hh := hl U hs hU p q hP
  have hKy : MemLp K 4 μ ∧ lpNorm K 4 μ≤A*S^2 :=
    moment_lower (by norm_num) hh.2.1
  have hTy : MemLp T 4 μ ∧ lpNorm T 4 μ≤12*A*S^2 := by
    have hTm := (U.memLp_responseCoefficient hU 1 (memLp_multiplierPlaquette_nat m 4)).norm
    have h := moment_domination (c:=12) (by norm_num) hTm.aestronglyMeasurable hKy (fun ω=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      have hK := U.maxPlaquetteAbs_nonneg (κ ω)
      have hh := U.responseCoefficient_opNorm_le hU le_rfl (κ ω) (sq_nonneg (K ω))
        (fun b=>by
          rw [← sq_abs (κ ω b.val.1 b.val.2.1 b.val.2.2)]
          exact pow_le_pow_left₀ (abs_nonneg _) (U.abs_plaquette_le_maxPlaquetteAbs (κ ω) b) 2)
      refine hh.trans_eq ?_
      change Real.sqrt (16*(3:ℝ)^2*K ω^2)=12*K ω
      rw [show 16*(3:ℝ)^2*K ω^2=(12*K ω)^2 by ring,Real.sqrt_sq (mul_nonneg (by norm_num) hK)])
    simpa only [T,mul_assoc] using h
  have hDym (k : ℕ) (hk : 1≤k) (hk' : k≤16) :
      MemLp Δ k μ ∧ lpNorm Δ k μ≤16*B*S^3*t := by
    have h := hΔ hd U l hll hs S hS D hD hr k hk
    refine ⟨h.1,h.2.trans ?_⟩
    change B*S^3*(k:ℝ)*t≤16*B*S^3*t
    have hkR : (k:ℝ)≤16 := by exact_mod_cast hk'
    exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hkR (show 0≤B*S^3 by positivity)]) ht
  have hΔ4 : MemLp Δ 4 μ ∧ lpNorm Δ 4 μ≤16*B*S^3*t := by simpa only [Nat.cast_ofNat] using hDym 4 (by decide) (by decide)
  have hΔ8 : MemLp Δ 8 μ ∧ lpNorm Δ 8 μ≤16*B*S^3*t := by simpa only [Nat.cast_ofNat] using hDym 8 (by decide) (by decide)
  have hΔ16 : MemLp Δ 16 μ ∧ lpNorm Δ 16 μ≤16*B*S^3*t := by simpa only [Nat.cast_ofNat] using hDym 16 (by decide) (by decide)
  have hEy : (fun ω=>Real.sqrt (E ω))=y := by
    funext ω
    change Real.sqrt (U.coarseForm (fun _ _=>1) (κ ω) p q)=‖Y ω‖
    rw [U.coarseForm_eq_response_norm_sq hU zero_lt_one (κ ω) (p,q),Real.sqrt_sq (norm_nonneg _)]
  have hy8 : MemLp y 8 μ ∧ lpNorm y 8 μ≤A*S := by
    rw [← hEy]
    exact hh.2.2
  have hy4 : MemLp y 4 μ ∧ lpNorm y 4 μ≤A*S := moment_lower (by norm_num) hy8
  have hE4 := (corrector_energy_moments hd C₀ hC₀ U l hs S hS hr 4 (by decide) p q hP).1
  have hEr := U.lpNorm_responseMinimizer_norm_eq hU zero_lt_one (p,q) (k:=4) (by decide) hE4
  have hEeq : Real.sqrt (lpNorm E 4 μ)=lpNorm y 8 μ := by
    have hz := hEr.2
    simp only [show (2*4:ℕ)=8 by decide,Nat.cast_ofNat] at hz
    change (lpNorm y 8 μ)^2=lpNorm E 4 μ at hz
    rw [← hz,Real.sqrt_sq lpNorm_nonneg]
  have hstab := U.lpNorm_responseMinimizer_sub_le hU zero_lt_one (p,q) (k:=4) (by decide)
    (show ∀ x i j, MemLp (fun ω=>κ ω x i j) ((4*4:ℕ):ℝ≥0∞) μ from memLp_multiplierPlaquette_nat m (4*4))
    (show ∀ x i j, MemLp (fun ω=>κ' ω x i j) ((4*4:ℕ):ℝ≥0∞) μ from memLp_restrictedPlaquette m U D (4*4)) hE4
  have hrev : (fun ω=>‖U.responseCoefficient 1 (κ ω)-U.responseCoefficient 1 (κ' ω)‖)=Δ := by
    funext ω; exact norm_sub_rev _ _
  simp only [show (2*4:ℕ)=8 by decide,show (4*4:ℕ)=16 by decide,Nat.cast_ofNat] at hstab
  have he4 : MemLp e 4 μ ∧ lpNorm e 4 μ≤C*S^7*t := by
    refine ⟨hstab.1,?_⟩
    have hstab' : lpNorm e 4 μ≤(3*lpNorm Δ 8 μ+(lpNorm Δ 16 μ)^2)*Real.sqrt (lpNorm E 4 μ) := by
      rw [hrev] at hstab
      exact hstab.2
    rw [hEeq] at hstab'
    refine hstab'.trans ?_
    calc
      _ ≤ (3*(16*B*S^3*t)+(16*B*S^3*t)^2)*(A*S) := by
        apply mul_le_mul
        · exact add_le_add (mul_le_mul_of_nonneg_left hΔ8.2 (by norm_num)) (pow_le_pow_left₀ lpNorm_nonneg hΔ16.2 2)
        · exact hy8.2
        · exact (show 0≤lpNorm y 8 μ from lpNorm_nonneg)
        · exact add_nonneg (mul_nonneg (by norm_num) (show 0≤16*B*S^3*t by positivity)) (sq_nonneg _)
      _ ≤ C*S^7*t := response_restriction_polynomial hApos.le hB.le hS ht ht1
  have h := U.lpNorm_localDatum_restriction hsize hU (p,q) (measurable_multiplierPlaquette m)
    (measurable_restrictedPlaquette m U D) hTy hΔ4 he4 hy4
  have hH : (1+12*A*S^2+16*B*S^3*t)*(C*S^7*t)+16*B*S^3*t*(A*S)≤H*S^10*t :=
    bulk_restriction_polynomial hApos.le hB.le hCpos.le hS ht ht1
  have hPsum := correctorDatum_bounds hS hP
  have hpq : (∑ i,|p i|)+(∑ i,|q i|)≤12*S := by linarith only [hPsum.2.1,hPsum.2.2,hS]
  -- The product bounds give respectively powers ten and eleven; no sharp
  -- exponent is needed in the finite-line approximation.
  refine ⟨⟨h.1.1,h.1.2.trans ?_⟩,⟨h.2.1,h.2.2.trans ?_⟩⟩
  · exact hH.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hHpos]) (by positivity : 0≤S^10)) ht)
  · have hS0 : 0≤S := zero_le_one.trans hS
    have h16 : 0≤16*B*S^3*t := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB.le) (pow_nonneg hS0 _)) ht
    have hsmall0 : 0≤(1+12*A*S^2+16*B*S^3*t)*(C*S^7*t)+16*B*S^3*t*(A*S) :=
      add_nonneg (mul_nonneg (add_nonneg (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hApos.le) (pow_nonneg hS0 _))) h16)
        (mul_nonneg (mul_nonneg hCpos.le (pow_nonneg hS0 _)) ht))
        (mul_nonneg h16 (mul_nonneg hApos.le hS0))
    refine (mul_le_mul hpq hH hsmall0 (mul_nonneg (by norm_num) hS0)).trans_eq ?_
    change 12*S*(H*S^10*t)=12*H*S^11*t
    ring

namespace Discrete.Box
variable (U : Box 3)

/-- The flux difference estimates and the two bulk difference estimates
control the difference of the paired bulk. -/
theorem lpNorm_localPairBulk_restriction (hU : 0<U.volume)
    (P Q : Datum 3) {κ κ' : Ω→Site 3→Axis→Axis→ℝ}
    (hm : ∀ x i j,Measurable fun ω=>κ ω x i j) (hm' : ∀ x i j,Measurable fun ω=>κ' ω x i j)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hp : (∑ i,|P.1 i|)≤6) (hq : (∑ i,|Q.1 i|)≤6)
    (h : ∀ D : Datum 3, D=P∨D=Q →
      let F := fun ω=>‖U.weightedEdgeRestrict ((U.minimiser hU (fun _ _=>zero_lt_one) (κ' ω) D).2-
        (U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) D).2)‖
      let b := fun ω=>‖U.weightedEdgeRestrict (U.localDatumBulk hU (κ' ω) D-U.localDatumBulk hU (κ ω) D)‖
      (MemLp F 2 μ ∧ lpNorm F 2 μ≤A) ∧ (MemLp b 2 μ ∧ lpNorm b 2 μ≤B)) :
    let f := fun ω=>‖U.weightedEdgeRestrict (U.localPairBulk hU (κ' ω) P Q-U.localPairBulk hU (κ ω) P Q)‖
    MemLp f 2 μ ∧ lpNorm f 2 μ≤2*B+24*A := by
  classical
  dsimp only
  let F := fun D ω=>(U.minimiser hU (fun _ _=>zero_lt_one) (κ' ω) D).2-
    (U.minimiser hU (fun _ _=>zero_lt_one) (κ ω) D).2
  let b := fun D ω=>U.localDatumBulk hU (κ' ω) D-U.localDatumBulk hU (κ ω) D
  let f := fun ω=>‖U.weightedEdgeRestrict (U.localPairBulk hU (κ' ω) P Q-U.localPairBulk hU (κ ω) P Q)‖
  let M := fun D ω=>‖U.weightedEdgeRestrict (b D ω)‖
  let N := fun D ω=>‖U.weightedEdgeRestrict (F D ω)‖
  have hP := h P (Or.inl rfl)
  have hQ := h Q (Or.inr rfl)
  have hM : MemLp (fun ω=>M P ω+M Q ω) 2 μ ∧ lpNorm (fun ω=>M P ω+M Q ω) 2 μ≤B+B :=
    moment_add (by norm_num) hP.2 hQ.2
  have hN : MemLp (fun ω=>N P ω+N Q ω) 2 μ ∧ lpNorm (fun ω=>N P ω+N Q ω) 2 μ≤A+A :=
    moment_add (by norm_num) hP.1 hQ.1
  have hN' : MemLp (fun ω=>12*(N P ω+N Q ω)) 2 μ ∧ lpNorm (fun ω=>12*(N P ω+N Q ω)) 2 μ≤12*(A+A) :=
    moment_domination (by norm_num) (hN.1.const_mul 12).aestronglyMeasurable hN
      (fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [N]; positivity)])
  have hh := moment_add (by norm_num) hM hN'
  have hf := U.measurable_weightedEdgeNorm (fun x i=>
    (U.measurable_localPairBulk hU hm' P Q x i).sub (U.measurable_localPairBulk hU hm P Q x i))
  have hle (ω : Ω) : ‖f ω‖≤M P ω+M Q ω+12*(N P ω+N Q ω) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    have he : U.localPairBulk hU (κ' ω) P Q-U.localPairBulk hU (κ ω) P Q =
        b P ω+b Q ω-(2:ℝ) • (constField Q.1*F P ω+constField P.1*F Q ω) := by
      funext x i
      simp only [localPairBulk,b,F,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
      ring
    change ‖U.weightedEdgeRestrict (U.localPairBulk hU (κ' ω) P Q-U.localPairBulk hU (κ ω) P Q)‖≤_
    rw [he,map_sub,map_add,map_smul]
    -- After the triangle inequality the only remaining terms are products by
    -- deterministic data, whose absolute values are bounded by six.
    have hp' : ∀ e∈U.edges, |constField P.1 e.1 e.2|≤6 := fun e _=>
      (Finset.single_le_sum (f:=fun i=>|P.1 i|) (fun _ _=>abs_nonneg _) (Finset.mem_univ e.2)).trans hp
    have hq' : ∀ e∈U.edges, |constField Q.1 e.1 e.2|≤6 := fun e _=>
      (Finset.single_le_sum (f:=fun i=>|Q.1 i|) (fun _ _=>abs_nonneg _) (Finset.mem_univ e.2)).trans hq
    have h1 := U.norm_weightedEdge_mul_le (constField Q.1) (F P ω) (by norm_num) hq'
    have h2 := U.norm_weightedEdge_mul_le (constField P.1) (F Q ω) (by norm_num) hp'
    calc
      _ ≤ ‖U.weightedEdgeRestrict (b P ω)+U.weightedEdgeRestrict (b Q ω)‖+
            ‖(2:ℝ) • U.weightedEdgeRestrict (constField Q.1*F P ω+constField P.1*F Q ω)‖ := norm_sub_le _ _
      _ ≤ M P ω+M Q ω+2*(‖U.weightedEdgeRestrict (constField Q.1*F P ω)‖+
            ‖U.weightedEdgeRestrict (constField P.1*F Q ω)‖) := by
        rw [norm_smul,map_add,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
        exact add_le_add (norm_add_le _ _) (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num))
      _ ≤ _ := by dsimp only [N]; nlinarith only [h1,h2]
  have hw := moment_domination (c:=1) zero_le_one hf.aestronglyMeasurable hh (fun ω=>by rw [one_mul]; exact hle ω)
  refine ⟨hw.1,hw.2.trans_eq ?_⟩
  ring

end Discrete.Box

/-- The restriction estimate for the actual sum of all three paired defects. -/
theorem exists_local_defect_restriction_moments (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let m := dyadicMultipliers (S:=S) dfix (dyadicDiffusivity_pos _ _ _) zero_lt_one l
      ∀ (U : Box 3) (_hs : ∀ i,U.size i=2^l) (hU : 0<U.volume) (D : ℝ), 4*(2:ℝ)^l≤D →
        let κ := multiplierPlaquette m
        let κ' := restrictedPlaquette m U D
        let b := fun ω=>‖U.weightedEdgeRestrict (U.localDefectBulk hU (κ' ω) (lineWeights dfix S 1)-
          U.localDefectBulk hU (κ ω) (lineWeights dfix S 1))‖
        let μ := environmentLaw dfix
        MemLp b 2 μ ∧ lpNorm b 2 μ≤C*S^11*Real.sqrt ((2:ℝ)^l/D) := by
  obtain ⟨C,hC,h⟩ := exists_local_restriction_moments hd
  refine ⟨78*C,by positivity,?_⟩
  filter_upwards [h] with l hl
  dsimp only
  intro U hs hU D hD
  let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<S) zero_lt_one l
  let κ := multiplierPlaquette m
  let κ' := restrictedPlaquette m U D
  let μ := environmentLaw dfix
  let t := Real.sqrt ((2:ℝ)^l/D)
  let P := gradientDatum (lineWeights dfix S 1)
  let Q := fluxDatum (lineWeights dfix S 1)
  let b := fun i ω=>U.localPairBulk hU (κ' ω) (P i) (Q i)-U.localPairBulk hU (κ ω) (P i) (Q i)
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  have hP (i : Axis) : CorrectorDatum dfix S (P i).1 (P i).2 := correctorDatum_gradient dfix S i
  have hQ (i : Axis) : CorrectorDatum dfix S (Q i).1 (Q i).2 := correctorDatum_flux dfix S i
  have hh (i : Axis) : MemLp (fun ω=>‖U.weightedEdgeRestrict (b i ω)‖) 2 μ ∧
      lpNorm (fun ω=>‖U.weightedEdgeRestrict (b i ω)‖) 2 μ≤26*C*S^11*t := by
    have hb := U.lpNorm_localPairBulk_restriction hU (P i) (Q i)
      (measurable_multiplierPlaquette m) (measurable_restrictedPlaquette m U D)
      (A:=C*S^10*t) (B:=C*S^11*t) (by positivity) (by positivity)
      (correctorDatum_bounds hS (hP i)).2.1 (correctorDatum_bounds hS (hQ i)).2.1
      (fun d hd=>by
        rcases hd with rfl|rfl
        · exact hl U hs hU D hD _ _ (hP i)
        · exact hl U hs hU D hD _ _ (hQ i))
    refine ⟨hb.1,hb.2.trans ?_⟩
    have hs10 : S^10≤S^11 := pow_le_pow_right₀ hS (by decide)
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs10 (show 0≤24*C by positivity)) (Real.sqrt_nonneg ((2:ℝ)^l/D))]
  let g := fun ω=>∑ i : Axis, ‖U.weightedEdgeRestrict (b i ω)‖
  have hg : MemLp g 2 μ := memLp_finsetSum _ fun i _=>(hh i).1
  have hgl : lpNorm g 2 μ≤78*C*S^11*t := by
    have hsum := lpNorm_sum_le (s:=Finset.univ) (f:=fun i ω=>‖U.weightedEdgeRestrict (b i ω)‖)
      (fun i _=>(hh i).1) (by norm_num)
    have he : g=∑ i : Axis, fun ω=>‖U.weightedEdgeRestrict (b i ω)‖ := by funext ω; simp only [g,Finset.sum_apply]
    rw [he]
    refine hsum.trans ?_
    calc _ ≤ ∑ _ : Axis,26*C*S^11*t := Finset.sum_le_sum fun i _=>(hh i).2
         _ = _ := by simp [Axis]; ring
  have hmeas := U.measurable_weightedEdgeNorm (fun x i=>
    (U.measurable_localDefectBulk hU (measurable_restrictedPlaquette m U D) (lineWeights dfix S 1) x i).sub
      (U.measurable_localDefectBulk hU (measurable_multiplierPlaquette m) (lineWeights dfix S 1) x i))
  let f := fun ω=>‖U.weightedEdgeRestrict (U.localDefectBulk hU (κ' ω) (lineWeights dfix S 1)-
    U.localDefectBulk hU (κ ω) (lineWeights dfix S 1))‖
  have hfm : AEStronglyMeasurable f μ := hmeas.aestronglyMeasurable
  have hm := moment_domination (c:=1) zero_le_one hfm ⟨hg,hgl⟩ (fun ω=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),one_mul]
    change ‖U.weightedEdgeRestrict (U.localDefectBulk hU (κ' ω) (lineWeights dfix S 1)-
      U.localDefectBulk hU (κ ω) (lineWeights dfix S 1))‖≤g ω
    rw [Box.localDefectBulk,Box.localDefectBulk,← Finset.sum_sub_distrib,map_sum]
    exact norm_sum_le _ _)
  change MemLp f 2 μ ∧ lpNorm f 2 μ≤78*C*S^11*t
  exact ⟨hm.1,hm.2.trans_eq (one_mul _)⟩

end OrientedLines
