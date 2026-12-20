module

public import OrientedLines.Model.CutoffMoments
public import OrientedLines.Analysis.CountableResponse
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Stochastic stability under restriction of the line variables

The two restriction bounds of Lemma 3.2 are combined with the normalized
cutoff moments for the actual transformed cell minimizer. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal
namespace OrientedLines
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem holderTriple_nat_double (k : ℕ) (hk : 0<k) :
    ENNReal.HolderTriple ((2*k:ℕ):ℝ≥0∞) ((2*k:ℕ):ℝ≥0∞) (k:ℝ≥0∞) := by
  refine ⟨?_⟩
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  rw [← ENNReal.ofReal_natCast (2*k),← ENNReal.ofReal_natCast k,
    ← ENNReal.ofReal_inv_of_pos (by positivity),← ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  push_cast
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lpNorm_product_le_of_double {f g : Ω→ℝ} {k : ℕ} (hk : 0<k)
    (hf : MemLp f ((2*k:ℕ):ℝ≥0∞) μ) (hg : MemLp g ((2*k:ℕ):ℝ≥0∞) μ) :
    MemLp (fun ω => f ω*g ω) k μ ∧
      lpNorm (fun ω => f ω*g ω) k μ≤lpNorm f ((2*k:ℕ):ℝ≥0∞) μ*lpNorm g ((2*k:ℕ):ℝ≥0∞) μ := by
  let : ENNReal.HolderTriple ((2*k:ℕ):ℝ≥0∞) ((2*k:ℕ):ℝ≥0∞) (k:ℝ≥0∞) := holderTriple_nat_double k hk
  have hm : MemLp (fun ω => f ω*g ω) k μ := MemLp.mul' (p:=((2*k:ℕ):ℝ≥0∞)) (q:=((2*k:ℕ):ℝ≥0∞)) (r:=(k:ℝ≥0∞)) hg hf
  refine ⟨hm,?_⟩
  rw [← toReal_eLpNorm hm.aestronglyMeasurable,← toReal_eLpNorm hf.aestronglyMeasurable,
    ← toReal_eLpNorm hg.aestronglyMeasurable,← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
  change eLpNorm (f • g) (k:ℝ≥0∞) μ ≤ _
  exact eLpNorm_smul_le_mul_eLpNorm (p:=((2*k:ℕ):ℝ≥0∞)) (q:=((2*k:ℕ):ℝ≥0∞)) (r:=(k:ℝ≥0∞)) hg.aestronglyMeasurable hf.aestronglyMeasurable

/-- The norm of a squared nonnegative random variable at half the order. -/
theorem lpNorm_sq_eq_double {f : Ω→ℝ} {k : ℕ} (hk : 0<k)
    (hf : MemLp f ((2*k:ℕ):ℝ≥0∞) μ) :
    MemLp (fun ω => f ω^2) k μ ∧
      lpNorm (fun ω => f ω^2) k μ=(lpNorm f ((2*k:ℕ):ℝ≥0∞) μ)^2 := by
  have h := lpNorm_product_le_of_double hk hf hf
  have hm : MemLp (fun ω => f ω^2) k μ := by simpa only [pow_two] using h.1
  refine ⟨hm,?_⟩
  have h1 := lpNorm_pow_eq_integral_even (n:=2*k) (by omega) (even_two.mul_right k) hf.aestronglyMeasurable
  have h2 := lpNorm_pow_eq_integral_nonneg (n:=k) hk.ne' hm.aestronglyMeasurable (fun _ => sq_nonneg _)
  apply (pow_left_inj₀ lpNorm_nonneg (sq_nonneg _) hk.ne').mp
  rw [h2,← pow_mul,h1]
  congr 1
  funext ω
  rw [pow_mul]

/-- The probabilistic part of the stability estimate, before substituting the
cutoff moment and restriction bounds. -/
theorem lpNorm_stability_le {d y z : Ω→ℝ} {k : ℕ} (hk : 1≤k)
    (hd : MemLp d ((4*k:ℕ):ℝ≥0∞) μ) (hy : MemLp y ((2*k:ℕ):ℝ≥0∞) μ)
    (hz : AEStronglyMeasurable z μ)
    (hle : ∀ ω, |z ω|≤d ω*(3+d ω)*y ω) :
    MemLp z k μ ∧ lpNorm z k μ≤
      (3*lpNorm d ((2*k:ℕ):ℝ≥0∞) μ+(lpNorm d ((4*k:ℕ):ℝ≥0∞) μ)^2)*
        lpNorm y ((2*k:ℕ):ℝ≥0∞) μ := by
  have hk0 : 0<k := hk
  have hd' : MemLp d ((2*k:ℕ):ℝ≥0∞) μ := hd.mono_exponent (by exact_mod_cast (show 2*k≤4*k by omega))
  have hD : MemLp d ((2*(2*k):ℕ):ℝ≥0∞) μ := by simpa only [← Nat.mul_assoc] using hd
  have hsq := lpNorm_sq_eq_double (show 0<2*k by omega) hD
  have hsum : MemLp (fun ω => 3*d ω+(d ω)^2) ((2*k:ℕ):ℝ≥0∞) μ := (hd'.const_mul 3).add hsq.1
  have hp := lpNorm_product_le_of_double hk0 hsum hy
  have hle' : ∀ ω, ‖z ω‖≤(3*d ω+(d ω)^2)*y ω := by
    intro ω
    rw [Real.norm_eq_abs]
    convert hle ω using 1
    ring
  refine ⟨hp.1.mono' hz (Filter.Eventually.of_forall hle'),(lpNorm_mono_real hp.1 hle').trans (hp.2.trans ?_)⟩
  apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
  have hnorm := lpNorm_add_le (g:=fun ω => (d ω)^2) (hd'.const_mul 3) (by exact_mod_cast (show 1≤2*k by omega))
  change lpNorm (fun ω => 3*d ω+(d ω)^2) ((2*k:ℕ):ℝ≥0∞) μ≤_ at hnorm
  rw [show (fun ω => 3*d ω) = (3:ℝ) • d from rfl,lpNorm_const_smul,hsq.2] at hnorm
  simpa only [← Nat.mul_assoc,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤3)] using hnorm

end OrientedLines

open MeasureTheory Filter OrientedLines.Analysis
open scoped ENNReal NNReal Topology
namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The transformed minimizer is continuous in the finitely many plaquette entries. -/
theorem continuous_responseMinimizer (ν : ℝ) (P : Datum d) :
    Continuous (fun κ : U.PlaquetteSpace =>
      transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
        (1+U.responseCoefficientCLM ν κ)) := by
  rw [continuous_iff_seqContinuous]
  intro a b hab
  apply tendsto_minimizer_of_nilpotent_series
  · intro n m
    ext z : 1
    exact U.responseCoefficient_mul_zero ν (U.plaquetteExtend (a n)) (U.plaquetteExtend (a m)) z
  · exact (U.responseCoefficientCLM ν).continuous.continuousAt.tendsto.comp hab

theorem aestronglyMeasurable_responseMinimizer (hU : 0<U.volume) (ν : ℝ)
    (P : Datum d) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκ : ∀ x i j, AEStronglyMeasurable (fun ω => κ ω x i j) μ) :
    AEStronglyMeasurable (fun ω => transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
        (1+U.responseCoefficient ν (κ ω))) μ := by
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ↥U.plaquettes => ℝ)
  have h : AEStronglyMeasurable (fun ω => U.plaquetteRestrict (κ ω)) μ := by
    have hv : AEStronglyMeasurable (fun ω (p : ↥U.plaquettes) => κ ω p.val.1 p.val.2.1 p.val.2.2) μ :=
      (aemeasurable_pi_lambda _ (fun (p : ↥U.plaquettes) => (hκ p.val.1 p.val.2.1 p.val.2.2).aemeasurable)).aestronglyMeasurable
    exact E.symm.continuous.comp_aestronglyMeasurable hv
  have hh := (U.continuous_responseMinimizer ν P).comp_aestronglyMeasurable h
  exact hh.congr (Filter.Eventually.of_forall fun ω => by dsimp only; rw [U.responseCoefficientCLM_apply hU])

theorem memLp_responseCoefficient (hU : 0<U.volume) (ν : ℝ)
    {κ : Ω→Site d→Fin d→Fin d→ℝ} {p : ℝ≥0∞}
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) p μ) :
    MemLp (fun ω => U.responseCoefficient ν (κ ω)) p μ := by
  have h : MemLp (fun ω => U.plaquetteRestrict (κ ω)) p μ :=
    MemLp.of_eval_piLp fun q => hκ q.val.1 q.val.2.1 q.val.2.2
  have hh := h.continuousLinearMap_comp (U.responseCoefficientCLM ν)
  exact (memLp_congr_ae (Filter.Eventually.of_forall fun ω => U.responseCoefficientCLM_apply hU ν (κ ω))).1 hh

/-- The L²k norm of the transformed minimizing field is the square root of
the Lk norm of the cell energy. -/
theorem lpNorm_responseMinimizer_norm_eq (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (P : Datum d) {κ : Ω→Site d→Fin d→Fin d→ℝ} {k : ℕ} (hk : 0<k)
    (hE : MemLp (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) P.1 P.2) k μ) :
    let Y := fun ω => transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
        (1+U.responseCoefficient ν (κ ω))
    MemLp (fun ω => ‖Y ω‖) ((2*k:ℕ):ℝ≥0∞) μ ∧
    (lpNorm (fun ω => ‖Y ω‖) ((2*k:ℕ):ℝ≥0∞) μ)^2 =
      lpNorm (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) P.1 P.2) k μ := by
  dsimp only
  let Y := fun ω => transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
        (1+U.responseCoefficient ν (κ ω))
  let E := fun ω => U.coarseForm (fun _ _ => ν) (κ ω) P.1 P.2
  have he ω : E ω=‖Y ω‖^2 := U.coarseForm_eq_response_norm_sq hU hν (κ ω) P
  have hE0 ω : 0≤E ω := by rw [he]; positivity
  have h := hE.norm_rpow_div (2:ℝ≥0∞)⁻¹
  have hcast : (k:ℝ≥0∞)/2⁻¹=((2*k:ℕ):ℝ≥0∞) := by rw [div_eq_mul_inv,inv_inv,Nat.cast_mul,Nat.cast_ofNat,mul_comm]
  rw [hcast] at h
  have hY : MemLp (fun ω => ‖Y ω‖) ((2*k:ℕ):ℝ≥0∞) μ := by
    convert h using 1
    funext ω
    change ‖Y ω‖=‖E ω‖ ^ ((2:ℝ≥0∞)⁻¹).toReal
    rw [Real.norm_eq_abs,abs_of_nonneg (hE0 ω),he,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
      show (2:ℝ)⁻¹=1/2 by norm_num,← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)]
  refine ⟨hY,?_⟩
  have h1 := lpNorm_pow_eq_integral_nonneg (n:=2*k) (by omega) hY.aestronglyMeasurable (fun _ => norm_nonneg _)
  have h2 := lpNorm_pow_eq_integral_nonneg (n:=k) hk.ne' hE.aestronglyMeasurable hE0
  apply (pow_left_inj₀ (sq_nonneg _) lpNorm_nonneg hk.ne').mp
  rw [← pow_mul,h1,h2]
  congr 1
  funext ω
  change ‖Y ω‖^(2*k)=E ω^k
  rw [he,pow_mul]
variable [IsProbabilityMeasure μ]

/-- The stochastic stability estimate of Lemma 3.2 in terms of the moments
of the difference of the stream operators and of the original cell energy. -/
theorem lpNorm_responseMinimizer_sub_le (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (P : Datum d) {κ κ' : Ω→Site d→Fin d→Fin d→ℝ} {k : ℕ} (hk : 1≤k)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) ((4*k:ℕ):ℝ≥0∞) μ)
    (hκ' : ∀ x i j, MemLp (fun ω => κ' ω x i j) ((4*k:ℕ):ℝ≥0∞) μ)
    (hE : MemLp (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) P.1 P.2) k μ) :
    let Y := fun ω => transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
        (1+U.responseCoefficient ν (κ ω))
    let Y' := fun ω => transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
        (1+U.responseCoefficient ν (κ' ω))
    let D := fun ω => ‖U.responseCoefficient ν (κ ω)-U.responseCoefficient ν (κ' ω)‖
    MemLp (fun ω => ‖Y' ω-Y ω‖) k μ ∧ lpNorm (fun ω => ‖Y' ω-Y ω‖) k μ≤
      (3*lpNorm D ((2*k:ℕ):ℝ≥0∞) μ+(lpNorm D ((4*k:ℕ):ℝ≥0∞) μ)^2)*
        Real.sqrt (lpNorm (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) P.1 P.2) k μ) := by
  dsimp only
  let Y := fun ω => transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
        (1+U.responseCoefficient ν (κ ω))
  let Y' := fun ω => transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
        (1+U.responseCoefficient ν (κ' ω))
  let D := fun ω => ‖U.responseCoefficient ν (κ ω)-U.responseCoefficient ν (κ' ω)‖
  have hD : MemLp D ((4*k:ℕ):ℝ≥0∞) μ :=
    ((U.memLp_responseCoefficient hU ν hκ).sub (U.memLp_responseCoefficient hU ν hκ')).norm
  have hY := U.lpNorm_responseMinimizer_norm_eq hU hν P (show 0<k from hk) hE
  have hYm : AEStronglyMeasurable Y μ :=
    U.aestronglyMeasurable_responseMinimizer hU ν P (fun x i j => (hκ x i j).aestronglyMeasurable)
  have hYm' : AEStronglyMeasurable Y' μ :=
    U.aestronglyMeasurable_responseMinimizer hU ν P (fun x i j => (hκ' x i j).aestronglyMeasurable)
  have hle ω : |‖Y' ω-Y ω‖|≤D ω*(3+D ω)*‖Y ω‖ := by
    rw [abs_of_nonneg (norm_nonneg _)]
    have h := U.norm_responseMinimizer_sub_le ν P (κ ω) (κ' ω)
    dsimp only at h
    have he : U.responseCoefficient ν (κ' ω-κ ω)=U.responseCoefficient ν (κ' ω)-U.responseCoefficient ν (κ ω) :=
      (U.responseCoefficientLinear ν).map_sub _ _
    rw [he,norm_sub_rev (U.responseCoefficient ν (κ' ω)) (U.responseCoefficient ν (κ ω))] at h
    exact h
  have hh := lpNorm_stability_le hk hD hY.1 (hYm'.sub hYm).norm hle
  have hnorm : lpNorm (fun ω => ‖Y ω‖) ((2*k:ℕ):ℝ≥0∞) μ =
      Real.sqrt (lpNorm (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) P.1 P.2) k μ) := by
    rw [← hY.2,Real.sqrt_sq lpNorm_nonneg]
  exact ⟨hh.1,by rw [← hnorm]; exact hh.2⟩

end OrientedLines.Discrete.Box
open MeasureTheory
open scoped ENNReal
namespace OrientedLines
/-- Absorb the logarithmic factor in the restriction estimate using (range). -/
theorem restriction_rate_polynomial {C H S R D : ℝ}
    (hC : 0≤C) (hH : 0≤H) (hS : 1≤S) (hR : 2≤R) (hD : 4*R≤D)
    (hlog : 1+Real.log R≤H*S^2) (k : ℕ) (hk : 1≤k) :
    C*S^2*Real.sqrt ((4*(k:ℝ)+Real.log (2+R))*R/D) ≤
      C*Real.sqrt (4+H)*S^3*(k:ℝ)*Real.sqrt (R/D) := by
  have hR0 : 0<R := by linarith
  have hD0 : 0<D := by linarith
  have hlog2 : Real.log (2+R)≤1+Real.log R := by
    calc
      _ ≤ Real.log (2*R) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2+Real.log R := Real.log_mul (by norm_num) hR0.ne'
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hs2 : 1≤S^2 := by nlinarith
  have hk2 : (k:ℝ)≤(k:ℝ)^2 := by nlinarith
  have hlarge : 4*(k:ℝ)+Real.log (2+R)≤(4+H)*S^2*(k:ℝ)^2 := by
    have h1 : 4*(k:ℝ)≤4*S^2*(k:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right hs2 (sq_nonneg (k:ℝ))]
    have h2 : H*S^2≤H*S^2*(k:ℝ)^2 := by
      simpa using mul_le_mul_of_nonneg_left (show 1≤(k:ℝ)^2 by nlinarith) (show 0≤H*S^2 by positivity)
    nlinarith only [h1,h2,hlog2,hlog]
  calc
    _ ≤ C*S^2*Real.sqrt (((4+H)*S^2*(k:ℝ)^2)*(R/D)) := by
      rw [mul_div_assoc]
      gcongr
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0≤(4+H)*S^2*(k:ℝ)^2),
        Real.sqrt_mul (by positivity : 0≤(4+H)*S^2),
        Real.sqrt_mul (by positivity : 0≤4+H),Real.sqrt_sq (by linarith : 0≤S),
        Real.sqrt_sq (by positivity : 0≤(k:ℝ))]
      ring

/-- The product of the two stability factors has the desired square-root
decay in the ratio of the cube side to the restriction distance. -/
theorem restriction_stability_polynomial {A B S R D : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hS : 1≤S) (hR : 0<R) (hD : R≤D) {k : ℕ} (hk : 1≤k) :
    ((3*(A*S^3*k*Real.sqrt (R/D)))+(A*S^3*k*Real.sqrt (R/D))^2)*
      (B*S*k) ≤ (3*A+A^2)*B*S^7*(k:ℝ)^3*Real.sqrt (R/D) := by
  have hD0 : 0<D := hR.trans_le hD
  have hu : Real.sqrt (R/D)≤1 := by
    simpa using Real.sqrt_le_sqrt ((div_le_one hD0).2 hD)
  have hu0 : 0≤Real.sqrt (R/D) := Real.sqrt_nonneg _
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hs : 0≤S := by linarith
  let u := Real.sqrt (R/D)
  have h1 : S^3≤S^6 := pow_le_pow_right₀ hS (by norm_num)
  have h2 : S^3*(k:ℝ)≤S^6*(k:ℝ)^2 := by gcongr; nlinarith
  have h3 : u^2≤u := by nlinarith
  have h4 : (A*S^3*(k:ℝ)*u)^2≤A^2*S^6*(k:ℝ)^2*u := by
    rw [show (A*S^3*(k:ℝ)*u)^2=A^2*S^6*(k:ℝ)^2*u^2 by ring]
    gcongr
  have h5 : 3*(A*S^3*k*u)≤3*A*(S^6*(k:ℝ)^2)*u := by
    calc
      _ = (3*A)*(S^3*(k:ℝ))*u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hu0
  change (3*(A*S^3*k*u)+(A*S^3*k*u)^2)*(B*S*k)≤_
  calc
    _ ≤ (3*A*(S^6*(k:ℝ)^2)*u + A^2*S^6*(k:ℝ)^2*u)*(B*S*k) :=
      mul_le_mul_of_nonneg_right (add_le_add h5 h4) (by positivity)
    _ = _ := by ring

end OrientedLines
namespace OrientedLines
open MeasureTheory Discrete OrientedLines.Analysis
open scoped ENNReal NNReal
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- Both restriction estimates hold for the normalized minimizing field of the actual
cutoff line model. The constant depends only on the upper scale constant in (range). -/
theorem exists_lpNorm_cutoff_minimizer_restriction_scaled_le (C₀ : ℝ) (hC₀ : 0<C₀) :
    ∃ C : ℝ, 0<C ∧ ∀ {dfix : ℕ} (hd : dfix=2 ∨ dfix=3)
      (U : Box 3) (R : ℕ) (hR : 2≤R) (hsize : ∀ j,U.size j=R) (hn : U.plaquettes.Nonempty)
      (S ν D : ℝ) (hν : 1≤ν) (hS : ν≤S) (hD : 4*R≤D)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hr : 0<1/(R:ℝ)) (k : ℕ) (hk : 1≤k) (p q : Axis→ℝ),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
        (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
        (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
      let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
      let A := retainedLines (dfix:=dfix) U D
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j)))
      let κ' := fun (ω : Environment dfix) x i j => lineField dfix
        (streamLineCoeffs m x i j-omittedLineCoeffs A (streamLineCoeffs m x i j)) ω
      let P : Datum 3 := (fun j => p j/Real.sqrt (a j),fun j => Real.sqrt (a j)*q j)
      let Y := fun ω => transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
        (1+U.responseCoefficient ν (κ ω))
      let Y' := fun ω => transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
        (1+U.responseCoefficient ν (κ' ω))
      MemLp (fun ω => ‖Y' ω-Y ω‖) k (environmentLaw dfix) ∧
      lpNorm (fun ω => ‖Y' ω-Y ω‖) k (environmentLaw dfix)≤
        C*S^7*(k:ℝ)^3*Real.sqrt ((R:ℝ)/D)*Real.sqrt ((∑ j,p j^2)+(∑ j,q j^2)) := by
  obtain ⟨C₁,hC₁,h₁⟩ := exists_lpNorm_responseCoefficient_restriction_le
  let C₂ := 2+2304*(Real.exp 2)^2*(2*Real.pi*(5*C₀))
  let A₀ := C₁*Real.sqrt (4+C₀)
  let B₀ := Real.sqrt C₂
  have hC₂ : 0<C₂ := by dsimp [C₂]; positivity
  have hA₀ : 0<A₀ := by dsimp [A₀]; positivity
  have hB₀ : 0<B₀ := Real.sqrt_pos.2 hC₂
  refine ⟨(3*A₀+A₀^2)*B₀,by positivity,?_⟩
  intro dfix hd U R hR hsize hn S ν D hν hS hD hRange hr k hk p q hc
  dsimp only
  let a := fun j : Axis => if j.val<dfix then S else ν
  let σ := fun (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) => a j.val
  have hσ' (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) : 1≤σ i j ∧ σ i j≤S := by
    dsimp [σ,a]; split <;> constructor <;> linarith
  let K := fun i => ballComplCutoff (T:=2*Real.pi) (fun j => zero_lt_one.trans_le (hσ' i j).1) hr
  let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
  let A := retainedLines (dfix:=dfix) U D
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j)))
  let κ' := fun (ω : Environment dfix) x i j => lineField dfix
    (streamLineCoeffs m x i j-omittedLineCoeffs A (streamLineCoeffs m x i j)) ω
  let P : Datum 3 := (fun j => p j/Real.sqrt (a j),fun j => Real.sqrt (a j)*q j)
  let Δ := fun ω => ‖U.responseCoefficient ν (κ ω)-U.responseCoefficient ν (κ' ω)‖
  have hR2 : (2:ℝ)≤R := by exact_mod_cast hR
  have hR0 : 0<(R:ℝ) := by linarith
  have hD0 : 0<D := by linarith
  have hS1 : 1≤S := hν.trans hS
  have hν0 : 0<ν := by linarith
  have hS0 : 0<S := by linarith
  have hsize' j : 0<U.size j := by rw [hsize]; omega
  have hU : 0<U.volume := U.volume_pos_iff.mpr hsize'
  have hr1 : 1/(R:ℝ)≤1 := (div_le_one hR0).2 (by linarith)
  have hL : 1+Real.log (R:ℝ)≤C₀*S^2 := by
    by_cases hh : dfix=2
    · rw [if_pos hh] at hRange
      have hpow : S^(3/2:ℝ)=S*Real.sqrt S := by
        rw [Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hS0,Real.rpow_one]
      rw [hpow] at hRange
      refine hRange.trans ?_
      calc
        _ ≤ C₀*Real.sqrt S*(S*Real.sqrt S) := by gcongr
        _ = _ := by
          rw [show C₀*Real.sqrt S*(S*Real.sqrt S)=C₀*S*(Real.sqrt S)^2 by ring,Real.sq_sqrt hS0.le]
          ring
    · rwa [if_neg hh] at hRange
  have hcut := log_cutoff_range hν hS (by linarith : (1:ℝ)≤R) hC₀.le hRange
  have hE := lpNorm_stationary_cutoff_normalized_coarseForm_le U hsize' hd hν hS
    (show 0≤5*C₀ by positivity) hr hr1 hcut k hk p q
  let c2 := (∑ j,p j^2)+(∑ j,q j^2)
  have hc2 : 0≤c2 := by dsimp [c2]; positivity
  have heBound : lpNorm (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) P.1 P.2) k (environmentLaw dfix) ≤ C₂*(k:ℝ)*S*c2 := hE.2
  have hm x i j : MemLp (fun ω => κ ω x i j) ((4*k:ℕ):ℝ≥0∞) (environmentLaw dfix) := by
    have h := (hasSubgaussianMGF_lineField (streamLineCoeffs m x i j)).memLp ((4*k:ℕ):NNReal)
    exact_mod_cast (memLp_congr_ae (ae_lineField_streamLineCoeffs m x i j)).1 h
  have hm' x i j : MemLp (fun ω => κ' ω x i j) ((4*k:ℕ):ℝ≥0∞) (environmentLaw dfix) := by
    simpa [κ'] using (hasSubgaussianMGF_lineField
      (streamLineCoeffs m x i j-omittedLineCoeffs A (streamLineCoeffs m x i j))).memLp ((4*k:ℕ):NNReal)
  have hh := U.lpNorm_responseMinimizer_sub_le hU hν0 P hk hm hm' hE.1
  let M := A₀*S^3*(k:ℝ)*Real.sqrt ((R:ℝ)/D)
  have hΔ4 : lpNorm Δ ((4*k:ℕ):ℝ≥0∞) (environmentLaw dfix) ≤ M := by
    have h := h₁ U R hR hsize hn σ S D ν hS1 hσ' hD hν (4*k) (by omega) hr
    refine h.trans ?_
    push_cast
    exact restriction_rate_polynomial hC₁.le hC₀.le hS1 hR2 hD hL k hk
  have hΔ2 : lpNorm Δ ((2*k:ℕ):ℝ≥0∞) (environmentLaw dfix) ≤ M := by
    have h := h₁ U R hR hsize hn σ S D ν hS1 hσ' hD hν (2*k) (by omega) hr
    refine h.trans ?_
    have hmid : C₁*S^2*Real.sqrt (((2*k:ℕ)+Real.log (2+R:ℝ))*R/D)≤
        C₁*S^2*Real.sqrt ((4*(k:ℝ)+Real.log (2+R:ℝ))*R/D) := by
      push_cast
      gcongr <;> linarith
    exact hmid.trans (restriction_rate_polynomial hC₁.le hC₀.le hS1 hR2 hD hL k hk)
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hB : Real.sqrt (lpNorm (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) P.1 P.2) k (environmentLaw dfix))≤B₀*S*k*Real.sqrt c2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,mul_pow,show B₀^2=C₂ from Real.sq_sqrt hC₂.le,Real.sq_sqrt hc2]
    refine heBound.trans ?_
    calc
      _ ≤ C₂*(k:ℝ)^2*S^2*c2 := by gcongr <;> nlinarith
      _ = _ := by ring
  refine ⟨hh.1,hh.2.trans ?_⟩
  calc
    _ ≤ (3*M+M^2)*(B₀*S*k*Real.sqrt c2) := by
      apply mul_le_mul
      · exact add_le_add (mul_le_mul_of_nonneg_left hΔ2 (by norm_num))
          (pow_le_pow_left₀ lpNorm_nonneg hΔ4 2)
      · exact hB
      · positivity
      · dsimp [M]; positivity
    _ = ((3*M+M^2)*(B₀*S*k))*Real.sqrt c2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (restriction_stability_polynomial hA₀.le hB₀.le hS1 hR0 (by linarith) hk) (Real.sqrt_nonneg _)
/-- Lemma 3.2 for data of norm at most one. -/
theorem exists_lpNorm_cutoff_minimizer_restriction_le (C₀ : ℝ) (hC₀ : 0<C₀) :
    ∃ C : ℝ, 0<C ∧ ∀ {dfix : ℕ} (hd : dfix=2 ∨ dfix=3)
      (U : Box 3) (R : ℕ) (hR : 2≤R) (hsize : ∀ j,U.size j=R) (hn : U.plaquettes.Nonempty)
      (S ν D : ℝ) (hν : 1≤ν) (hS : ν≤S) (hD : 4*R≤D)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hr : 0<1/(R:ℝ)) (k : ℕ) (hk : 1≤k) (p q : Axis→ℝ)
      (hc : (∑ j,p j^2)+(∑ j,q j^2)≤1),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
        (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
        (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
      let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
      let A := retainedLines (dfix:=dfix) U D
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j)))
      let κ' := fun (ω : Environment dfix) x i j => lineField dfix
        (streamLineCoeffs m x i j-omittedLineCoeffs A (streamLineCoeffs m x i j)) ω
      let P : Datum 3 := (fun j => p j/Real.sqrt (a j),fun j => Real.sqrt (a j)*q j)
      let Y := fun ω => transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
        (1+U.responseCoefficient ν (κ ω))
      let Y' := fun ω => transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
        (1+U.responseCoefficient ν (κ' ω))
      MemLp (fun ω => ‖Y' ω-Y ω‖) k (environmentLaw dfix) ∧
      lpNorm (fun ω => ‖Y' ω-Y ω‖) k (environmentLaw dfix)≤
        C*S^7*(k:ℝ)^3*Real.sqrt ((R:ℝ)/D) := by
  obtain ⟨C,hC,h⟩ := exists_lpNorm_cutoff_minimizer_restriction_scaled_le C₀ hC₀
  refine ⟨C,hC,?_⟩
  intro dfix hd U R hR hsize hn S ν D hν hS hD hRange hr k hk p q hc
  have hh := h hd U R hR hsize hn S ν D hν hS hD hRange hr k hk p q
  exact ⟨hh.1,hh.2.trans (by
    have hS0 : 0≤S := by linarith
    have hroot : Real.sqrt ((∑ j,p j^2)+(∑ j,q j^2))≤1 := by
      simpa using Real.sqrt_le_sqrt hc
    simpa using mul_le_mul_of_nonneg_left hroot (by positivity :
      0≤C*S^7*(k:ℝ)^3*Real.sqrt ((R:ℝ)/D)))⟩
end OrientedLines
