module

public import OrientedLines.Model.WideCellEnergy
public import OrientedLines.Model.LocalTrialAssembly
public import OrientedLines.Model.TrialErrorIntegrable

/-! # Assembly of the upper trial bound in Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

open Matrix

private theorem wide_assembly_arithmetic {t b Z H K : ℝ} (ht : 0 < t) (ht' : t≤1)
    (hb : 0≤b) (hb' : b≤1) (hZ : 0≤Z ∧ Z≤2) (hH : 0≤H) (hK : 0≤K) :
    (1+Real.sqrt t)*(Z+H*(b^2+Real.sqrt t))+
      2*(1+(Real.sqrt t)⁻¹)*(K*t+H*t) ≤
    Z+(2+7*H+4*K)*(b^2+Real.sqrt t) := by
  let a := Real.sqrt t
  have ha : 0<a := Real.sqrt_pos.mpr ht
  have ha' : a≤1 := Real.sqrt_le_one.mpr ht'
  have ht₀ : a^2=t := Real.sq_sqrt ht.le
  have hE : 0≤b^2+a := by positivity
  have hE' : b^2+a≤2 := by linarith only [pow_le_one₀ hb hb' (n:=2),ha']
  have hY : Z+H*(b^2+a)≤2+2*H := by
    linarith only [hZ.2,mul_le_mul_of_nonneg_left hE' hH]
  have hterm : 2*(1+a⁻¹)*(K*t+H*t)≤4*(K+H)*a := by
    rw [←ht₀]
    have he : 2*(1+a⁻¹)*(K*a^2+H*a^2)=2*(K+H)*(a^2+a) := by field_simp
    rw [he]
    exact (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_of_le_one_right ha.le ha'] :
      a^2+a≤2*a) (by positivity : 0≤2*(K+H))).trans_eq (by ring)
  have hh := mul_le_mul_of_nonneg_left hY ha.le
  have hh' := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg b) : a≤b^2+a)
    (by positivity : 0≤2+2*H+4*(K+H))
  change (1+a)*(Z+H*(b^2+a))+2*(1+a⁻¹)*(K*t+H*t)≤_
  change _≤Z+(2+7*H+4*K)*(b^2+a)
  linarith only [hh,hterm,hh']

/-- The deterministic trial inequality holds almost surely for two cutoffs
and a normalized local datum agreeing with the mean on each cell. -/
theorem ae_corrected_trial_sum {U : Box 3} (P : Partition U) (hU : 0<U.volume)
    {ν α : ℝ} (hv : 0<ν) (hα : 0<α) (m₀ m₁ m : StreamMultipliers dfix (2*Real.pi))
    (a p q : Axis→ℝ) (z : Environment dfix→EdgePair 3) (X : P.Index→Environment dfix→Axis⊕Axis→ℝ)
    (hband : m=m₁-m₀) (hz : ∀ ω,U.IsAdmissible p q (z ω))
    (hdatum : ∀ k ω,datumEquiv 3 (Box.normalizationWeight a*X k ω)=
      ((P.cell k).edgeMean (z ω).1,(P.cell k).edgeMean
        ((z ω).2-(P.cell k).streamOp (multiplierPlaquette m ω) (z ω).1))) :
    ∀ᵐ ω ∂environmentLaw dfix,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₁ ω) p q ≤
      ∑ k,P.cellFraction k*((1+α)*‖(P.cell k).fineResponse (P.cell_volume_pos k) hv
        (multiplierPlaquette m₀ ω) (datumEquiv 3 (Box.normalizationWeight a*X k ω))‖^2+
        2*(1+α⁻¹)*(trialErrorSquare (P.cell k) ν (multiplierPlaquette m₀ ω)
          (multiplierPlaquette m ω) (z ω).1 (z ω).2+
          (P.cell k).bandProjectionDatum (P.cell_volume_pos k) hv m₀ m₁ a ω (X k ω))) := by
  classical
  filter_upwards [ae_multiplierPlaquette_sub m₁ m₀] with ω hω
  have hm : multiplierPlaquette m₁ ω=multiplierPlaquette m₀ ω+multiplierPlaquette m ω := by
    rw [hband,hω]
    abel
  rw [hm]
  refine (coarseForm_le_corrected_trial_sum P hU hv hα (multiplierPlaquette m₀ ω)
    (multiplierPlaquette m ω) p q (z ω) (hz ω)).trans_eq ?_
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [←hdatum k ω,(P.cell k).norm_sq_projectedResponse]
  unfold Box.bandProjectionDatum
  rw [hband]

theorem ae_reference_trial_le (d : ℕ) (U : Box 3) (hU : 0<U.volume)
    (P : Partition U) {s ν α : ℝ} (hs : 0<s) (hv : 0<ν) (hα : 0<α)
    (l n : ℕ) (p q : Axis→ℝ) :
    let μ := environmentLaw d
    let m₀ := dyadicMultipliers d hs hv l
    let m₁ := dyadicMultipliers d hs hv (l+n)
    let a := lineWeights d s ν
    let z := referenceTrialPair d U l (l+n) hs hv p q
    let m := referenceStream d hs hv l n
    let X := fun k => cellDatum (referenceLocalGradient d hs hv l n U p q)
      (referenceLocalResidual d hs hv l n U p q) (P.cell k)
    let w := fun k : P.Index => ((P.cell k).volume:ℝ)/U.volume
    let Y := fun k ω => ‖(P.cell k).fineResponse (P.cell_volume_pos k) hv
      (multiplierPlaquette m₀ ω) (datumEquiv 3 (Box.normalizationWeight a*X k ω))‖^2
    let D := fun k ω => (P.cell k).bandProjectionDatum (P.cell_volume_pos k) hv m₀ m₁ a ω (X k ω)
    let E := fun k ω => trialErrorSquare (P.cell k) ν (multiplierPlaquette m₀ ω)
      (multiplierPlaquette m ω) (z ω).1 (z ω).2
    ∀ᵐ ω ∂μ,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₁ ω)
      (fun i=>p i/Real.sqrt (a i)) (fun i=>Real.sqrt (a i)*q i) ≤
      ∑ k,w k*((1+α)*Y k ω+2*(1+α⁻¹)*(E k ω+D k ω)) := by
  classical
  intro μ m₀ m₁ a z m X w Y D E
  have hband : m=m₁-m₀ := referenceStream_eq_cutoff_sub d hs hv l n
  have hdatum (k : P.Index) (ω : Environment d) :
      datumEquiv 3 (Box.normalizationWeight a*X k ω)=
        ((P.cell k).edgeMean (z ω).1,(P.cell k).edgeMean
          ((z ω).2-(P.cell k).streamOp (multiplierPlaquette m ω) (z ω).1)) := by
    unfold X
    rw [reference_local_data_eq,normalizedDatum_eq]
    apply Prod.ext <;> funext i
    · change Real.sqrt (a i)*(P.cell k).edgeMean (z ω).1 i/Real.sqrt (a i)=_
      rw [mul_comm (Real.sqrt (a i)),mul_div_assoc,div_self (Real.sqrt_pos.2 (lineWeights_pos d hs hv i)).ne',mul_one]
    · change Real.sqrt (a i)*((Real.sqrt (a i))⁻¹*(P.cell k).edgeMean
        ((z ω).2-(P.cell k).streamOp (multiplierPlaquette m ω) (z ω).1) i)=_
      rw [←mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.2 (lineWeights_pos d hs hv i)).ne',one_mul]
  exact ae_corrected_trial_sum P hU hv hα m₀ m₁ m a
    (fun i=>p i/Real.sqrt (a i)) (fun i=>Real.sqrt (a i)*q i) z X hband
    (referenceTrialPair_admissible d U l (l+n) hs hv p q hU) hdatum

private theorem integral_trial_sum_le {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} (L : Ω→ℝ) (Y E D : I→Ω→ℝ) (w : I→ℝ) (α : ℝ)
    (hL : Integrable L μ) (hY : ∀ k,Integrable (Y k) μ)
    (hE : ∀ k,Integrable (E k) μ) (hD : ∀ k,Integrable (D k) μ)
    (htrial : ∀ᵐ ω ∂μ,L ω≤∑ k,w k*((1+α)*Y k ω+2*(1+α⁻¹)*(E k ω+D k ω))) :
    (∫ ω,L ω ∂μ)≤(1+α)*(∑ k,w k*(∫ ω,Y k ω ∂μ))+
      2*(1+α⁻¹)*((∑ k,w k*(∫ ω,E k ω ∂μ))+(∑ k,w k*(∫ ω,D k ω ∂μ))) := by
  classical
  let T := fun k ω=>w k*((1+α)*Y k ω+2*(1+α⁻¹)*(E k ω+D k ω))
  have hT (k) : Integrable (T k) μ := (((hY k).const_mul (1+α)).add
    (((hE k).add (hD k)).const_mul (2*(1+α⁻¹)))).const_mul (w k)
  have hsum := integral_mono_ae hL (integrable_finsetSum _ (fun k _=>hT k)) htrial
  rw [integral_finsetSum _ (fun k _=>hT k)] at hsum
  have hInt (k : I) : (∫ ω,T k ω ∂μ)=w k*((1+α)*(∫ ω,Y k ω ∂μ)+
      2*(1+α⁻¹)*((∫ ω,E k ω ∂μ)+(∫ ω,D k ω ∂μ))) := by
    unfold T
    have hED : Integrable (fun ω=>E k ω+D k ω) μ := (hE k).add (hD k)
    rw [integral_const_mul,integral_add ((hY k).const_mul _) (hED.const_mul _),
      integral_const_mul,integral_const_mul,integral_add (hE k) (hD k)]
  simp_rw [hInt] at hsum
  have hsplit : (∑ k,w k*((1+α)*(∫ ω,Y k ω ∂μ)+
      2*(1+α⁻¹)*((∫ ω,E k ω ∂μ)+(∫ ω,D k ω ∂μ)))) =
      (1+α)*(∑ k,w k*(∫ ω,Y k ω ∂μ))+
        2*(1+α⁻¹)*((∑ k,w k*(∫ ω,E k ω ∂μ))+(∑ k,w k*(∫ ω,D k ω ∂μ))) := by
    rw [←Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsplit] at hsum
  exact hsum

/-- Taking expectations of the deterministic corrected trial bound. -/
theorem integral_reference_trial_le (d : ℕ) (U : Box 3) (hU : 0<U.volume)
    (P : Partition U) {s ν α : ℝ} (hs : 0<s) (hv : 0<ν) (hα : 0<α)
    (l n : ℕ) (p q : Axis→ℝ) :
    let μ := environmentLaw d
    let m₀ := dyadicMultipliers d hs hv l
    let m₁ := dyadicMultipliers d hs hv (l+n)
    let a := lineWeights d s ν
    let z := referenceTrialPair d U l (l+n) hs hv p q
    let m := referenceStream d hs hv l n
    let X := fun k => cellDatum (referenceLocalGradient d hs hv l n U p q)
      (referenceLocalResidual d hs hv l n U p q) (P.cell k)
    let w := fun k : P.Index => ((P.cell k).volume:ℝ)/U.volume
    let Y := fun k ω => ‖(P.cell k).fineResponse (P.cell_volume_pos k) hv
      (multiplierPlaquette m₀ ω) (datumEquiv 3 (Box.normalizationWeight a*X k ω))‖^2
    let D := fun k ω => (P.cell k).bandProjectionDatum (P.cell_volume_pos k) hv m₀ m₁ a ω (X k ω)
    let E := fun k ω => trialErrorSquare (P.cell k) ν (multiplierPlaquette m₀ ω)
      (multiplierPlaquette m ω) (z ω).1 (z ω).2
    (∀ k,Integrable (Y k) μ) → (∀ k,Integrable (D k) μ) →
    (∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₁ ω)
      (fun i=>p i/Real.sqrt (a i)) (fun i=>Real.sqrt (a i)*q i) ∂μ)≤
      (1+α)*(∑ k,w k*(∫ ω,Y k ω ∂μ))+
      2*(1+α⁻¹)*((∑ k,w k*(∫ ω,E k ω ∂μ))+(∑ k,w k*(∫ ω,D k ω ∂μ))) := by
  classical
  intro μ m₀ m₁ a z m X w Y D E hY hD
  have hE (k) : Integrable (E k) μ := integrable_trialErrorSquare (P.cell k) (P.cell_volume_pos k)
    m₀ m (fun ω=>(z ω).1) (fun ω=>(z ω).2) (referenceGradientData d s ν p)
    (trial_gradient_affine d U hs hv l n p q) (memLp_trial_flux d U hs hv l n p q)
  let L := fun ω=>U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₁ ω)
    (fun i=>p i/Real.sqrt (a i)) (fun i=>Real.sqrt (a i)*q i)
  have hL : Integrable L μ := U.integrable_coarseForm (fun _ _=>hv.le)
    (measurable_multiplierPlaquette m₁) (memLp_multiplierPlaquette m₁)
    ((fun i=>p i/Real.sqrt (a i)),(fun i=>Real.sqrt (a i)*q i))
  have htrial : ∀ᵐ ω ∂μ,L ω≤∑ k,w k*((1+α)*Y k ω+2*(1+α⁻¹)*(E k ω+D k ω)) :=
    ae_reference_trial_le d U hU P hs hv hα l n p q
  exact integral_trial_sum_le L Y E D w α hL hY hE hD htrial

/-- The energy inequality for every unit normalized datum in the range
where the reference trial pair is required. -/
theorem wide_trial_unit (d : ℕ) (hd : d=2 ∨ d=3) (c C Cstar : ℝ)
    (hc : 0<c) (hC : 0<C) (hstar : 0<Cstar) :
    ∃ S₀ J : ℝ, 1≤S₀ ∧ 0<J ∧ ∀ {s ν : ℝ} (hs : 0<s) (hv : 0<ν),
      3≤ν → ν≤s → S₀≤s → ∀ l n : ℕ, dyadicRange d c C s ν l →
      Real.log s ≤ (n:ℝ)*Real.log 2 → (n:ℝ)*Real.log 2 ≤ wideGap d s →
      let m₀ := dyadicMultipliers d hs hv l
      let m₁ := dyadicMultipliers d hs hv (l+n)
      let a := lineWeights d s ν
      let δ := (dyadicBox l).meanGradientDefect (dyadicBox_pos l) hv m₀ a
      let b := meanStepB d s ν n
      let t := meanStepT d s ν
      (dyadicBox l).CanonicalMean (dyadicBox_pos l) hv m₀ a →
      δ≤Cstar*meanStepF d s ν → δ≤1 →
      ∀ p q : Axis→ℝ, (∑ i,p i^2)+(∑ i,q i^2)≤1 →
      dyadicEnergy (l+n) hv m₁ a (Sum.elim p q) ≤
        Sum.elim p q ⬝ᵥ (referenceMatrix d b *ᵥ Sum.elim p q)+J*(b^2+Real.sqrt t) := by
  classical
  obtain ⟨S₁,H,hS₁,hH,hcell⟩ := wide_cell_energy d hd c C Cstar hc hC hstar
  obtain ⟨K,hK,hosc⟩ := wide_oscillation d hd c C hc hC
  let S₀ := max S₁ (max ((2/c)^2) (16^4))
  refine ⟨S₀,2+7*H+4*K,hS₁.trans (le_max_left _ _),by positivity,?_⟩
  intro s ν hs hv hv₃ hsv hlarge l n hr hgap hh m₀ m₁ a δ b t hcan hδf hδ p q hpq
  let μ := environmentLaw d
  let U := dyadicBox (l+n)
  have hU := dyadicBox_pos (l+n)
  have hn (i : Axis) : U.size i=2^(l+n) := rfl
  have hsize (i : Axis) : U.size i=2^n*2^l := by rw [hn,pow_add,mul_comm]
  let P := U.uniformPartition (fun _=>2^n) (fun _=>2^l) (fun _=>by positivity) (fun _=>by positivity) hsize
  have hQ (k : P.Index) (i : Axis) : (P.cell k).size i=2^l :=
    Partition.uniform_cell_size _ _ _ _ _ k i
  have ht₀ := meanStepT_bounds hv₃ hsv d
  have ht : 0<t := lt_of_lt_of_le (by positivity : 0<(s^2)⁻¹) ht₀.1
  let α := Real.sqrt t
  have hα : 0<α := Real.sqrt_pos.mpr ht
  have hlarge' : max ((2/c)^2) (16^4)≤s := (le_max_right _ _).trans hlarge
  have hb : 0≤b := meanStepB_nonneg d n hv₃ hsv
  have hb' : b≤1 := meanStepB_le_one_of_wide d hv₃ hsv (max_le_iff.mp hlarge').2 hh
  let z := referenceTrialPair d U l (l+n) hs hv p q
  let m := referenceStream d hs hv l n
  let X := fun k => cellDatum (referenceLocalGradient d hs hv l n U p q)
    (referenceLocalResidual d hs hv l n U p q) (P.cell k)
  let w := fun k : P.Index => ((P.cell k).volume:ℝ)/U.volume
  let Y := fun k ω => ‖(P.cell k).fineResponse (P.cell_volume_pos k) hv
    (multiplierPlaquette m₀ ω) (datumEquiv 3 (Box.normalizationWeight a*X k ω))‖^2
  let D := fun k ω => (P.cell k).bandProjectionDatum (P.cell_volume_pos k) hv m₀ m₁ a ω (X k ω)
  let E := fun k ω => trialErrorSquare (P.cell k) ν (multiplierPlaquette m₀ ω)
    (multiplierPlaquette m ω) (z ω).1 (z ω).2
  let Z := Sum.elim p q ⬝ᵥ (referenceMatrix d b *ᵥ Sum.elim p q)
  have hfine := hcell U P l n hn hQ hs hv hv₃ hsv ((le_max_left _ _).trans hlarge) hr hh hcan hδf hδ p q hpq
  change (∀ k,Integrable (Y k) μ ∧ Integrable (D k) μ) ∧
    (∑ k,w k*(∫ ω,Y k ω ∂μ))≤Z+H*(b^2+Real.sqrt t) ∧
    (∑ k,w k*(∫ ω,D k ω ∂μ))≤H*t at hfine
  have hosc' : (∑ k,w k*(∫ ω,E k ω ∂μ))≤K*t :=
    hosc U P l n hn hQ hs hv hv₃ hsv hlarge' hr hgap hh p q hpq
  have hsum := integral_reference_trial_le d U hU P hs hv hα l n p q
    (fun k=>(hfine.1 k).1) (fun k=>(hfine.1 k).2)
  rw [dyadicEnergy_eq_coarseForm]
  simp only [mul_comm (q _) (Real.sqrt _)]
  refine hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left hfine.2.1 (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add hosc' hfine.2.2) (by positivity))).trans ?_)
  exact wide_assembly_arithmetic ht ht₀.2.2 hb hb' (referenceMatrix_unit_bounds d hb hb' p q hpq) hH.le hK.le

end OrientedLines

