module

public import OrientedLines.Model.LineEnumeration
public import OrientedLines.Analysis.CountableResponse
public import OrientedLines.Discrete.TrialMoments

/-! # Uniform moments for finite truncations of line streams -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]

theorem continuous_real_sgn : Continuous (fun b : Bool => (sgn b : ℝ)) := continuous_of_discreteTopology

theorem abs_real_sgn (b : Bool) : |(sgn b : ℝ)| ≤ 1 := by cases b <;> norm_num [sgn]

theorem hasSubgaussianMGF_line_sign (b : ℕ) :
    HasSubgaussianMGF (fun ω : ℕ → Bool => (sgn (ω b):ℝ)) 1
      (Measure.infinitePi fun _ : ℕ => fairOrientation) :=
  hasSubgaussianMGF_infinite_iid_coord fairOrientation _ continuous_real_sgn.measurable
    (hasSubgaussianMGF_bounded_centered fairOrientation _ continuous_real_sgn.measurable
      abs_real_sgn integral_sgn_fairOrientation) b

theorem memLp_lpNorm_partial_sign (a : ℕ → ℝ) (N k : ℕ) (hk : 1 ≤ k)
    {M : ℝ} (hM : 1 ≤ M) (ha : ∑ b ∈ range N, (a b)^2 ≤ M^2) :
    let μ := Measure.infinitePi fun _ : ℕ => fairOrientation
    let f := fun ω : ℕ → Bool => ∑ b ∈ range N, a b*(sgn (ω b):ℝ)
    MemLp f ((2*k:ℕ):ℝ≥0∞) μ ∧
      lpNorm f ((2*k:ℕ):ℝ≥0∞) μ ≤ (2*Real.exp (1/2)*(2*k:ℝ))*M := by
  dsimp only
  let μ := Measure.infinitePi fun _ : ℕ => fairOrientation
  let X := fun b (ω : ℕ → Bool) => (sgn (ω b):ℝ)
  let f := fun ω : ℕ → Bool => ∑ b ∈ range N, a b*X b ω
  have hi : iIndepFun X μ := iIndepFun_infinitePi (X:=fun _ => fun b : Bool => (sgn b:ℝ)) fun _ =>
    continuous_real_sgn.measurable
  have hG := hasSubgaussianMGF_weighted_partial X hi hasSubgaussianMGF_line_sign a N
  let c : ℝ≥0 := ⟨M^2,sq_nonneg _⟩
  have hc : 0 < c := by exact_mod_cast (show 0 < M^2 by positivity)
  have hG' : HasSubgaussianMGF f c μ := by
    refine ⟨hG.integrable_exp_mul,fun t => (hG.mgf_le t).trans ?_⟩
    apply Real.exp_le_exp.mpr
    have he : ((∑ b∈range N,‖a b‖₊^2 : ℝ≥0):ℝ) = ∑ b∈range N,(a b)^2 := by
      simp [Real.norm_eq_abs,sq_abs]
    rw [he]
    change (∑ b∈range N,(a b)^2)*t^2/2 ≤ M^2*t^2/2
    gcongr
  have hmem : MemLp f ((2*k:ℕ):ℝ≥0∞) μ := by
    simpa using hG'.memLp (2*k:ℕ)
  refine ⟨hmem,?_⟩
  let A := 2*Real.exp (1/2)
  have hA : 1 ≤ A := by
    have he : 1 ≤ Real.exp (1/2) := Real.one_le_exp (by norm_num)
    dsimp [A]
    linarith
  have hm := integral_abs_pow_le_sqrt hG' hc (2*k)
  have he : Real.sqrt (c:ℝ) = M := by change Real.sqrt (M^2)=M; rw [Real.sqrt_sq (by linarith)]
  rw [he] at hm
  have hkn : 2*k ≠ 0 := by omega
  have hke : Even (2*k) := even_two_mul k
  change lpNorm f ((2*k:ℕ):ℝ≥0∞) μ ≤ (A*(2*k:ℝ))*M
  apply (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) hkn).mp
  rw [lpNorm_pow_eq_integral_even hkn hke hmem.aestronglyMeasurable,mul_pow,mul_pow]
  rw [show (∫ ω, f ω^(2*k) ∂μ) = ∫ ω, |f ω|^(2*k) ∂μ by simp only [hke.pow_abs]]
  have hAp : A ≤ A^(2*k) := by
    calc
      A = A^1 := by simp
      _ ≤ A^(2*k) := pow_le_pow_right₀ hA (by omega)
  have hfac : ((2*k:ℕ).factorial:ℝ) ≤ (2*k:ℝ)^(2*k) := by exact_mod_cast Nat.factorial_le_pow (2*k)
  exact hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul hAp hfac (by positivity) (by positivity)) (by positivity))

theorem partial_lineStreamEnergy_eq (e : ℕ ≃ LineIndex dfix)
    (m : StreamMultipliers dfix T) (U : Box 3) (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (P : Datum 3) (N : ℕ) (ω : ℕ → Bool) :
    partialStreamEnergy (U.responseVariations ν) (U.responseBase ν P)
      (fun b => U.responseCoefficient ν (fun x k l => streamLineCoeffs m x k l (e b)))
      (fun b : Bool => (sgn b:ℝ)) N ω =
      U.coarseForm (fun _ _ => ν)
        (fun x k l => ∑ b ∈ range N, streamLineCoeffs m x k l (e b)*(sgn (ω b):ℝ)) P.1 P.2 := by
  rw [partialStreamEnergy_eq,U.coarseForm_eq_response_norm_sq hU hν,← U.responseCoefficient_sum]
  congr 5
  funext x k l
  simp [Finset.sum_apply,mul_comm]

theorem integral_partial_lineStreamEnergy_le (e : ℕ ≃ LineIndex dfix)
    (m : StreamMultipliers dfix T) (U : Box 3) (hsize : ∀ j, 0 < U.size j)
    (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν) {V M : ℝ}
    (hV : 0 ≤ V) (h : ∀ i j, ‖m i j‖^2≤V) (hM : 1≤M) (hVM : 16*V≤M^2)
    (P : Datum 3) (N k : ℕ) (hk : 1≤k) :
    let μ := Measure.infinitePi fun _ : ℕ => fairOrientation
    let B := 2*Real.exp (1/2)*(2*k:ℝ)*M
    ∫ ω, (partialStreamEnergy (U.responseVariations ν) (U.responseBase ν P)
      (fun b => U.responseCoefficient ν (fun x k l => streamLineCoeffs m x k l (e b)))
      (fun b : Bool => (sgn b:ℝ)) N ω)^k ∂μ ≤
        (ν*(∑ j, P.1 j^2)+2*ν⁻¹*(∑ j, P.2 j^2)+6*ν⁻¹*(8*(∑ j, |P.1 j|)*B)^2)^k := by
  dsimp only
  let μ := Measure.infinitePi fun _ : ℕ => fairOrientation
  let κ := fun (ω : ℕ → Bool) x k l => ∑ b ∈ range N, streamLineCoeffs m x k l (e b)*(sgn (ω b):ℝ)
  let B := 2*Real.exp (1/2)*(2*k:ℝ)*M
  have hκm (x : Site 3) (i j : Axis) : Measurable (fun ω => κ ω x i j) :=
    Finset.measurable_sum _ fun b _ => measurable_const.mul (continuous_real_sgn.measurable.comp (measurable_pi_apply b))
  have hκ (x : Site 3) (i j : Axis) :
      MemLp (fun ω => κ ω x i j) ((2*k:ℕ):ℝ≥0∞) μ ∧
      lpNorm (fun ω => κ ω x i j) ((2*k:ℕ):ℝ≥0∞) μ ≤ B := by
    apply memLp_lpNorm_partial_sign _ N k hk hM
    have hh := (sum_sq_lineCoeffs_le (streamLineCoeffs m x i j) ((range N).map e.toEmbedding)).trans
      ((norm_sq_streamLineCoeffs_le m hV h x i j).trans hVM)
    simpa only [Finset.sum_map,Equiv.toEmbedding_apply] using hh
  have hB : 0≤B := by dsimp [B]; positivity
  have hh := U.lpNorm_coarseForm_le k hk hsize hν hκm (fun x i j => (hκ x i j).1)
    hB (fun x i j => (hκ x i j).2) P.1 P.2
  simp_rw [partial_lineStreamEnergy_eq e m U hU hν P N]
  rw [← lpNorm_pow_eq_integral_nonneg (by omega : k≠0) hh.1.aestronglyMeasurable
    (fun ω => U.coarseForm_nonneg (fun _ _ => hν.le) _ _ _)]
  exact pow_le_pow_left₀ lpNorm_nonneg hh.2 k
end OrientedLines

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]

noncomputable def lineTrialMomentBound (ν M P₀ : ℝ) (k : ℕ) : ℝ :=
  ν*(3*P₀^2)+2*ν⁻¹*(3*P₀^2)+6*ν⁻¹*(8*(3*P₀)*(2*Real.exp (1/2)*(2*k:ℝ)*M))^2

theorem lineTrialMomentBound_nonneg {ν M P₀ : ℝ} {k : ℕ} (hν : 0<ν) : 0≤lineTrialMomentBound ν M P₀ k := by
  unfold lineTrialMomentBound
  positivity

theorem integral_partial_lineStreamEnergy_uniform (e : ℕ ≃ LineIndex dfix)
    (m : StreamMultipliers dfix T) (U : Box 3) (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    {V M : ℝ} (hV : 0 ≤ V) (h : ∀ i j, ‖m i j‖^2≤V) (hM : 1≤M) (hVM : 16*V≤M^2)
    (P : Datum 3) {P₀ : ℝ} (_hP₀ : 0≤P₀) (hP : ∀ i, |P.1 i|≤P₀ ∧ |P.2 i|≤P₀)
    (N k : ℕ) (hk : 1≤k) :
    ∫ ω, (partialStreamEnergy (U.responseVariations ν) (U.responseBase ν P)
      (fun b => U.responseCoefficient ν (fun x k l => streamLineCoeffs m x k l (e b)))
      (fun b : Bool => (sgn b:ℝ)) N ω)^k ∂(Measure.infinitePi fun _ : ℕ => fairOrientation) ≤
        (lineTrialMomentBound ν M P₀ k)^k := by
  have hp : ∑ j, P.1 j^2 ≤ 3*P₀^2 := by
    calc
      _ ≤ ∑ _j : Axis,P₀^2 := Finset.sum_le_sum fun j _ => by
        rw [← sq_abs (P.1 j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hP j).1 2
      _ = _ := by simp
  have hq : ∑ j, P.2 j^2 ≤ 3*P₀^2 := by
    calc
      _ ≤ ∑ _j : Axis,P₀^2 := Finset.sum_le_sum fun j _ => by
        rw [← sq_abs (P.2 j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hP j).2 2
      _ = _ := by simp
  have hpa : ∑ j, |P.1 j| ≤ 3*P₀ := by
    calc
      _ ≤ ∑ _j : Axis,P₀ := Finset.sum_le_sum fun j _ => (hP j).1
      _ = _ := by simp
  refine (integral_partial_lineStreamEnergy_le e m U (U.volume_pos_iff.mp hU) hU hν hV h hM hVM P N k hk).trans ?_
  apply pow_le_pow_left₀ (by positivity) _ k
  unfold lineTrialMomentBound
  gcongr

theorem abs_half_add_sub_datum_le (P Q : Datum 3) {P₀ : ℝ}
    (hP : ∀ i, |P.1 i|≤P₀ ∧ |P.2 i|≤P₀) (hQ : ∀ i, |Q.1 i|≤P₀ ∧ |Q.2 i|≤P₀)
    (b : Bool) (i : Axis) :
    |((1/2:ℝ) • (if b then P+Q else P-Q)).1 i|≤P₀ ∧
    |((1/2:ℝ) • (if b then P+Q else P-Q)).2 i|≤P₀ := by
  cases b
  · change |(1/2:ℝ)*(P.1 i-Q.1 i)|≤P₀ ∧ |(1/2:ℝ)*(P.2 i-Q.2 i)|≤P₀
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    constructor <;> linarith [abs_sub (P.1 i) (Q.1 i),abs_sub (P.2 i) (Q.2 i),(hP i).1,(hP i).2,(hQ i).1,(hQ i).2]
  · change |(1/2:ℝ)*(P.1 i+Q.1 i)|≤P₀ ∧ |(1/2:ℝ)*(P.2 i+Q.2 i)|≤P₀
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    constructor <;> linarith [abs_add_le (P.1 i) (Q.1 i),abs_add_le (P.2 i) (Q.2 i),(hP i).1,(hP i).2,(hQ i).1,(hQ i).2]

theorem responseBase_half_add_sub (U : Box 3) (ν : ℝ) (P Q : Datum 3) (b : Bool) :
    U.responseBase ν ((1/2:ℝ) • (if b then P+Q else P-Q)) =
      (1/2:ℝ) • (if b then U.responseBase ν P+U.responseBase ν Q else U.responseBase ν P-U.responseBase ν Q) := by
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true, Box.responseBase] <;>
    simp only [← map_add, ← map_sub, ← map_smul] <;> rfl

end OrientedLines

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]

theorem lineTrialMomentBound_scale (ν M P₀ : ℝ) (k : ℕ) :
    lineTrialMomentBound ν M P₀ k = P₀^2 * lineTrialMomentBound ν M 1 k := by
  unfold lineTrialMomentBound
  ring

noncomputable def datumNormSq (P : Datum 3) : ℝ :=
  (∑ i, P.1 i^2) + ∑ i, P.2 i^2

theorem datumNormSq_nonneg (P : Datum 3) : 0≤datumNormSq P := by
  unfold datumNormSq
  positivity

theorem datum_abs_le_sqrt_normSq (P : Datum 3) (i : Axis) :
    |P.1 i|≤Real.sqrt (datumNormSq P) ∧ |P.2 i|≤Real.sqrt (datumNormSq P) := by
  have h := Real.sq_sqrt (datumNormSq_nonneg P)
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,h,datumNormSq]
    exact (Finset.single_le_sum (f:=fun j=>P.1 j^2) (fun _ _=>sq_nonneg _) (mem_univ i)).trans
      (le_add_of_nonneg_right (by positivity))
  · apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,h,datumNormSq]
    exact (Finset.single_le_sum (f:=fun j=>P.2 j^2) (fun _ _=>sq_nonneg _) (mem_univ i)).trans
      (le_add_of_nonneg_left (by positivity))

theorem lpNorm_partial_lineStreamEnergy_normalized (e : ℕ ≃ LineIndex dfix)
    (m : StreamMultipliers dfix T) (U : Box 3) (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    {V M : ℝ} (hV : 0 ≤ V) (h : ∀ i j, ‖m i j‖^2≤V) (hM : 1≤M) (hVM : 16*V≤M^2)
    (P : Datum 3) (N k : ℕ) (hk : 1≤k) :
    lpNorm (partialStreamEnergy (U.responseVariations ν) (U.responseBase ν P)
      (fun b => U.responseCoefficient ν (fun x k l => streamLineCoeffs m x k l (e b)))
      (fun b : Bool => (sgn b:ℝ)) N) (k:ℝ≥0∞) (Measure.infinitePi fun _ : ℕ => fairOrientation) ≤
        datumNormSq P * lineTrialMomentBound ν M 1 k := by
  let F := partialStreamEnergy (U.responseVariations ν) (U.responseBase ν P)
      (fun b => U.responseCoefficient ν (fun x k l => streamLineCoeffs m x k l (e b)))
      (fun b : Bool => (sgn b:ℝ)) N
  have hmem : MemLp F (k:ℝ≥0∞) (Measure.infinitePi fun _ : ℕ => fairOrientation) :=
    memLp_partialStreamEnergy fairOrientation _ _ _ (fun b c z => U.responseCoefficient_mul_zero ν _ _ z)
      _ continuous_real_sgn N _
  have hb := integral_partial_lineStreamEnergy_uniform e m U hU hν hV h hM hVM P
    (Real.sqrt_nonneg (datumNormSq P)) (datum_abs_le_sqrt_normSq P) N k hk
  rw [lineTrialMomentBound_scale,Real.sq_sqrt (datumNormSq_nonneg P)] at hb
  apply (pow_le_pow_iff_left₀ lpNorm_nonneg (mul_nonneg (datumNormSq_nonneg P)
    (lineTrialMomentBound_nonneg hν)) (by omega : k≠0)).mp
  rw [lpNorm_pow_eq_integral_nonneg (by omega : k≠0) hmem.aestronglyMeasurable]
  · exact hb
  · intro ω
    dsimp [F]
    rw [partialStreamEnergy_eq]
    positivity

theorem lpNorm_sum_partial_lineStreamEnergy_normalized {J : Type*} [Fintype J]
    (e : ℕ ≃ LineIndex dfix) (m : StreamMultipliers dfix T)
    (U : J → Box 3) (hU : ∀ j, 0 < (U j).volume) {ν : ℝ} (hν : 0 < ν)
    {V M : ℝ} (hV : 0 ≤ V) (h : ∀ i j, ‖m i j‖^2≤V) (hM : 1≤M) (hVM : 16*V≤M^2)
    (P : J → Datum 3) (N k : ℕ) (hk : 1≤k) :
    lpNorm (fun ω => ∑ j, partialStreamEnergy ((U j).responseVariations ν) ((U j).responseBase ν (P j))
      (fun b => (U j).responseCoefficient ν (fun x k l => streamLineCoeffs m x k l (e b)))
      (fun b : Bool => (sgn b:ℝ)) N ω) (k:ℝ≥0∞) (Measure.infinitePi fun _ : ℕ => fairOrientation) ≤
        (∑ j, datumNormSq (P j)) * lineTrialMomentBound ν M 1 k := by
  classical
  let F := fun j => partialStreamEnergy ((U j).responseVariations ν) ((U j).responseBase ν (P j))
      (fun b => (U j).responseCoefficient ν (fun x k l => streamLineCoeffs m x k l (e b)))
      (fun b : Bool => (sgn b:ℝ)) N
  have hmem (j : J) : MemLp (F j) (k:ℝ≥0∞) (Measure.infinitePi fun _ : ℕ => fairOrientation) :=
    memLp_partialStreamEnergy fairOrientation _ _ _
      (fun b c z => (U j).responseCoefficient_mul_zero ν _ _ z) _ continuous_real_sgn N _
  have hsum := lpNorm_sum_le (s := (univ : Finset J)) (f := F) (fun j _ => hmem j)
      (by exact_mod_cast hk : (1:ℝ≥0∞) ≤ k)
  have heq : (∑ j, F j) = (fun ω => ∑ j, F j ω) := by
    funext ω
    exact Finset.sum_apply ω _ _
  rw [heq] at hsum
  refine hsum.trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ =>
    lpNorm_partial_lineStreamEnergy_normalized e m (U j) (hU j) hν hV h hM hVM (P j) N k hk

end OrientedLines
