module

public import OrientedLines.Analysis.Profiles
public import OrientedLines.Model.LineStreamResponse
public import OrientedLines.Analysis.BoundedSeriesMoments
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! # Fourier profiles of line fields and their coefficient bounds -/

@[expose] public section
namespace OrientedLines
open MeasureTheory Filter Finset Set Analysis Discrete
open scoped ENNReal NNReal Topology RealInnerProductSpace
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} (i : OrientedAxis dfix)
theorem exists_line_profile_expansion
    (e : Fin 2 ≃ {j : Axis // j≠i.1})
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi)))
    {R : ℝ} (hR : 1≤R)
    (hm : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
      (R⁻¹)^2≤∑ j,‖θ j‖^2 → m θ=0) :
    ∃ g : (ℕ×ℕ×ℕ) → Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi)),
      (∀ a, ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),m θ=0 → g a θ=0) ∧
      (∀ a,‖g a‖≤((1:ℝ)/a.1.factorial/a.2.1.factorial/a.2.2.factorial)*‖m‖) ∧
      (∀ a,‖multiplierLineCoeffs i (g a)‖≤‖g a‖) ∧
      (∀ a b, |multiplierLineCoeffs i (g a) b|≤‖g a‖/R) ∧
      (∀ x : Lattice, (∀ j,|(x j:ℝ)|≤R) →
        HasSum (fun a => (((x (e 0).val:ℝ)/R)^a.1*((x (e 1).val:ℝ)/R)^a.2.1*(0:ℝ)^a.2.2) •
          lineField dfix (multiplierLineCoeffs i (g a)))
          (realPartLp (translateLpC x (multiplierField i m)))) := by
  have hR₀ : 0<R := by linarith
  have hm' : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
      m θ≠0 → ∑ j,‖θ j‖^2≤(R⁻¹)^2 := by
    filter_upwards [hm] with θ hθ hne
    exact le_of_not_ge (fun h => hne (hθ h))
  obtain ⟨g,hg,hgn,hs⟩ := exists_torus_profile_expansion e m hR₀ hm'
  refine ⟨g,hg,hgn,?_,?_,?_⟩
  · intro a
    rw [norm_multiplierLineCoeffs]
    exact (norm_realPartLp_le _).trans (norm_multiplierField_le _)
  · intro a b
    apply abs_lowFreq_multiplierLineCoeffs_le_multiplier_norm i hR (g a) _ b
    filter_upwards [hg a,hm] with θ ha hm hθ
    exact ha (hm hθ)
  · intro x hx
    let c := fun a : ℕ×ℕ×ℕ => ((x (e 0).val:ℝ)/R)^a.1*((x (e 1).val:ℝ)/R)^a.2.1*(0:ℝ)^a.2.2
    have h := hs (transversePart i.1 x) (fun j => hx j)
    let H : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi)) →ₗᵢ[ℂ] lp (fun _ : TorusIndex i.1 => ℂ) 2 :=
      ⟨torusCoeffHom _ _,norm_torusCoeff_eq⟩
    let F := (sliceField i).toContinuousLinearMap.comp H.toContinuousLinearMap
    have hF (v) : F v=multiplierField i v := rfl
    have h' := F.hasSum h
    have h'' := (realPartLp (dfix:=dfix)).hasSum h'
    rw [translateLpC_multiplierField,← hF]
    apply h''.congr_fun
    intro a
    rw [map_smul, hF]
    have hc : ((((transversePart i.1 x (e 0):ℝ)/R:ℝ):ℂ)^a.1 *
        (((transversePart i.1 x (e 1):ℝ)/R:ℝ):ℂ)^a.2.1 * (0:ℂ)^a.2.2) = (c a:ℂ) := by
      simp [c,transversePart]
    rw [hc]
    change c a • lineField dfix (multiplierLineCoeffs i (g a)) = realPartLp (c a • multiplierField i (g a))
    rw [map_smul,lineField_multiplierLineCoeffs]
theorem inner_lineProfile_stream_eq_zero
    (m : StreamMultipliers dfix (2*Real.pi))
    (g : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi)))
    (R : ℝ)
    (hg : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
      (R⁻¹)^2≤∑ j,‖θ j‖^2 → g θ=0)
    (hm : ∀ j k, (torusCoeff (m i j) k).im=0)
    (hs : ∀ j, ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
      ∑ j,‖θ j‖^2<(R⁻¹)^2 → m i j θ=0)
    (x : Site 3) (k l : Axis) :
    ⟪multiplierLineCoeffs i g,streamLineCoeffs m x k l⟫=0 := by
  apply inner_multiplierLineCoeffs_stream_right_real_eq_zero i m g hm
  intro j
  filter_upwards [hg,hs j] with θ hθ hθ'
  rcases le_or_gt ((R⁻¹)^2) (∑ j,‖θ j‖^2) with h|h
  · exact Or.inl (hθ h)
  · exact Or.inr (hθ' h)
end OrientedLines

namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
variable {Ω I : Type*} [MeasurableSpace Ω] [Countable I] {μ : Measure Ω}
theorem exists_profile_tail_majorant {p : ℝ≥0∞} (hp : 1≤p)
    (Z : I→Ω→ℝ) (w : I→ℝ) (hw : ∀ a,0≤w a) (hsw : Summable w)
    (hZ : ∀ a, MemLp (Z a) p μ) (hbound : ∀ a,lpNorm (Z a) p μ≤w a) :
    ∃ G : Lp ℝ p μ,
      (∀ᵐ ω ∂μ, Summable (fun a => |Z a ω|) ∧ G ω=∑' a,|Z a ω|) ∧
      ‖G‖≤∑' a,w a := by
  let : Fact (1≤p) := ⟨hp⟩
  let F := fun a => (hZ a).abs.toLp |Z a|
  have hF (a : I) : ‖F a‖≤w a := by
    dsimp [F]
    rw [Lp.norm_toLp,toReal_eLpNorm ((hZ a).abs.aestronglyMeasurable)]
    rw [lpNorm_abs (hZ a).aestronglyMeasurable]
    exact hbound a
  have hs : Summable (fun a => ‖F a‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hsw
  let G := ∑' a,F a
  have hsum := Lp.hasSum_coeFn_tsum (f:=F) (tsum_enorm_ne_top_iff_summable_norm.mpr hs)
  have hae : ∀ᵐ ω ∂μ, ∀ a, F a ω=|Z a ω| := ae_all_iff.2 fun a => (hZ a).abs.coeFn_toLp
  refine ⟨G,?_, (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hF hsw)⟩
  filter_upwards [hsum,hae] with ω hω he
  have hh : HasSum (fun a => |Z a ω|) (G ω) := hω.congr_fun (fun a => (he a).symm)
  exact ⟨hh.summable,hh.tsum_eq.symm⟩

theorem lpNorm_subgaussian_profile_tail_max_le [IsProbabilityMeasure μ]
    {J : Type*} (s : Finset J) (hs : s.Nonempty)
    (Z : I→Ω→ℝ) (σ : I→ℝ≥0) (hZ : ∀ a,HasSubgaussianMGF (Z a) ((σ a)^2) μ)
    (w : I→ℝ) (hw : ∀ a,0≤w a) (hsw : Summable w)
    (hσ : ∀ a,(σ a:ℝ)≤w a) (b : J→I→ℝ) (hb : ∀ j a,|b j a|≤1)
    (k : ℝ) (hk : 1≤k) :
    let U := fun ω => s.sup' hs (fun j => |∑' a,b j a*Z a ω|)
    MemLp U (ENNReal.ofReal k) μ ∧
      lpNorm U (ENNReal.ofReal k) μ≤Real.exp 2*Real.sqrt (2*k)*(∑' a,w a) := by
  classical
  dsimp only
  let p := ENNReal.ofReal k
  have hp : 1≤p := by exact ENNReal.one_le_ofReal.mpr hk
  have hz (a : I) : MemLp (Z a) p μ := by
    have h := (hZ a).memLp (Real.toNNReal k)
    change MemLp (Z a) (ENNReal.ofReal k) μ
    rw [← ENNReal.ofNNReal_toNNReal]
    exact h
  let C := Real.exp 2*Real.sqrt (2*k)
  have hC : 0≤C := by dsimp [C]; positivity
  have hbd (a : I) : lpNorm (Z a) p μ≤C*w a := by
    have h := lpNorm_subgaussian_real_le (hZ a) hk
    dsimp [p]
    refine h.trans ?_
    rw [NNReal.coe_pow,show 2*(σ a:ℝ)^2*k = (σ a:ℝ)^2*(2*k) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (NNReal.coe_nonneg _)]
    dsimp [C]
    nlinarith only [mul_le_mul_of_nonneg_left (hσ a) (show 0≤Real.exp 2*Real.sqrt (2*k) by positivity)]
  obtain ⟨G,hG,hGn⟩ := exists_profile_tail_majorant hp Z (fun a => C*w a)
    (fun a => mul_nonneg hC (hw a)) (hsw.mul_left C) hz hbd
  let U := fun ω => s.sup' hs (fun j => |∑' a,b j a*Z a ω|)
  have hU (j : J) : AEMeasurable (fun ω => ∑' a,b j a*Z a ω) μ :=
    AEMeasurable.tsum (fun a => aemeasurable_const.mul (hz a).aemeasurable)
  have hm : AEStronglyMeasurable U μ := by
    rw [show U=s.sup' hs (fun j => fun ω => |∑' a,b j a*Z a ω|) from
      funext fun ω => (Finset.sup'_apply hs (fun j ω => |∑' a,b j a*Z a ω|) ω).symm]
    refine Finset.sup'_induction hs _ (p:=fun f => AEStronglyMeasurable f μ) ?_ ?_
    · intro f hf g hg
      exact hf.sup hg
    · intro j hj
      exact (hU j).aestronglyMeasurable.norm
  have hpoint : ∀ᵐ ω ∂μ, ‖U ω‖≤G ω := by
    filter_upwards [hG] with ω hω
    have hpos : 0≤U ω := (abs_nonneg _).trans (Finset.le_sup' (fun j => |∑' a,b j a*Z a ω|) (Classical.choose_spec hs))
    rw [Real.norm_of_nonneg hpos,hω.2]
    apply Finset.sup'_le _ _ _
    intro j _
    have hs' : Summable (fun a => ‖b j a*Z a ω‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb j a)) hω.1
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum (fun a => by rw [Real.norm_eq_abs,abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hb j a)) hω.1)
  let hmem := (Lp.memLp G).mono' hm hpoint
  refine ⟨hmem,?_⟩
  have hnorm : ‖hmem.toLp U‖≤‖G‖ := Lp.norm_le_norm_of_ae_le (by
    filter_upwards [hmem.coeFn_toLp,hpoint] with ω hω he
    rw [hω]; exact he.trans (Real.le_norm_self _))
  rw [Lp.norm_toLp,toReal_eLpNorm hm] at hnorm
  exact hnorm.trans (hGn.trans_eq (tsum_mul_left))
end OrientedLines.Analysis

namespace OrientedLines
open MeasureTheory ProbabilityTheory Finset Analysis
open scoped ENNReal NNReal
variable {dfix : ℕ}
theorem lpNorm_line_profile_tail_max_le {I J : Type*} [Countable I]
    (s : Finset J) (hs : s.Nonempty)
    (a : I→lp (fun _ : LineIndex dfix => ℝ) 2)
    (w : I→ℝ) (hw : ∀ i,0≤w i) (hsw : Summable w)
    (ha : ∀ i,‖a i‖≤w i) (b : J→I→ℝ) (hb : ∀ j i,|b j i|≤1)
    (k : ℝ) (hk : 1≤k) :
    let U := fun (ω : Environment dfix) => s.sup' hs (fun j => |∑' i,b j i*lineField dfix (a i) ω|)
    MemLp U (ENNReal.ofReal k) (environmentLaw dfix) ∧
      lpNorm U (ENNReal.ofReal k) (environmentLaw dfix)≤Real.exp 2*Real.sqrt (2*k)*(∑' i,w i) :=
  lpNorm_subgaussian_profile_tail_max_le s hs (fun i ω => lineField dfix (a i) ω)
    (fun i => ‖a i‖₊) (fun i => hasSubgaussianMGF_lineField (a i)) w hw hsw ha b hb k hk

theorem lpNorm_line_factorial_profile_tail_max_le {J : Type*}
    (s : Finset J) (hs : s.Nonempty) (A : ℕ)
    (a : (ℕ×ℕ×ℕ)→lp (fun _ : LineIndex dfix => ℝ) 2)
    (D : ℝ) (hD : 0≤D)
    (ha : ∀ i,‖a i‖≤D*((1:ℝ)/i.1.factorial/i.2.1.factorial/i.2.2.factorial))
    (b : J→(ℕ×ℕ×ℕ)→ℝ) (hb : ∀ j i,|b j i|≤1) (k : ℝ) (hk : 1≤k) :
    let T := Subtype (fun i : ℕ × ℕ × ℕ => A < i.1 + i.2.1 + i.2.2)
    let U := fun (ω : Environment dfix) => s.sup' hs
      (fun j => |∑' i : T,b j i.val*lineField dfix (a i.val) ω|)
    MemLp U (ENNReal.ofReal k) (environmentLaw dfix) ∧
      lpNorm U (ENNReal.ofReal k) (environmentLaw dfix)≤Real.exp 2*Real.sqrt (2*k)*D*
        (∑' i : T,((1:ℝ)/i.val.1.factorial/i.val.2.1.factorial/i.val.2.2.factorial)) := by
  dsimp only
  let T := Subtype (fun i : ℕ × ℕ × ℕ => A < i.1 + i.2.1 + i.2.2)
  let f := fun i : ℕ×ℕ×ℕ => (1:ℝ)/i.1.factorial/i.2.1.factorial/i.2.2.factorial
  have hf : Summable f := hasSum_profile_factorial.summable
  have hft : Summable (fun i : T => f i.val) := hf.subtype _
  have h := lpNorm_line_profile_tail_max_le s hs (fun i : T => a i.val) (fun i => D*f i.val)
    (fun i => mul_nonneg hD (by dsimp [f]; positivity)) (hft.mul_left D)
    (fun i => ha i.val) (fun j i => b j i.val) (fun j i => hb j i.val) k hk
  refine ⟨h.1,?_⟩
  convert h.2 using 1
  rw [tsum_mul_left]
  ring
end OrientedLines

namespace OrientedLines.Analysis
open MeasureTheory Filter
open scoped ENNReal NNReal
variable {I Ω : Type*} [Countable I] [MeasurableSpace Ω] {μ : Measure Ω}
theorem lpNorm_profile_sum_le {p : ℝ≥0∞} (hp : 1≤p)
    (Z : I→Ω→ℝ) (w : I→ℝ) (hw : ∀ i,0≤w i) (hsw : Summable w)
    (hZ : ∀ i,MemLp (Z i) p μ) (hbound : ∀ i,lpNorm (Z i) p μ≤w i) :
    MemLp (fun ω => ∑' i,Z i ω) p μ ∧
      lpNorm (fun ω => ∑' i,Z i ω) p μ≤∑' i,w i := by
  let : Fact (1≤p) := ⟨hp⟩
  obtain ⟨G,hG,hGn⟩ := exists_profile_tail_majorant hp Z w hw hsw hZ hbound
  let U := fun ω => ∑' i,Z i ω
  have hm : AEStronglyMeasurable U μ := (AEMeasurable.tsum (fun i => (hZ i).aemeasurable)).aestronglyMeasurable
  have hpoint : ∀ᵐ ω ∂μ, ‖U ω‖≤G ω := by
    filter_upwards [hG] with ω hω
    rw [hω.2]
    exact norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hω.1)
  let hmem := (Lp.memLp G).mono' hm hpoint
  refine ⟨hmem,?_⟩
  have hnorm : ‖hmem.toLp U‖≤‖G‖ := Lp.norm_le_norm_of_ae_le (by
    filter_upwards [hmem.coeFn_toLp,hpoint] with ω hω he
    rw [hω]; exact he.trans (Real.le_norm_self _))
  rw [Lp.norm_toLp,toReal_eLpNorm hm] at hnorm
  exact hnorm.trans hGn
end OrientedLines.Analysis

namespace OrientedLines.Analysis
open Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000 in
theorem hasSum_profile_factorial_products (r : ℕ) :
    HasSum (fun a : Fin r→ℕ×ℕ×ℕ =>
      ∏ j, ((1:ℝ)/(a j).1.factorial/(a j).2.1.factorial/(a j).2.2.factorial)) (Real.exp (3*r)) := by
  let f := fun a : ℕ×ℕ×ℕ => (1:ℝ)/a.1.factorial/a.2.1.factorial/a.2.2.factorial
  have hf (a) : 0≤f a := by dsimp [f]; positivity
  have hfs : HasSum f (Real.exp 3) := hasSum_profile_factorial
  have hfn : Summable (fun a => ‖f a‖) := hfs.summable.congr (fun a => (Real.norm_of_nonneg (hf a)).symm)
  change HasSum (fun a : Fin r→ℕ×ℕ×ℕ => ∏ j,f (a j)) (Real.exp (3*r))
  induction r with
  | zero => simp
  | succ r ih =>
    let e := Fin.consEquiv (fun _ : Fin (r+1) => ℕ×ℕ×ℕ)
    have hprod (a : Fin r→ℕ×ℕ×ℕ) : 0≤∏ j,f (a j) := prod_nonneg fun j _ => hf (a j)
    have hn : Summable (fun a : Fin r→ℕ×ℕ×ℕ => ‖∏ j,f (a j)‖) :=
      ih.summable.congr (fun a => (Real.norm_of_nonneg (hprod a)).symm)
    have h := hfs.mul ih (summable_mul_of_summable_norm hfn hn)
    rw [← Real.exp_add,show (3:ℝ)+3*r=3*(r+1) by ring] at h
    have he : HasSum (fun a : (ℕ×ℕ×ℕ) × (Fin r→ℕ×ℕ×ℕ) => ∏ j,f (e a j)) (Real.exp (3*(r+1))) := by
      apply h.congr_fun
      intro a
      rw [Fin.prod_univ_succ]
      rfl
    rw [Nat.cast_succ]
    exact (Equiv.hasSum_iff e).mp he
end OrientedLines.Analysis

namespace OrientedLines.Analysis
open Finset MeasureTheory Filter
open scoped ENNReal NNReal Topology

set_option maxHeartbeats 2000000 in
theorem hasSum_profile_products {I : Type*} (r : ℕ)
    (f : Fin r → I → ℝ) (v : Fin r → ℝ)
    (hf : ∀ j, HasSum (f j) (v j)) (hn : ∀ j, Summable (fun a => ‖f j a‖)) :
    HasSum (fun a : Fin r → I => ∏ j, f j (a j)) (∏ j, v j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let e := Fin.consEquiv (fun _ : Fin (r+1) => I)
    have htail := ih (fun j => f j.succ) (fun j => v j.succ)
      (fun j => hf j.succ) (fun j => hn j.succ)
    have hnorm : Summable (fun a : Fin r → I => ‖∏ j, f j.succ (a j)‖) := by
      simp only [norm_prod]
      exact (ih (fun j a => ‖f j.succ a‖) (fun j => ∑' a, ‖f j.succ a‖)
        (fun j => (hn j.succ).hasSum)
        (fun j => by simpa only [norm_norm] using hn j.succ)).summable
    have h := (hf 0).mul htail (summable_mul_of_summable_norm (hn 0) hnorm)
    rw [← Fin.prod_univ_succ] at h
    have he : HasSum (fun a : I × (Fin r → I) => ∏ j, f j (e a j)) (∏ j, v j) := by
      apply h.congr_fun
      intro a
      rw [Fin.prod_univ_succ]
      rfl
    exact (Equiv.hasSum_iff e).mp he

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem lpNorm_profile_product_sum_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    (r : ℕ) (D ε : ℝ) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (Z : (Fin r → ℕ × ℕ × ℕ) → Ω → ℝ)
    (hZ : ∀ a, MemLp (Z a) p μ)
    (hbound : ∀ a, lpNorm (Z a) p μ ≤
      D^r * ε * ∏ j, ((1:ℝ)/(a j).1.factorial/(a j).2.1.factorial/(a j).2.2.factorial)) :
    MemLp (fun ω => ∑' a, Z a ω) p μ ∧
      lpNorm (fun ω => ∑' a, Z a ω) p μ ≤ D^r * ε * Real.exp (3*r) := by
  have hs := (hasSum_profile_factorial_products r).mul_left (D^r * ε)
  obtain ⟨hm, hb⟩ := lpNorm_profile_sum_le hp Z _ (fun a => by
    apply mul_nonneg (mul_nonneg (pow_nonneg hD _) hε)
    exact prod_nonneg (fun j _ => by positivity)) hs.summable hZ hbound
  exact ⟨hm, hb.trans_eq hs.tsum_eq⟩

theorem lpNorm_profile_product_sum_inverse_power_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    (r b N : ℕ) (S D : ℝ) (hS : 1 ≤ S) (hD : 0 ≤ D) (hDS : D ≤ S^b)
    (hExp : Real.exp (3*r) ≤ S)
    (Z : (Fin r → ℕ × ℕ × ℕ) → Ω → ℝ)
    (hZ : ∀ a, MemLp (Z a) p μ)
    (hbound : ∀ a, lpNorm (Z a) p μ ≤
      D^r * (1/S^(N+b*r+1)) * ∏ j, ((1:ℝ)/(a j).1.factorial/(a j).2.1.factorial/(a j).2.2.factorial)) :
    MemLp (fun ω => ∑' a, Z a ω) p μ ∧
      lpNorm (fun ω => ∑' a, Z a ω) p μ ≤ 1/S^N := by
  have hSp : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hε : 0 ≤ 1/S^(N+b*r+1) := by positivity
  obtain ⟨hm, hb⟩ := lpNorm_profile_product_sum_le hp r D _ hD hε Z hZ hbound
  refine ⟨hm, hb.trans ?_⟩
  calc
    _ ≤ (S^b)^r * (1/S^(N+b*r+1)) * S :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD hDS r) hε)
        hExp (by positivity) (by positivity)
    _ = 1/S^N := by
      rw [← pow_mul, pow_add, pow_succ]
      field_simp
      rw [pow_add, mul_comm]
end OrientedLines.Analysis

namespace OrientedLines.Analysis
open Finset MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem ae_hasSum_weighted_profile_products {I J : Type*} [Countable I] [Fintype J]
    (r : ℕ) (F : J → Fin r → I → Lp ℝ 2 μ) (v : J → Fin r → Lp ℝ 2 μ)
    (hF : ∀ j k, HasSum (F j k) (v j k))
    (hn : ∀ j k, Summable (fun a => ‖F j k a‖))
    (X : J → Ω → ℝ) :
    ∀ᵐ ω ∂μ, HasSum (fun a : Fin r → I =>
      ∑ j, X j ω * ∏ k, F j k (a k) ω) (∑ j, X j ω * ∏ k, v j k ω) := by
  have hAE : ∀ᵐ ω ∂μ, ∀ j k, HasSum (fun a => F j k a ω) (v j k ω) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun k => ?_
    have h := Lp.hasSum_coeFn_tsum (f := F j k)
      (tsum_enorm_ne_top_iff_summable_norm.mpr (hn j k))
    rw [(hF j k).tsum_eq] at h
    exact h
  filter_upwards [hAE] with ω hω
  have hs (j : J) : HasSum (fun a : Fin r → I => X j ω * ∏ k, F j k (a k) ω)
      (X j ω * ∏ k, v j k ω) :=
    (hasSum_profile_products r (fun k a => F j k a ω) (fun k => v j k ω)
      (hω j) (fun k => by simpa only [Real.norm_eq_abs] using (hω j k).summable.abs)).mul_left _
  exact hasSum_sum (fun j _ => hs j)

theorem lpNorm_weighted_profile_products_inverse_power_le {J : Type*} [Fintype J]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (r b N : ℕ)
    (S D : ℝ) (hS : 1 ≤ S) (hD : 0 ≤ D) (hDS : D ≤ S^b) (hExp : Real.exp (3*r) ≤ S)
    (F : J → Fin r → (ℕ × ℕ × ℕ) → Lp ℝ 2 μ) (v : J → Fin r → Lp ℝ 2 μ)
    (hF : ∀ j k, HasSum (F j k) (v j k))
    (hn : ∀ j k, Summable (fun a => ‖F j k a‖))
    (X : J → Ω → ℝ)
    (hZ : ∀ a : Fin r → ℕ × ℕ × ℕ,
      MemLp (fun ω => ∑ j, X j ω * ∏ k, F j k (a k) ω) p μ)
    (hbound : ∀ a : Fin r → ℕ × ℕ × ℕ,
      lpNorm (fun ω => ∑ j, X j ω * ∏ k, F j k (a k) ω) p μ ≤
        D^r * (1/S^(N+b*r+1)) * ∏ k,
          ((1:ℝ)/(a k).1.factorial/(a k).2.1.factorial/(a k).2.2.factorial)) :
    MemLp (fun ω => ∑ j, X j ω * ∏ k, v j k ω) p μ ∧
      lpNorm (fun ω => ∑ j, X j ω * ∏ k, v j k ω) p μ ≤ 1/S^N := by
  let Z := fun (a : Fin r → ℕ × ℕ × ℕ) ω => ∑ j, X j ω * ∏ k, F j k (a k) ω
  obtain ⟨hm,hbd⟩ := lpNorm_profile_product_sum_inverse_power_le hp r b N S D hS hD hDS hExp Z hZ hbound
  have hae : (fun ω => ∑' a, Z a ω) =ᵐ[μ] fun ω => ∑ j, X j ω * ∏ k, v j k ω := by
    filter_upwards [ae_hasSum_weighted_profile_products r F v hF hn X] with ω hω
    exact hω.tsum_eq
  have hm' := (memLp_congr_ae hae).mp hm
  refine ⟨hm',?_⟩
  rw [← toReal_eLpNorm hm'.aestronglyMeasurable, ← eLpNorm_congr_ae hae, toReal_eLpNorm hm.aestronglyMeasurable]
  exact hbd
end OrientedLines.Analysis
