module

public import OrientedLines.Model.MultiplierSquareMixing
public import OrientedLines.Model.TransverseSceneryAverages
public import OrientedLines.Model.JumpChainKernel
import OrientedLines.Model.EnvironmentChain
public import OrientedLines.Model.SkeletonRewards

/-!
# Averaging the centered squared corrector gradients

The spatial majorant is used along the original jump skeleton, including the
backward translated gradients. No truncation of the line variables is needed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set OrientedLines.Analysis
open scoped ENNReal NNReal
namespace OrientedLines

private local instance holder_four_two_gradient : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩

theorem memLp_square (g : EnvL2 1) (hg : MemLp g 4 (environmentLaw 1)) :
    MemLp (fun ω => g ω ^ 2) 2 (environmentLaw 1) := by
  have h : (fun ω => g ω ^ 2) = (g : Environment 1 → ℝ) * g := by
    funext ω
    rw [pow_two, Pi.mul_apply]
  rw [h]
  exact hg.mul hg

/-- The centered square of an (L^4) observable, in (L^2). -/
noncomputable def centeredSquareLp (g : EnvL2 1)
    (hg : MemLp g 4 (environmentLaw 1)) : EnvL2 1 :=
  ((memLp_square g hg).sub (memLp_const (∫ ω, g ω ^ 2 ∂environmentLaw 1))).toLp _

private theorem ae_centeredSquareLp (g : EnvL2 1) (hg : MemLp g 4 (environmentLaw 1)) :
    centeredSquareLp g hg =ᵐ[environmentLaw 1]
      fun ω => g ω ^ 2 - ∫ η, g η ^ 2 ∂environmentLaw 1 :=
  (show MemLp (fun ω => g ω ^ 2 - ∫ η, g η ^ 2 ∂environmentLaw 1) 2 (environmentLaw 1)
    from (memLp_square g hg).sub (memLp_const _)).coeFn_toLp

private theorem integral_trans_Lp_square (g : EnvL2 1) (x : Lattice) :
    (∫ ω, (transLp x g) ω ^ 2 ∂environmentLaw 1) = ∫ ω, g ω ^ 2 ∂environmentLaw 1 := by
  have hx := measurePreserving_translate (dfix := 1) x
  have hgm : AEStronglyMeasurable (fun ω => g ω ^ 2) (environmentLaw 1) :=
    ((Lp.aestronglyMeasurable g).aemeasurable.pow_const 2).aestronglyMeasurable
  have he : (fun ω => (transLp x g) ω ^ 2) =ᵐ[environmentLaw 1]
      fun ω => g (translate x ω) ^ 2 :=
    (coeFn_transLp x g).mono fun _ h => congrArg (fun r : ℝ => r ^ 2) h
  rw [integral_congr_ae he]
  have h := integral_map (μ := environmentLaw 1) (φ := translate x) (f := fun ω : Environment 1 => g ω ^ 2) hx.measurable.aemeasurable
    (hx.map_eq.symm ▸ hgm)
  rw [hx.map_eq] at h
  exact h.symm

private theorem inner_transLp_centeredSquare (g : EnvL2 1) (hg : MemLp g 4 (environmentLaw 1))
    (x : Lattice) :
    inner ℝ (transLp x (centeredSquareLp g hg)) (centeredSquareLp g hg) =
      cov[fun ω => (transLp x g) ω ^ 2, fun ω => g ω ^ 2; environmentLaw 1] := by
  rw [covariance, integral_trans_Lp_square, L2.inner_def]
  apply integral_congr_ae
  let f := centeredSquareLp g hg
  have hx := (measurePreserving_translate (dfix := 1) x).quasiMeasurePreserving
  filter_upwards [coeFn_transLp x f, coeFn_transLp x g, ae_centeredSquareLp g hg,
    hx.ae (ae_centeredSquareLp g hg)] with ω h₁ h₂ h₃ h₄
  change inner ℝ ((transLp x f) ω) (f ω) = _
  rw [h₁, h₂]
  rw [h₃, h₄]
  simp [mul_comm]

private theorem norm_centeredSquareLp_sq_le (g : EnvL2 1) (hg : MemLp g 4 (environmentLaw 1)) :
    ‖centeredSquareLp g hg‖ ^ 2 ≤ ∫ ω, g ω ^ 4 ∂environmentLaw 1 := by
  have hcov :
      ‖centeredSquareLp g hg‖ ^ 2 = cov[fun ω => g ω ^ 2, fun ω => g ω ^ 2; environmentLaw 1] := by
    have h := inner_transLp_centeredSquare g hg 0
    simpa only [transLp_zero, real_inner_self_eq_norm_sq] using h
  rw [hcov]
  have hsq := memLp_square g hg
  rw [covariance_eq_sub hsq hsq]
  simp only [Pi.mul_apply, ← pow_add, show (2 : ℕ) + 2 = 4 by decide]
  nlinarith only [sq_nonneg (∫ ω, g ω ^ 2 ∂environmentLaw 1)]

private theorem inner_transLp_shift (f : EnvL2 1) (x y : Lattice) :
    inner ℝ (transLp x (transLp y f)) (transLp y f) = inner ℝ (transLp x f) f := by
  rw [transLp_transLp, add_comm y x, ← transLp_transLp, LinearIsometry.inner_map_map]

private theorem map_annealedSkeletonLaw_marks (z : Lattice) :
    (annealedSkeletonLaw 1 z).map (Prod.map id (fun C : Skeleton => fun k => transverseMark (C k))) =
      (environmentLaw 1).prod markLaw := by
  let F := fun C : Skeleton => fun k => transverseMark (C k)
  have hF : Measurable F := measurable_pi_lambda _ fun k =>
    (measurable_of_countable transverseMark).comp (measurable_pi_apply k)
  rw [annealedSkeletonLaw, ← Measure.compProd_map hF]
  have hκ : (skeletonKernel 1 z).map F = Kernel.const (Environment 1) markLaw := by
    ext ω S hS
    rw [Kernel.map_apply _ hF, skeletonKernel_apply, Kernel.const_apply]
    exact congrArg (fun μ : Measure (ℕ → TransverseMark) => μ S)
      (map_skeletonLaw_transverseMark ω z)
  rw [hκ, Measure.compProd_const]

private theorem transversePart_walkState (C : Skeleton) (n : ℕ) :
    transversePart 0 (walkState 0 C n) = markPlaneState (fun k => transverseMark (C k)) n := by
  funext j
  simp only [transversePart, walkState, Pi.add_apply, Pi.zero_apply, zero_add,
    markPlaneState, Finset.sum_apply, transverseMarkJump_apply_of_ne _ _ j.2]

private theorem ae_eq_skeletonScenery_when_plane (f : EnvL2 1)
    (hf : ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice,
      f (translate x ω) = f (translate (liftMarkPlane (transversePart 0 x)) ω)) (n : ℕ) :
    (fun p : Environment 1 × Skeleton => f (translate (walkState 0 p.2 n) p.1)) =ᵐ[
      annealedSkeletonLaw 1 0] fun p => markScenery f n (p.1, fun k => transverseMark (p.2 k)) := by
  have hmap : (annealedSkeletonLaw 1 0).map Prod.fst = environmentLaw 1 := fst_annealedSkeletonLaw 0
  have hmp : MeasurePreserving Prod.fst (annealedSkeletonLaw 1 0) (environmentLaw 1) :=
    ⟨measurable_fst, hmap⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae hf] with p hp
  rw [hp (walkState 0 p.2 n), transversePart_walkState]
  rfl

theorem integral_skeletonScenery_block_pow_eq (f : EnvL2 1)
    (hf : ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice,
      f (translate x ω) = f (translate (liftMarkPlane (transversePart 0 x)) ω)) (a n d : ℕ) :
    (∫ p : Environment 1 × Skeleton,
      (∑ k ∈ Finset.range n, f (translate (walkState 0 p.2 (a+k)) p.1)) ^ d
        ∂annealedSkeletonLaw 1 0) =
      ∫ p, (∑ k ∈ Finset.range n, markScenery f (a+k) p) ^ d ∂(environmentLaw 1).prod markLaw := by
  let G : Environment 1 × Skeleton → Environment 1 × (ℕ → TransverseMark) :=
    Prod.map id fun C => fun k => transverseMark (C k)
  have hG : Measurable G := measurable_id.prodMap (measurable_pi_lambda _ fun k =>
    (measurable_of_countable transverseMark).comp (measurable_pi_apply k))
  have hmap : (annealedSkeletonLaw 1 0).map G = (environmentLaw 1).prod markLaw :=
    map_annealedSkeletonLaw_marks 0
  let A (q : Environment 1 × (ℕ → TransverseMark)) := (∑ k ∈ Finset.range n, markScenery f (a+k) q) ^ d
  have hm : AEStronglyMeasurable A ((environmentLaw 1).prod markLaw) := by
    have ha : AEStronglyMeasurable (fun q => ∑ k ∈ Finset.range n, markScenery f (a+k) q)
        ((environmentLaw 1).prod markLaw) :=
      Finset.aestronglyMeasurable_fun_sum _ fun k _ => (memLp_markScenery f (a+k)).aestronglyMeasurable
    exact (ha.aemeasurable.pow_const d).aestronglyMeasurable
  have heq : (fun p : Environment 1 × Skeleton =>
    (∑ k ∈ Finset.range n, f (translate (walkState 0 p.2 (a+k)) p.1)) ^ d) =ᵐ[annealedSkeletonLaw 1 0]
      fun p => A (G p) := by
    filter_upwards [ae_all_iff.2 (ae_eq_skeletonScenery_when_plane f hf)] with p hp
    dsimp only [A, G, Prod.map_apply, id_eq]
    simp_rw [hp]
    rfl
  rw [integral_congr_ae heq, ← integral_map hG.aemeasurable (hmap.symm ▸ hm), hmap]

theorem integral_skeletonScenery_sum_pow_eq (f : EnvL2 1)
    (hf : ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice,
      f (translate x ω) = f (translate (liftMarkPlane (transversePart 0 x)) ω)) (n d : ℕ) :
    (∫ p : Environment 1 × Skeleton,
      (∑ k ∈ Finset.range n, f (translate (walkState 0 p.2 k) p.1)) ^ d
        ∂annealedSkeletonLaw 1 0) =
      ∫ p, (∑ k ∈ Finset.range n, markScenery f k p) ^ d ∂(environmentLaw 1).prod markLaw := by
  simpa only [zero_add] using integral_skeletonScenery_block_pow_eq f hf 0 n d

theorem integral_skeletonScenery_sum_sq_eq (f : EnvL2 1)
    (hf : ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice,
      f (translate x ω) = f (translate (liftMarkPlane (transversePart 0 x)) ω)) (n : ℕ) :
    (∫ p : Environment 1 × Skeleton,
      (∑ k ∈ Finset.range n, f (translate (walkState 0 p.2 k) p.1)) ^ 2
        ∂annealedSkeletonLaw 1 0) =
      ∫ p, (∑ k ∈ Finset.range n, markScenery f k p) ^ 2 ∂(environmentLaw 1).prod markLaw :=
  integral_skeletonScenery_sum_pow_eq f hf n 2

theorem memLp_skeletonScenery_block_of_memLp (f : EnvL2 1) {r : ℝ≥0∞}
    (hfLp : MemLp (f : Environment 1 → ℝ) r (environmentLaw 1))
    (hf : ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice,
      f (translate x ω) = f (translate (liftMarkPlane (transversePart 0 x)) ω)) (a n : ℕ) :
    MemLp (fun p : Environment 1 × Skeleton =>
      ∑ k ∈ Finset.range n, f (translate (walkState 0 p.2 (a+k)) p.1)) r
      (annealedSkeletonLaw 1 0) := by
  let G : Environment 1 × Skeleton → Environment 1 × (ℕ → TransverseMark) :=
    Prod.map id fun C => fun k => transverseMark (C k)
  have hG : Measurable G := measurable_id.prodMap (measurable_pi_lambda _ fun k =>
    (measurable_of_countable transverseMark).comp (measurable_pi_apply k))
  have hmap : (annealedSkeletonLaw 1 0).map G = (environmentLaw 1).prod markLaw :=
    map_annealedSkeletonLaw_marks 0
  let A (q : Environment 1 × (ℕ → TransverseMark)) := ∑ k ∈ Finset.range n, markScenery f (a+k) q
  have hA : MemLp A r ((environmentLaw 1).prod markLaw) :=
    memLp_finsetSum _ fun k _ => memLp_markScenery_of_memLp f hfLp (a+k)
  have h : MemLp (A ∘ G) r (annealedSkeletonLaw 1 0) :=
    hA.comp_measurePreserving ⟨hG, hmap⟩
  apply (memLp_congr_ae ?_).mp h
  filter_upwards [ae_all_iff.2 (ae_eq_skeletonScenery_when_plane f hf)] with p hp
  dsimp only [A, G, Function.comp_apply]
  simp_rw [hp]
  rfl

theorem memLp_skeletonScenery_sum (f : EnvL2 1)
    (hf : ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice,
      f (translate x ω) = f (translate (liftMarkPlane (transversePart 0 x)) ω)) (n : ℕ) :
    MemLp (fun p : Environment 1 × Skeleton =>
      ∑ k ∈ Finset.range n, f (translate (walkState 0 p.2 k) p.1)) 2
      (annealedSkeletonLaw 1 0) :=
  by simpa only [zero_add] using memLp_skeletonScenery_block_of_memLp f (Lp.memLp f) hf 0 n

theorem ae_multiplier_plane {P : ℝ} [Fact (0 < P)] (i : OrientedAxis 1)
    (hi : i.1 = 0) (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} P)) :
    let g := realPartLp (multiplierField i m)
    ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice,
      g (translate x ω) = g (translate (liftMarkPlane (transversePart 0 x)) ω) := by
  let g := realPartLp (multiplierField i m)
  apply ae_all_iff.2
  intro x
  let y := liftMarkPlane (transversePart 0 x)
  have hy : transversePart i.1 y = transversePart i.1 x := by
    rw [hi]
    exact transversePart_liftMarkPlane _
  have h : transLp x g = transLp y g := by
    rw [← realPartLp_translate, ← realPartLp_translate, translateLpC_multiplierField,
      translateLpC_multiplierField, hy]
  filter_upwards [coeFn_transLp x g, coeFn_transLp y g] with ω h₁ h₂
  exact h₁.symm.trans ((congrArg (fun u : EnvL2 1 => (u : Environment 1 → ℝ) ω) h).trans h₂)

private theorem ae_centeredSquare_plane (g : EnvL2 1) (hg : MemLp g 4 (environmentLaw 1))
    (hx : ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice,
      g (translate x ω) = g (translate (liftMarkPlane (transversePart 0 x)) ω)) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice,
      centeredSquareLp g hg (translate x ω) =
        centeredSquareLp g hg (translate (liftMarkPlane (transversePart 0 x)) ω) := by
  apply ae_all_iff.2
  intro x
  let y := liftMarkPlane (transversePart 0 x)
  filter_upwards [hx,
    (measurePreserving_translate (dfix := 1) x).quasiMeasurePreserving.ae (ae_centeredSquareLp g hg),
    (measurePreserving_translate (dfix := 1) y).quasiMeasurePreserving.ae (ae_centeredSquareLp g hg)]
    with ω h h₁ h₂
  change centeredSquareLp g hg (translate x ω) = centeredSquareLp g hg (translate y ω)
  rw [h₁, h₂, h x]

private theorem ae_shifted_plane (f : EnvL2 1) (y : Lattice)
    (hf : ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice,
      f (translate x ω) = f (translate (liftMarkPlane (transversePart 0 x)) ω)) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice,
      (transLp y f) (translate x ω) =
        (transLp y f) (translate (liftMarkPlane (transversePart 0 x)) ω) := by
  apply ae_all_iff.2
  intro x
  let z := liftMarkPlane (transversePart 0 x)
  filter_upwards [hf,
    (measurePreserving_translate (dfix := 1) x).quasiMeasurePreserving.ae (coeFn_transLp y f),
    (measurePreserving_translate (dfix := 1) z).quasiMeasurePreserving.ae (coeFn_transLp y f)]
    with ω h h₁ h₂
  change (transLp y f) (translate x ω) = (transLp y f) (translate z ω)
  have hT : transversePart 0 (y + x) = transversePart 0 (y + z) := by
    funext j
    change y j.1 + x j.1 = y j.1 + z j.1
    exact congrArg (fun u : ℤ => y j.1 + u) (congrFun (transversePart_liftMarkPlane (transversePart 0 x)) j).symm
  rw [h₁, h₂, translate_translate, translate_translate, h (y + x), h (y + z), hT]

private theorem ae_shifted_centeredSquare_at_all_sites (g : EnvL2 1)
    (hg : MemLp g 4 (environmentLaw 1)) (y : Lattice) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice,
      (transLp y (centeredSquareLp g hg)) (translate x ω) =
        g (translate (x + y) ω) ^ 2 - ∫ η, g η ^ 2 ∂environmentLaw 1 := by
  apply ae_all_iff.2
  intro x
  have h₁ := (measurePreserving_translate (dfix := 1) x).quasiMeasurePreserving.ae
    (coeFn_transLp y (centeredSquareLp g hg))
  have h₂ := (measurePreserving_translate (dfix := 1) (x + y)).quasiMeasurePreserving.ae
    (ae_centeredSquareLp g hg)
  filter_upwards [h₁, h₂] with ω h₁ h₂
  change (transLp y (centeredSquareLp g hg)) (translate x ω) =
    centeredSquareLp g hg (translate y (translate x ω)) at h₁
  rw [h₁, translate_translate, add_comm y x]
  exact h₂

local instance centeredGradientPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem gradient_multiplier_eq {P : ℝ} [Fact (0 < P)] (i : OrientedAxis 1)
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) P)
    (j : {j : Axis // j ≠ i.1}) :
    fieldGrad j.1 (fourierCorrector i K) = multiplierField i ((-2 : ℂ) • cutLp K j) := by
  have h₁ := fieldGrad_fourierCorrector (i := i) K j.2
  have h₂ := multiplierField_smul (i := i) (-2 : ℂ) (cutLp K j)
  exact h₁.trans h₂.symm

/-- A quantitative second-moment bound for each centered squared gradient
in the predictable axial bracket on the actual jump skeleton. The shift
`y` includes the backward translates in the bracket. -/
theorem cutoffGradient_annealed_skeleton_sum_sq_le (j : {j : Axis // j ≠ 0})
    {R : ℝ} (hR : 1 ≤ R) (y : Lattice) (N : ℕ) (hN : 0 < N) :
    let i : OrientedAxis 1 := ⟨0, by decide⟩
    let K := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ 0} => by norm_num :
        ∀ _ : {j : Axis // j ≠ 0}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le hR))
    let u := realFourierCorrector i K
    let g := transLp (unitVec j.1) u - u
    MemLp (fun p : Environment 1 × (ℕ → Choice) => ∑ k ∈ Finset.range N,
        (g (translate (walkState 0 p.2 k + y) p.1) ^ 2 -
          ∫ ω, g ω ^ 2 ∂environmentLaw 1)) 2 (annealedSkeletonLaw 1 0) ∧
    (∫ p : Environment 1 × (ℕ → Choice),
      (∑ k ∈ Finset.range N,
        (g (translate (walkState 0 p.2 k + y) p.1) ^ 2 -
          ∫ ω, g ω ^ 2 ∂environmentLaw 1)) ^ 2 ∂annealedSkeletonLaw 1 0) ≤
        N * (∫ ω, g ω ^ 4 ∂environmentLaw 1) +
          4 * N * (3 * Real.pi / 8 + 1) * (1 + Real.log N) *
            (Real.pi * R) ^ 2 * ‖g‖ ^ 2 := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : {j : Axis // j ≠ 0} => by norm_num :
      ∀ _ : {j : Axis // j ≠ 0}, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  let u := realFourierCorrector i K
  let g := transLp (unitVec j.1) u - u
  let m := (-2 : ℂ) • cutLp K j
  have hF : fieldGrad j.1 (fourierCorrector i K) = multiplierField i m :=
    gradient_multiplier_eq i K j
  have hg : g = realPartLp (multiplierField i m) := by
    calc
      g = realPartLp (fieldGrad j.1 (fourierCorrector i K)) :=
        (realPartLp_fieldGrad j.1 (fourierCorrector i K)).symm
      _ = _ := congrArg (realPartLp (dfix := 1)) hF
  have hg4 : MemLp g 4 (environmentLaw 1) := by
    rw [hg]
    exact (hasSubgaussianMGF_realPartLp_multiplierField (i := i) m).memLp 4
  let f := centeredSquareLp g hg4
  let fy := transLp y f
  have hP : ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice,
      fy (translate x ω) = fy (translate (liftMarkPlane (transversePart 0 x)) ω) := by
    apply ae_shifted_plane f y
    apply ae_centeredSquare_plane g hg4
    rw [hg]
    exact ae_multiplier_plane i rfl m
  let H (x : TorusIndex 0) := 2 * inner ℝ (transLp (liftMarkPlane x) g) g ^ 2
  have hProf := cutoffGradient_squareCovariance_profile i j hR
  have hS : Summable H := hProf.1
  have hB : (∑' x, H x) ≤ 2 * (Real.pi * R) ^ 2 * ‖g‖ ^ 2 := hProf.2.1
  have hH (x : TorusIndex 0) : inner ℝ (transLp (liftMarkPlane x) fy) fy ≤ H x := by
    dsimp only [fy]
    rw [inner_transLp_shift, inner_transLp_centeredSquare]
    exact hProf.2.2 x
  have hM := integral_markScenery_sum_sq_le fy H hS (fun _ => by dsimp [H]; positivity) hH N hN
  rw [← integral_skeletonScenery_sum_sq_eq fy hP] at hM
  have hmp : MeasurePreserving Prod.fst (annealedSkeletonLaw 1 0) (environmentLaw 1) :=
    ⟨measurable_fst, fst_annealedSkeletonLaw 0⟩
  have heq : (fun p : Environment 1 × Skeleton =>
      ∑ k ∈ Finset.range N, fy (translate (walkState 0 p.2 k) p.1)) =ᵐ[
        annealedSkeletonLaw 1 0] fun p => ∑ k ∈ Finset.range N,
          (g (translate (walkState 0 p.2 k + y) p.1) ^ 2 -
            ∫ ω, g ω ^ 2 ∂environmentLaw 1) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae (ae_shifted_centeredSquare_at_all_sites g hg4 y)]
      with p hp
    dsimp only [fy, f]
    simp_rw [hp]
  refine ⟨(memLp_congr_ae heq).mp (memLp_skeletonScenery_sum fy hP N), ?_⟩
  rw [integral_congr_ae (heq.mono fun _ h => congrArg (fun w : ℝ => w ^ 2) h),
    show ‖fy‖ = ‖f‖ from (transLp y).norm_map f] at hM
  have hf := norm_centeredSquareLp_sq_le g hg4
  have hlog : 0 ≤ 1 + Real.log N := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [Real.log_nonneg hN']
  refine hM.trans ?_
  calc
    _ ≤ (N : ℝ) * (∫ ω, g ω ^ 4 ∂environmentLaw 1) +
        2 * N * (3 * Real.pi / 8 + 1) * (1 + Real.log N) *
          (2 * (Real.pi * R) ^ 2 * ‖g‖ ^ 2) := by gcongr
    _ = _ := by ring

end OrientedLines
