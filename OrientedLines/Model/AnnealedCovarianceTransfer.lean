module
public import OrientedLines.Model.MixedMeanSquare
public import Mathlib.Probability.Moments.Covariance

/-! # General annealed second-moment transfer in Lemma 6.1 -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace OrientedLines

theorem integral_mul_eq_inner_toLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω→ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ w,f w*g w ∂μ)=⟪hf.toLp f,hg.toLp g⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with w hw hw'
  simp [hw,hw',mul_comm]

theorem abs_integral_mul_le_L2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω→ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ w,f w*g w ∂μ|≤Real.sqrt (∫ w,f w^2 ∂μ)*Real.sqrt (∫ w,g w^2 ∂μ) := by
  rw [integral_mul_eq_inner_toLp hf hg,←norm_toLp_two_eq_sqrt_integral hf,
    ←norm_toLp_two_eq_sqrt_integral hg]
  exact abs_real_inner_le_norm _ _

theorem tendsto_integral_mul_of_L2_approx {ι Ω I : Type*} [MeasurableSpace Ω]
    {l : Filter ι} (μ : ι→Measure Ω) (X M : ι→I→Ω→ℝ) (Qlim : I→I→ℝ)
    (hX : ∀ T i,MemLp (X T i) 2 (μ T)) (hM : ∀ T i,MemLp (M T i) 2 (μ T))
    (hE : ∀ i,Tendsto (fun T=>∫ w,(X T i w-M T i w)^2 ∂μ T) l (𝓝 0))
    (hQ : ∀ i j,Tendsto (fun T=>∫ w,M T i w*M T j w ∂μ T) l (𝓝 (Qlim i j))) :
    ∀ i j,Tendsto (fun T=>∫ w,X T i w*X T j w ∂μ T) l (𝓝 (Qlim i j)) := by
  have hMnorm (i : I) : Tendsto (fun T=>Real.sqrt (∫ w,M T i w^2 ∂μ T)) l (𝓝 (Real.sqrt (Qlim i i))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (by simpa only [pow_two] using hQ i i)
  have hEnorm (i : I) : Tendsto (fun T=>Real.sqrt (∫ w,(X T i w-M T i w)^2 ∂μ T)) l (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp (hE i)
    change Tendsto (fun T=>Real.sqrt (∫ w,(X T i w-M T i w)^2 ∂μ T)) l (𝓝 (Real.sqrt (0:ℝ))) at h
    rwa [Real.sqrt_zero] at h
  intro i j
  have hdiff : Tendsto (fun T=>(∫ w,X T i w*X T j w ∂μ T)-
      (∫ w,M T i w*M T j w ∂μ T)) l (𝓝 0) := by
    have h := ((hEnorm i).mul ((hMnorm j).add (hEnorm j))).add ((hMnorm i).mul (hEnorm j))
    simp only [zero_mul,mul_zero,add_zero] at h
    refine squeeze_zero_norm' (Eventually.of_forall fun T=>?_) h
    · rw [Real.norm_eq_abs]
      have h1 := abs_integral_mul_le_L2 ((hX T i).sub (hM T i)) (hX T j)
      have h2 := abs_integral_mul_le_L2 (hM T i) ((hX T j).sub (hM T j))
      have h3 := abs_sqrt_integral_sq_sub_le (hX T j) (hM T j)
      have h3' : Real.sqrt (∫ w,X T j w^2 ∂μ T)≤
          Real.sqrt (∫ w,M T j w^2 ∂μ T)+Real.sqrt (∫ w,(X T j w-M T j w)^2 ∂μ T) := by
        linarith only [le_abs_self (Real.sqrt (∫ w,X T j w^2 ∂μ T)-Real.sqrt (∫ w,M T j w^2 ∂μ T)),h3]
      have he : (∫ w,X T i w*X T j w ∂μ T)-(∫ w,M T i w*M T j w ∂μ T)=
          (∫ w,(X T i w-M T i w)*X T j w ∂μ T)+(∫ w,M T i w*(X T j w-M T j w) ∂μ T) := by
        simp_rw [sub_mul,mul_sub]
        have hxx : Integrable (fun w=>X T i w*X T j w) (μ T) := (hX T i).integrable_mul (hX T j)
        have hmx : Integrable (fun w=>M T i w*X T j w) (μ T) := (hM T i).integrable_mul (hX T j)
        have hmm : Integrable (fun w=>M T i w*M T j w) (μ T) := (hM T i).integrable_mul (hM T j)
        rw [integral_sub hxx hmx,integral_sub hmx hmm]
        ring
      rw [he]
      refine (abs_add_le _ _).trans (add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3' (Real.sqrt_nonneg _))) h2)
  have hsum := hdiff.add (hQ i j)
  rw [zero_add] at hsum
  exact hsum.congr (fun T=>by ring)

theorem tendsto_covariance_of_L2_approx {ι Ω I : Type*} [MeasurableSpace Ω]
    {l : Filter ι} (μ : ι→Measure Ω) (X M : ι→I→Ω→ℝ) (Qlim : I→I→ℝ)
    (hX : ∀ T i,MemLp (X T i) 2 (μ T)) (hM : ∀ T i,MemLp (M T i) 2 (μ T))
    (hE : ∀ i,Tendsto (fun T=>∫ w,(X T i w-M T i w)^2 ∂μ T) l (𝓝 0))
    (hQ : ∀ i j,Tendsto (fun T=>∫ w,M T i w*M T j w ∂μ T) l (𝓝 (Qlim i j)))
    (hmean : ∀ T i,∫ w,X T i w ∂μ T=0) :
    ∀ i j,Tendsto (fun T=>cov[X T i,X T j;μ T]) l (𝓝 (Qlim i j)) := by
  intro i j
  refine (tendsto_integral_mul_of_L2_approx μ X M Qlim hX hM hE hQ i j).congr fun T=>?_
  simp [covariance,hmean]

end OrientedLines
