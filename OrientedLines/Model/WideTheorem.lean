module

public import OrientedLines.Model.WideTrialAssembly
public import OrientedLines.Model.WideComparison

/-! # Lemma 4.6 and the full wide estimate in Proposition 4.2 -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

open Matrix

/-- Homogeneity of both quadratic forms extends the unit comparison
to an arbitrary normalized datum. -/
theorem referenceUpper_of_unit {l : ℕ} {ν b ε : ℝ} (hv : 0<ν)
    (m : StreamMultipliers dfix (2*Real.pi)) (a : Axis→ℝ)
    (h : ∀ p q : Axis→ℝ, (∑ i,p i^2)+(∑ i,q i^2)≤1 →
      dyadicEnergy l hv m a (Sum.elim p q) ≤
        Sum.elim p q ⬝ᵥ (referenceMatrix dfix b *ᵥ Sum.elim p q)+ε) :
    ReferenceUpper l hv m a b ε := by
  intro x
  let r := Real.sqrt (∑ i,x i^2)
  have hr : r^2=∑ i,x i^2 := Real.sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)
  rw [←dot_dyadicMeanMatrix]
  by_cases h₀ : r=0
  · have hx : x=0 := by
      funext i
      have hh := Finset.single_le_sum (f:=fun i=>x i^2) (fun _ _=>sq_nonneg _) (mem_univ i)
      rw [←hr,h₀] at hh
      change x i=0
      nlinarith
    rw [hx]
    simp
  · let y := fun i=>x i/r
    have hy : ∑ i,y i^2=1 := by
      unfold y
      simp_rw [div_pow]
      rw [←Finset.sum_div,←hr,div_self (pow_ne_zero _ h₀)]
    let p := fun i=>y (Sum.inl i)
    let q := fun i=>y (Sum.inr i)
    have he : Sum.elim p q=y := by funext i; cases i <;> rfl
    have hpq : (∑ i,p i^2)+(∑ i,q i^2)≤1 := by
      rw [←hy,Fintype.sum_sum_type]
    have hu := h p q hpq
    rw [he,←dot_dyadicMeanMatrix] at hu
    have hx : x=fun i=>r*y i := by
      funext i
      unfold y
      field_simp
    calc
      _ = r^2*(y ⬝ᵥ (dyadicMeanMatrix l hv m a *ᵥ y)) := by
        rw [hx,dot_mulVec_scaled]
      _ ≤ r^2*(y ⬝ᵥ (referenceMatrix dfix b *ᵥ y)+ε) :=
        mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = _ := by rw [←hr,mul_add,←dot_mulVec_scaled,←hx]; ring

/-- A one-sided estimate in the full range of the reference comparison. -/
theorem exists_wide_reference_upper (hdim : dfix=2∨dfix=3)
    (c C Cstar : ℝ) (hc : 0<c) (hC : 0<C) (hstar : 0<Cstar) :
    ∃ S₀ J : ℝ,1≤S₀ ∧ 0<J ∧ ∀ (l n : ℕ) (ν : ℝ) (hv₃ : 3≤ν),
      let hd : 0<dfix := by omega
      let hv : 0<ν := by linarith
      let s := dyadicDiffusivity hd hv l
      let a := lineWeights dfix s ν
      let m := dyadicMultipliers dfix (dyadicDiffusivity_pos hd hv l) hv (l+n)
      let δ := dyadicDefect hd hv l
      let b := meanStepB dfix s ν n
      let t := meanStepT dfix s ν
      S₀≤s → dyadicRange dfix c C s ν l → δ≤Cstar*meanStepF dfix s ν → δ≤1 →
      (n:ℝ)*Real.log 2≤wideGap dfix s → ReferenceUpper (l+n) hv m a b (J*(b^2+Real.sqrt t)) := by
  obtain ⟨S₁,J,hS₁,hJ,htrial⟩ := wide_trial_unit dfix hdim c C Cstar hc hC hstar
  obtain ⟨D,S₂,hD,hS₂,hmean⟩ := lemma_4_6_mean_range hdim c C Cstar hc hC hstar
  let S₀ := max (max S₁ S₂) (16^4)
  refine ⟨S₀,J+D,hS₁.trans ((le_max_left _ _).trans (le_max_left _ _)),by positivity,?_⟩
  intro l n ν hv₃ hd hv s a m δ b t hlarge hr hδf hδ hh
  have hsv := dyadicDiffusivity_ge hd hv l
  have hs := dyadicDiffusivity_pos hd hv l
  have hb : 0≤b := meanStepB_nonneg dfix n hv₃ hsv
  have hb' : b≤1 := meanStepB_le_one_of_wide dfix hv₃ hsv ((le_max_right _ _).trans hlarge) hh
  have hE : 0≤b^2+Real.sqrt t := by positivity
  have hc₀ := dyadic_canonical hd hv l hs
  rcases le_or_gt b (800*(b^2+Real.sqrt t)) with hsmall | hbig
  · have h := referenceUpper_of_norm (hmean l n ν hv₃
      ((le_max_right _ _).trans ((le_max_left _ _).trans hlarge)) hr hδ hb' hδf hsmall)
    intro x
    exact (h x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hJ.le) hE)
      (sum_nonneg fun _ _=>sq_nonneg _)))
  · have hgap : Real.log s≤(n:ℝ)*Real.log 2 := by
      by_contra! H
      have hl : 0≤Real.log s := Real.log_nonneg (by linarith)
      have hb₀ := meanStepB_le_sqrt_of_short dfix hv₃ hsv
        (show (n:ℝ)*Real.log 2≤198*Real.log s+Real.log 2 by linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)])
      nlinarith only [hbig,hb₀,sq_nonneg b]
    have h := htrial hs hv hv₃ hsv ((le_max_left _ _).trans ((le_max_left _ _).trans hlarge))
      l n hr hgap hh hc₀ hδf hδ
    have hu := referenceUpper_of_unit hv m a h
    intro x
    exact (hu x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) hE)
      (sum_nonneg fun _ _=>sq_nonneg _)))

/-- Lemma 4.6, with the operator norm and both matrix blocks at the coarse
cutoff in the normalization at the fine cutoff. -/
theorem lemma_4_6 (hdim : dfix=2∨dfix=3) (c C Cstar : ℝ)
    (hc : 0<c) (hC : 0<C) (hstar : 0<Cstar) :
    ∃ S₀ J : ℝ,1≤S₀ ∧ 0<J ∧ ∀ (l n : ℕ) (ν : ℝ) (hv₃ : 3≤ν),
      let hd : 0<dfix := by omega
      let hv : 0<ν := by linarith
      let s := dyadicDiffusivity hd hv l
      let a := lineWeights dfix s ν
      let m := dyadicMultipliers dfix (dyadicDiffusivity_pos hd hv l) hv (l+n)
      let b := meanStepB dfix s ν n
      let t := meanStepT dfix s ν
      S₀≤s → dyadicRange dfix c C s ν l → dyadicDefect hd hv l≤Cstar*meanStepF dfix s ν →
      (n:ℝ)*Real.log 2≤wideGap dfix s →
      ‖(dyadicMeanMatrix (l+n) hv m a-referenceMatrix dfix b).toEuclideanLin.toContinuousLinearMap‖≤
        J*(b^2+Real.sqrt t) := by
  obtain ⟨S₁,J,hS₁,hJ,h⟩ := exists_wide_reference_upper hdim c C Cstar hc hC hstar
  -- For fixed Cstar, the defect assumption is small uniformly as s grows.
  obtain ⟨S₂,hS₂⟩ : ∃ S₂ : ℝ, ∀ s ν : ℝ, S₂≤s → 3≤ν → ν≤s → Cstar*meanStepF dfix s ν≤1 := by
    have hlim := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)
    obtain ⟨B,hB⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (1/(2*Cstar)) (by positivity))
    refine ⟨B,?_⟩
    intro s ν hs hv hvs
    have h := (meanStepF_le_sqrt dfix hv hvs).1
    have h' := (wideRate_bounds dfix hv hvs).1.trans (wideRate_bounds dfix hv hvs).2
    rw [neg_div] at h'
    have h'' := h'.trans (hB s hs).le
    refine (mul_le_mul_of_nonneg_left h hstar.le).trans ?_
    have h''' := (le_div_iff₀ (by positivity : 0<2*Cstar)).mp h''
    nlinarith only [h''']
  let S₀ := max (max S₁ S₂) (16^4)
  refine ⟨S₀,4*J,hS₁.trans ((le_max_left _ _).trans (le_max_left _ _)),by positivity,?_⟩
  intro l n ν hv₃ hd hv s a m b t hlarge hr hδf hh
  have hsv := dyadicDiffusivity_ge hd hv l
  have hs := dyadicDiffusivity_pos hd hv l
  have hδ := hδf.trans (hS₂ s ν ((le_max_right _ _).trans ((le_max_left _ _).trans hlarge)) hv₃ hsv)
  have hu := h l n ν hv₃ ((le_max_left _ _).trans ((le_max_left _ _).trans hlarge)) hr hδf hδ hh
  have hT := dyadicDiffusivity_pos hd hv (l+n)
  exact (hu.norm_le (lineWeights_pos dfix hs hv) (lineWeights_pos dfix hT hv)
    (dyadic_canonical hd hv (l+n) hs) (meanStepB_nonneg dfix n hv₃ hsv)
    (meanStepB_le_one_of_wide dfix hv₃ hsv ((le_max_right _ _).trans hlarge) hh)
    (by positivity)).trans_eq (by ring)

/-- The wide estimate of Proposition 4.2 without an additional trial
hypothesis. -/
theorem proposition_4_2_wide (hdim : dfix=2∨dfix=3) (c C Cstar : ℝ)
    (hc : 0<c) (hC : 0<C) (hstar : 0<Cstar) :
    ∃ ν₀ J : ℝ,3≤ν₀ ∧ 0<J ∧ ∀ {ν : ℝ} (hv : 0<ν), ν₀≤ν → ∀ l n : ℕ,
      let hd : 0<dfix := by omega
      let s := dyadicDiffusivity hd hv l
      let T := dyadicDiffusivity hd hv (l+n)
      let b := meanStepB dfix s ν n
      dyadicRange dfix c C s ν l → dyadicDefect hd hv l≤Cstar*meanStepF dfix s ν →
      (n:ℝ)*Real.log 2≤wideGap dfix s →
      |T/s-1-b|+dyadicDefect hd hv (l+n)≤J*wideRate dfix s ν := by
  obtain ⟨S₀,K,_,hK,hupper⟩ := exists_wide_reference_upper hdim c C Cstar hc hC hstar
  obtain ⟨ν₀,J,hν₀,hJ,h⟩ := proposition_4_2_wide_of_trial hdim c C Cstar K hc hC hstar hK
  refine ⟨max ν₀ (max S₀ (2*Cstar)),J,hν₀.trans (le_max_left _ _),hJ,?_⟩
  intro ν hv hlarge l n hd s T b hr hδf hh
  have hv₃ := hν₀.trans ((le_max_left _ _).trans hlarge)
  have hsv := dyadicDiffusivity_ge hd hv l
  have hδ : dyadicDefect hd hv l≤1 := by
    refine hδf.trans ((mul_le_mul_of_nonneg_left (meanStepF_bounds dfix hv₃ hsv).2 hstar.le).trans ?_)
    rw [←mul_assoc,←div_eq_mul_inv,div_le_iff₀ hv]
    have h := (le_max_right S₀ _).trans ((le_max_right ν₀ _).trans hlarge)
    linarith
  exact h hv ((le_max_left _ _).trans hlarge) l n hr hδf hh (fun _=>
    hupper l n ν hv₃ ((le_max_left _ _).trans ((le_max_right _ _).trans (hlarge.trans hsv))) hr hδf hδ hh)

end OrientedLines

