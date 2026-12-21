module

public import OrientedLines.Model.DyadicDefect
public import OrientedLines.Model.ShortScales

/-! # The maximum of the stationary stream in the large cube -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

private theorem maxPlaquetteAbs_eq_sup (U : Box 3) (hn : U.plaquettes.Nonempty)
    (κ : Site 3 → Axis → Axis → ℝ) :
    U.maxPlaquetteAbs κ = U.plaquettes.sup' hn fun p => |κ p.1 p.2.1 p.2.2| := by
  refine le_antisymm (Finset.sup'_le _ _ ?_) (Finset.sup'_le _ _ ?_)
  · rintro (_|p) _
    · obtain ⟨p,hp⟩ := hn
      exact (abs_nonneg _).trans (Finset.le_sup' (fun q => |κ q.1 q.2.1 q.2.2|) hp)
    · exact Finset.le_sup' (fun q => |κ q.1 q.2.1 q.2.2|) p.property
  · exact fun p hp => U.abs_plaquette_le_maxPlaquetteAbs κ ⟨p,hp⟩

private theorem maxPlaquetteAbs_empty (U : Box 3) (hn : ¬U.plaquettes.Nonempty)
    (κ : Site 3 → Axis → Axis → ℝ) : U.maxPlaquetteAbs κ = 0 := by
  refine le_antisymm (Finset.sup'_le _ _ ?_) (U.maxPlaquetteAbs_nonneg κ)
  rintro (_|p) _
  · exact le_rfl
  · exact (hn ⟨p,p.property⟩).elim

private theorem log_volume_le {C : ℝ} {l : ℕ} (hS : 1 ≤ S)
    (h : Real.log ((2:ℝ)^l) ≤ C*S^2) :
    Real.sqrt (2+Real.log (2+((dyadicBox l).volume:ℝ))) ≤ Real.sqrt (4+3*C)*S := by
  have hs₀ : 0 < S := by linarith
  have hv : (dyadicBox l).volume = (2^l)^3 := by
    simp [dyadicBox,Box.originCube,Box.volume]
  rw [hv]
  push_cast
  have h1 : (1:ℝ) ≤ ((2:ℝ)^l)^3 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have h2 := Real.log_le_log (by positivity : 0 < 2+((2:ℝ)^l)^3)
    (show 2+((2:ℝ)^l)^3 ≤ 3*((2:ℝ)^l)^3 by linarith)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h2
  rw [← Real.sqrt_sq hs₀.le,← Real.sqrt_mul' _ (sq_nonneg S)]
  apply Real.sqrt_le_sqrt
  norm_num at h2 h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),one_le_pow₀ hS (n:=2)]

/-- At the upper cutoff the maximum over all plaquettes has L² norm at most A S². -/
theorem exists_short_maximum_constant (C : ℝ) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ {dfix : ℕ} (hd : dfix = 2 ∨ dfix = 3)
      (l : ℕ) (S ν : ℝ) (hν : 3 ≤ ν) (hs : ν ≤ S),
      (if dfix=2 then 1+Real.log ((2:ℝ)^l) ≤ C*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log ((2:ℝ)^l) ≤ C*S^2) →
      let m := dyadicMultipliers dfix (by linarith : 0 < S) (by linarith : 0 < ν) l
      Real.sqrt (∫ ω, ((dyadicBox l).maxPlaquetteAbs (multiplierPlaquette m ω))^2
        ∂environmentLaw dfix) ≤ A*S^2 := by
  let A := Real.exp 2*Real.sqrt (290*Real.pi*(5*C))*Real.sqrt (4+3*(C+Real.pi))
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  intro dfix hd l S ν hν hs hr m
  let U := dyadicBox l
  have hν₁ : 1 ≤ ν := by linarith
  have hS : 1 ≤ S := hν₁.trans hs
  have hS₀ : 0 < S := by linarith
  have hsize : ∀ i, 0 < U.size i := by intro i; change 0 < 2^l; positivity
  by_cases hn : U.plaquettes.Nonempty
  · have hR := log_cutoff_range hν₁ hs (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=l)) hC.le hr
    rw [one_div,← inv_pow] at hR
    have hm := lpNorm_cutoff_plaquette_max_le U hsize hn hd hν₁ hs (by positivity : 0 < 5*C)
      (by positivity : 0 < (2:ℝ)⁻¹^l) (pow_le_one₀ (by positivity) (by norm_num)) hR Set.univ 2
      (by norm_num)
    let F := fun ω => U.maxPlaquetteAbs (multiplierPlaquette m ω)
    have hf : MemLp F 2 (environmentLaw dfix) := U.memLp_maxPlaquetteAbs_two
      (measurable_multiplierPlaquette m) (memLp_multiplierPlaquette m)
    have he := lpNorm_pow_eq_integral_even (n:=2) (by decide) even_two hf.aestronglyMeasurable
    norm_num at he
    change Real.sqrt (∫ ω, (F ω)^2 ∂environmentLaw dfix) ≤ _
    rw [← he,Real.sqrt_sq lpNorm_nonneg]
    let G := fun ω => U.plaquettes.sup' hn fun p =>
      |lineField dfix (streamLineCoeffs m p.1 p.2.1 p.2.2 -
        omittedLineCoeffs Set.univ (streamLineCoeffs m p.1 p.2.1 p.2.2)) ω|
    have hae : G =ᵐ[environmentLaw dfix] F := by
      filter_upwards [ae_retained_univ_eq_stationaryPlaquette m] with ω hω
      dsimp only [F,G]
      rw [maxPlaquetteAbs_eq_sup U hn]
      simp_rw [hω]
      rfl
    rw [← lpNorm_congr_ae_line hae hf]
    have hlog := log_dyadic_cutoff_le (l:=l) (n:=0) (R:=2^l) (dfix:=dfix) rfl hC hν hs
      (by push_cast; exact hr) (by simp)
    have hvol := log_volume_le hS hlog
    dsimp only at hm
    push_cast at hm
    refine le_trans hm ?_
    calc
      _ ≤ Real.exp 2*Real.sqrt (290*Real.pi*(5*C))*S*(Real.sqrt (4+3*(C+Real.pi))*S) :=
        mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = _ := by dsimp [A]; ring
  · simp_rw [maxPlaquetteAbs_empty (dyadicBox l) hn]
    simp
    positivity

/-- The maximum stream moment on any translate of a dyadic cube. -/
theorem exists_cutoff_maximum_moment_constant (C : ℝ) (hC : 0<C) (k : ℕ) (hk : 1≤k) :
    ∃ A > 0, ∀ {dfix : ℕ} (hd : dfix=2 ∨ dfix=3)
      (l : ℕ) (U : Box 3) (hs : ∀ i, U.size i = 2^l) (S : ℝ) (hS : 1≤S),
      (if dfix=2 then 1+Real.log ((2:ℝ)^l) ≤ C*S^(3/2:ℝ)
        else 1+Real.log ((2:ℝ)^l) ≤ C*S^2) →
      let m := dyadicMultipliers dfix (by linarith : 0<S) (by norm_num : (0:ℝ)<1) l
      let F := fun ω => U.maxPlaquetteAbs (multiplierPlaquette m ω)
      MemLp F k (environmentLaw dfix) ∧ lpNorm F k (environmentLaw dfix) ≤ A*S^2 := by
  let A := Real.exp 2*Real.sqrt (290*Real.pi*(5*C))*Real.sqrt ((k:ℝ)+2+3*C)
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro dfix hd l U hs S hS hr m F
  have hS₀ : 0<S := by linarith
  have hsize : ∀ i, 0<U.size i := by intro i; rw [hs]; positivity
  let σ := lineStreamDiagonal dfix S 1
  have hσ := lineStreamDiagonal_pos (dfix:=dfix) hS₀ (by norm_num : (0:ℝ)<1)
  let K := fun i => ballComplCutoff (T:=2*Real.pi) (hσ i) (show 0<(2:ℝ)⁻¹^l by positivity)
  have hf : MemLp F k (environmentLaw dfix) := by
    apply U.memLp_maxPlaquetteAbs _ (measurable_multiplierPlaquette m)
    intro x i j
    exact_mod_cast memLp_cutoff_plaquette_all σ K (k:ℝ≥0) x i j
  refine ⟨hf,?_⟩
  by_cases hn : U.plaquettes.Nonempty
  · have hR := log_cutoff_range (dfix:=dfix) (ν:=1) le_rfl hS (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=l)) hC.le
      (by simpa only [Real.sqrt_one,mul_one] using hr)
    rw [one_div,← inv_pow] at hR
    have hm := lpNorm_cutoff_plaquette_max_le U hsize hn hd le_rfl hS
      (by positivity : 0<5*C) (by positivity : 0<(2:ℝ)⁻¹^l) (pow_le_one₀ (by positivity) (by norm_num)) hR Set.univ k hk
    let G := fun ω => U.plaquettes.sup' hn fun p =>
      |lineField dfix (streamLineCoeffs m p.1 p.2.1 p.2.2 -
        omittedLineCoeffs Set.univ (streamLineCoeffs m p.1 p.2.1 p.2.2)) ω|
    have hae : G =ᵐ[environmentLaw dfix] F := by
      filter_upwards [ae_retained_univ_eq_stationaryPlaquette m] with ω hω
      dsimp only [F,G]
      rw [maxPlaquetteAbs_eq_sup U hn]
      simp_rw [hω]
      rfl
    rw [← lpNorm_congr_ae_line hae hf]
    have hlog : Real.log ((2:ℝ)^l) ≤ C*S^2 := by
      by_cases hd2 : dfix=2
      · rw [if_pos hd2] at hr
        have hh : S^(3/2:ℝ)≤S^2 := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hS (by norm_num)
        linarith only [hr,mul_le_mul_of_nonneg_left hh hC.le]
      · rw [if_neg hd2] at hr
        linarith only [hr]
    have hv : (U.volume:ℝ) = ((2:ℝ)^l)^3 := by simp [Box.volume,hs]
    have h1 : (1:ℝ)≤((2:ℝ)^l)^3 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have h2 := Real.log_le_log (by positivity : 0<2+((2:ℝ)^l)^3)
      (show 2+((2:ℝ)^l)^3 ≤ 3*((2:ℝ)^l)^3 by linarith)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h2
    have hvol : Real.sqrt ((k:ℝ)+Real.log (2+(U.volume:ℝ))) ≤ Real.sqrt ((k:ℝ)+2+3*C)*S := by
      rw [hv,← Real.sqrt_sq hS₀.le,← Real.sqrt_mul' _ (sq_nonneg S)]
      apply Real.sqrt_le_sqrt
      have hk0 : 0≤(k:ℝ) := Nat.cast_nonneg _
      have hS2 := one_le_pow₀ hS (n:=2)
      have hh := mul_le_mul_of_nonneg_left hS2 (show 0≤(k:ℝ)+2 by positivity)
      rw [Real.log_pow] at hlog
      norm_num at h2
      nlinarith only [h2,hlog,hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
    change lpNorm G k (environmentLaw dfix) ≤ _
    refine (show lpNorm G k (environmentLaw dfix) ≤ Real.exp 2*Real.sqrt (290*Real.pi*(5*C))*S*
      Real.sqrt ((k:ℝ)+Real.log (2+(U.volume:ℝ))) from hm).trans ?_
    calc
      _ ≤ Real.exp 2*Real.sqrt (290*Real.pi*(5*C))*S*(Real.sqrt ((k:ℝ)+2+3*C)*S) :=
        mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = _ := by dsimp [A]; ring
  · simp_rw [F,maxPlaquetteAbs_empty U hn]
    simp
    positivity

end OrientedLines
