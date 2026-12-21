module

public import OrientedLines.Model.WideBoundaryOscillation
public import OrientedLines.Model.CoarseIncrement

/-! # Increments of stationary linear forms on dyadic bands -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix

/-- The estimate (coarse.increments) for a real field with a transverse
Fourier representation. -/
theorem norm_transLp_band_sub_le (m : (i : OrientedAxis dfix) → TransverseLp i)
    {ρ : ℝ} (hρ : 1 < ρ) (hm : ∀ i, supportedOnBand ρ (m i))
    (hi : ∀ᵐ ω ∂μ, ((∑ i, multiplierField i (m i)) ω).im = 0)
    (f : EnvL2 dfix) (hf : f = realPartLp (∑ i, multiplierField i (m i)))
    (x y : Lattice) :
    ‖transLp x f - transLp y f‖ ≤
      (Real.sqrt (∑ j, ((x-y) j:ℝ)^2) * (2/ρ)) * ‖f‖ := by
  rw [hf,← realPartLp_translate,← realPartLp_translate,← map_sub,norm_realPartLp_eq _ hi]
  refine (norm_realPartLp_le _).trans ?_
  rw [map_sum,map_sum,← Finset.sum_sub_distrib]
  simp_rw [translateLpC_multiplierField,← multiplierField_sub]
  apply norm_sum_multiplierField_le_of_norm_le _ _ _ (by positivity)
  intro i
  have hb : ∀ᵐ θ ∂torusMeasure {k : Axis // k≠i.1} (2*Real.pi),
      m i θ ≠ 0 → torusRadius θ ≤ 2/ρ := by
    filter_upwards [hm i] with θ hθ hne
    exact (hθ hne).2.resolve_left (ne_of_gt hρ)
  refine (norm_charMul_sub_le_radius _ (by positivity : 0≤2/ρ) hb _ _).trans ?_
  gcongr
  classical
  let g : Axis → ℝ := fun j => ((x-y) j:ℝ)^2
  change (∑ j : {k : Axis // k≠i.1},g j.val) ≤ ∑ j,g j
  rw [← Finset.sum_subtype (univ.erase i.1) (p:=fun j : Axis => j≠i.1) (by simp) g]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => sq_nonneg _

private theorem sum_dyadic_frequencies {l N : ℕ} (hl : l ≤ N) :
    ∑ k ∈ Finset.Ioc l N, 2/(2:ℝ)^k = 2/2^l - 2/2^N := by
  induction N, hl using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top hn,ih,pow_succ]
    field_simp
    ring

theorem transLp_dyadic_cell_increment (Q : Box 3) (l N : ℕ) (hl : l ≤ N)
    (hQ : ∀ j, Q.size j = 2^l) (F : ℕ → EnvL2 dfix) {V : ℝ} (hV : 0 ≤ V)
    (hv : ∀ k ∈ Finset.Ioc l N, ‖F k‖^2 ≤ V)
    (hi : ∀ k ∈ Finset.Ioc l N, ∀ x y : Lattice, ‖transLp x (F k) - transLp y (F k)‖ ≤
      Real.sqrt (∑ j, ((x-y) j:ℝ)^2) * (2/(2:ℝ)^k) * ‖F k‖)
    {x y : Lattice} (hx : x ∈ Q.vertices) (hy : y ∈ Q.vertices) :
    let f := ∑ k ∈ Finset.Ioc l N, F k
    ‖transLp x f - transLp y f‖^2 ≤ 12*V := by
  let r := Real.sqrt (∑ j, ((x-y) j:ℝ)^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr₂ : r^2 ≤ 3*((2:ℝ)^l)^2 := by
    rw [show r^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ ∑ j, ((x-y) j:ℝ)^2)]
    refine (Finset.sum_le_sum (s:=univ) (g:=fun _ : Axis => ((2:ℝ)^l)^2)
      (fun j _ => ?_)).trans_eq (by simp [Axis])
    have hx' := Q.mem_vertices.mp hx j
    have hy' := Q.mem_vertices.mp hy j
    rw [hQ] at hx' hy'
    have he : |((x-y) j:ℝ)| ≤ (2:ℝ)^l := by
      have hh : |x j-y j| ≤ ((2^l:ℕ):ℤ) := abs_le.mpr (by omega)
      exact_mod_cast hh
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  have hh (k : ℕ) (hk : k ∈ Finset.Ioc l N) :
      ‖transLp x (F k)-transLp y (F k)‖ ≤ r*(2/(2:ℝ)^k)*Real.sqrt V :=
    (hi k hk x y).trans (mul_le_mul_of_nonneg_left
      ((Real.le_sqrt (norm_nonneg _) hV).mpr (hv k hk)) (by positivity))
  dsimp only
  rw [map_sum,map_sum,← Finset.sum_sub_distrib]
  have hsum := norm_sum_le_of_norm_le _ _ _ hh
  rw [← Finset.sum_mul,← Finset.mul_sum,sum_dyadic_frequencies hl] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hr) (Real.sqrt_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) hsum' 2).trans ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt hV]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr₂ (sq_nonneg _)) hV).trans_eq ?_
  field_simp
  ring

end OrientedLines
