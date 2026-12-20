module

public import OrientedLines.Model.AdjointGenerator
public import OrientedLines.Model.DiscreteGradient

/-!
# The symmetric part of the generator, the display `(envgen)`

Section 2.4 records the generator of the environment process for the line environments and its
symmetric part,

`G_ν = -νH + ½∑_i φ_i(τ_{e_i} - τ_{-e_i})`,  `G_ν + G_ν* = -2νH`,

the second identity saying that the antisymmetric part cancels against its adjoint and leaves
twice the Laplacian. The first identity at `ν = 1` is `OrientedLines.envGenerator_eq`; both
identities at arbitrary `ν` are proved for the auxiliary rates.

The cancellation is pointwise and needs nothing about the law: a move and its reverse carry
rates `(1 ± φ_i)/2`, which sum to one, so the symmetrised generator weights every neighbour
equally and is exactly `-2H`.

## Main results

* `OrientedLines.jumpRate_add_flipChoice`: a move and its reverse have rates summing to one.
* `OrientedLines.jumpRate_eq_symm_add_antisymm`: the split `(linesv)` of the rates.
* `OrientedLines.envGenerator_add_adjEnvGenerator`: the identity `G + G* = -2H`.
-/

@[expose] public section

namespace OrientedLines

open Finset

variable {dfix : ℕ}

/-- **a move and its reverse have rates summing to one**: the drift enters with opposite
signs. -/
theorem jumpRate_add_flipChoice (ω : Environment dfix) (x : Lattice) (c : Choice) :
    jumpRate ω x c + jumpRate ω x (flipChoice c) = 1 := by
  unfold jumpRate flipChoice sgn
  cases c.2 <;> simp <;> ring

/-- the symmetric part of the rates of `(linesv)`: at `ν = 1` it is `1/2` on every move. -/
theorem jumpRate_symm_part (ω : Environment dfix) (x : Lattice) (c : Choice) :
    (jumpRate ω x c + jumpRate ω x (flipChoice c)) / 2 = 1 / 2 := by
  rw [jumpRate_add_flipChoice]

/-- the antisymmetric part of the rates of `(linesv)`: it changes sign with the move, which is
the manuscript's `v_{±e_i} = ±φ_i/2`. -/
theorem jumpRate_antisymm_part (ω : Environment dfix) (x : Lattice) (c : Choice) :
    (jumpRate ω x c - jumpRate ω x (flipChoice c)) / 2
      = -((jumpRate ω x (flipChoice c) - jumpRate ω x c) / 2) := by
  ring

/-- the rates split into those two parts, which is `(linesv)` at `ν = 1`. -/
theorem jumpRate_eq_symm_add_antisymm (ω : Environment dfix) (x : Lattice) (c : Choice) :
    jumpRate ω x c
      = (jumpRate ω x c + jumpRate ω x (flipChoice c)) / 2
        + (jumpRate ω x c - jumpRate ω x (flipChoice c)) / 2 := by
  ring

/-- **the symmetric part of the generator**, the second identity of `(envgen)` at `ν = 1`: the
antisymmetric part cancels against its adjoint, leaving twice the Laplacian. -/
theorem envGenerator_add_adjEnvGenerator (f : Environment dfix → ℝ) (ω : Environment dfix) :
    envGenerator f ω + adjEnvGenerator f ω = -2 * laplacian f ω := by
  rw [adjEnvGenerator_eq, envGenerator, ← Finset.sum_add_distrib]
  have hterm : ∀ c : Choice,
      jumpRate ω 0 c * (f (translate (spatialJump c) ω) - f ω)
        + jumpRate ω 0 (flipChoice c) * (f (translate (spatialJump c) ω) - f ω)
      = f (translate (spatialJump c) ω) - f ω := by
    intro c
    rw [← add_mul, jumpRate_add_flipChoice, one_mul]
  rw [Finset.sum_congr rfl fun c _ => hterm c]
  unfold laplacian
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, spatialJump, sgn]
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_num [one_zsmul]
  ring

end OrientedLines

namespace OrientedLines
open Finset
variable {dfix : ℕ}

/-- Auxiliary rates in (auxrates), obtained by changing the symmetric rate. -/
noncomputable def auxJumpRate (ν : ℝ) (ω : Environment dfix) (x : Lattice) (c : Choice) : ℝ :=
  jumpRate ω x c + (ν-1)/2

theorem auxJumpRate_add_flipChoice (ν : ℝ) (ω : Environment dfix) (x : Lattice) (c : Choice) :
    auxJumpRate ν ω x c + auxJumpRate ν ω x (flipChoice c) = ν := by
  unfold auxJumpRate
  linarith [jumpRate_add_flipChoice ω x c]

theorem auxJumpRate_nonneg {ν : ℝ} (hν : 1 ≤ ν) (ω : Environment dfix)
    (x : Lattice) (c : Choice) : 0 ≤ auxJumpRate ν ω x c := by
  unfold auxJumpRate
  linarith [jumpRate_nonneg ω x c]

/-- The spatial generator of the auxiliary walk. -/
noncomputable def auxLatticeGenerator (ν : ℝ) (ω : Environment dfix)
    (f : Lattice → ℝ) (x : Lattice) : ℝ :=
  ∑ c : Choice, auxJumpRate ν ω x c * (f (x + spatialJump c) - f x)

theorem auxLatticeGenerator_eq (ν : ℝ) (ω : Environment dfix) (f : Lattice → ℝ) (x : Lattice) :
    auxLatticeGenerator ν ω f x =
      ν/2*(∑ i : Axis, (f (x + unitVec i)+f (x-unitVec i)-2*f x)) +
        ∑ i : Axis, (drift ω x i : ℝ)/2*(f (x+unitVec i)-f (x-unitVec i)) := by
  unfold auxLatticeGenerator auxJumpRate
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,jumpRate,spatialJump,sgn,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_num [one_zsmul,sub_eq_add_neg]
  ring

noncomputable def auxEnvGenerator (ν : ℝ) (f : Environment dfix → ℝ) (ω : Environment dfix) : ℝ :=
  ∑ c : Choice, auxJumpRate ν ω 0 c * (f (translate (spatialJump c) ω) - f ω)

noncomputable def adjAuxEnvGenerator (ν : ℝ) (f : Environment dfix → ℝ) (ω : Environment dfix) : ℝ :=
  ∑ c : Choice, auxJumpRate ν (translate (spatialJump c) ω) 0 (flipChoice c) *
    (f (translate (spatialJump c) ω) - f ω)

theorem adjAuxEnvGenerator_eq (ν : ℝ) (f : Environment dfix → ℝ) (ω : Environment dfix) :
    adjAuxEnvGenerator ν f ω =
      ∑ c : Choice, auxJumpRate ν ω 0 (flipChoice c) * (f (translate (spatialJump c) ω) - f ω) := by
  unfold adjAuxEnvGenerator auxJumpRate
  exact Finset.sum_congr rfl fun c _ => by rw [jumpRate_flip_translate_eq]

/-- The first generator identity in (envgen), for the auxiliary rates. -/
theorem auxEnvGenerator_eq (ν : ℝ) (f : Environment dfix → ℝ) (ω : Environment dfix) :
    auxEnvGenerator ν f ω =
      -ν*laplacian f ω +
        (∑ i : Axis, ((drift ω 0 i : ℝ) * f (translate (unitVec i) ω)
          - (drift ω 0 i : ℝ) * f (translate (-unitVec i) ω))) / 2 := by
  unfold auxEnvGenerator auxJumpRate laplacian
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, jumpRate, spatialJump, sgn, Finset.sum_div,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_num [one_zsmul]
  ring

/-- The second generator identity in (envgen) at arbitrary ν. -/
theorem auxEnvGenerator_add_adjAuxEnvGenerator (ν : ℝ) (f : Environment dfix → ℝ) (ω : Environment dfix) :
    auxEnvGenerator ν f ω + adjAuxEnvGenerator ν f ω = -2*ν*laplacian f ω := by
  rw [adjAuxEnvGenerator_eq,auxEnvGenerator,← Finset.sum_add_distrib]
  have hh (c : Choice) :
      auxJumpRate ν ω 0 c * (f (translate (spatialJump c) ω) - f ω) +
      auxJumpRate ν ω 0 (flipChoice c) * (f (translate (spatialJump c) ω) - f ω) =
      ν*(f (translate (spatialJump c) ω) - f ω) := by
    rw [← add_mul,auxJumpRate_add_flipChoice]
  rw [Finset.sum_congr rfl fun c _ => hh c]
  unfold laplacian
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,spatialJump,sgn,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_num [one_zsmul]
  ring

end OrientedLines
open MeasureTheory
namespace OrientedLines
variable {dfix : ℕ}

theorem auxEnvGenerator_eq_sub (ν : ℝ) (f : Environment dfix → ℝ) (ω : Environment dfix) :
    auxEnvGenerator ν f ω = envGenerator f ω - (ν-1)*laplacian f ω := by
  rw [auxEnvGenerator_eq,envGenerator_eq]
  ring

theorem adjAuxEnvGenerator_eq_sub (ν : ℝ) (f : Environment dfix → ℝ) (ω : Environment dfix) :
    adjAuxEnvGenerator ν f ω = adjEnvGenerator f ω - (ν-1)*laplacian f ω := by
  linarith [auxEnvGenerator_eq_sub ν f ω,auxEnvGenerator_add_adjAuxEnvGenerator ν f ω,
    envGenerator_add_adjEnvGenerator f ω]

theorem integrable_mul_laplacian_of_bounded {f g : Environment dfix → ℝ} {C : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hCf : ∀ ω, |f ω| ≤ C)
    (hCg : ∀ ω, |g ω| ≤ C) :
    Integrable (fun ω => f ω * laplacian g ω) (environmentLaw dfix) := by
  have hC : 0 ≤ C := zero_le_of_abs_le hCg
  have heq : (fun ω => f ω * laplacian g ω) =
      fun ω => -(∑ i : Axis, (f ω * gradient i g ω + f ω * adjGradient i g ω)) / 2 := by
    funext ω
    rw [laplacian_eq_gradient,← mul_div_assoc,mul_neg,Finset.mul_sum]
    simp only [mul_add]
  rw [heq]
  apply Integrable.div_const
  apply Integrable.neg
  apply integrable_finsetSum
  intro i hi
  apply Integrable.add
  · exact integrable_of_bounded (hf.mul (measurable_gradient i hg)) (C := C*(2*C))
      (fun ω => by rw [abs_mul]; exact mul_le_mul (hCf ω) (abs_gradient_le i hCg ω) (abs_nonneg _) hC)
  · exact integrable_of_bounded (hf.mul (measurable_adjGradient i hg)) (C := C*(2*C))
      (fun ω => by rw [abs_mul]; exact mul_le_mul (hCf ω) (abs_adjGradient_le i hCg ω) (abs_nonneg _) hC)

theorem integral_mul_laplacian_comm {f g : Environment dfix → ℝ} {C : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hCf : ∀ ω, |f ω| ≤ C)
    (hCg : ∀ ω, |g ω| ≤ C) :
    ∫ ω, f ω * laplacian g ω ∂(environmentLaw dfix) =
      ∫ ω, laplacian f ω * g ω ∂(environmentLaw dfix) := by
  have hC : 0 ≤ C := zero_le_of_abs_le hCg
  have ig (u v : Environment dfix → ℝ) (hu : Measurable u) (hv : Measurable v)
      (hU : ∀ ω, |u ω| ≤ C) (hV : ∀ ω, |v ω| ≤ C) (i : Axis) :
      Integrable (fun ω => u ω * gradient i v ω) (environmentLaw dfix) :=
    integrable_of_bounded (hu.mul (measurable_gradient i hv)) (C := C*(2*C))
      (fun ω => by rw [abs_mul]; exact mul_le_mul (hU ω) (abs_gradient_le i hV ω) (abs_nonneg _) hC)
  have ia (u v : Environment dfix → ℝ) (hu : Measurable u) (hv : Measurable v)
      (hU : ∀ ω, |u ω| ≤ C) (hV : ∀ ω, |v ω| ≤ C) (i : Axis) :
      Integrable (fun ω => u ω * adjGradient i v ω) (environmentLaw dfix) :=
    integrable_of_bounded (hu.mul (measurable_adjGradient i hv)) (C := C*(2*C))
      (fun ω => by rw [abs_mul]; exact mul_le_mul (hU ω) (abs_adjGradient_le i hV ω) (abs_nonneg _) hC)
  have hsplit (u v : Environment dfix → ℝ) (hu : Measurable u) (hv : Measurable v)
      (hU : ∀ ω, |u ω| ≤ C) (hV : ∀ ω, |v ω| ≤ C) :
      ∫ ω, u ω * laplacian v ω ∂(environmentLaw dfix) =
        -(∑ i : Axis, ((∫ ω, u ω * gradient i v ω ∂(environmentLaw dfix)) +
          (∫ ω, u ω * adjGradient i v ω ∂(environmentLaw dfix)))) / 2 := by
    have heq : (fun ω => u ω * laplacian v ω) =
        fun ω => -(∑ i : Axis, (u ω * gradient i v ω + u ω * adjGradient i v ω)) / 2 := by
      funext ω
      rw [laplacian_eq_gradient,← mul_div_assoc,mul_neg,Finset.mul_sum]
      simp only [mul_add]
    have ii (i : Axis) : Integrable (fun ω => u ω * gradient i v ω + u ω * adjGradient i v ω) (environmentLaw dfix) := (ig u v hu hv hU hV i).add (ia u v hu hv hU hV i)
    rw [heq,integral_div,integral_neg,integral_finsetSum _ (fun i _ => ii i)]
    congr 2
    exact Finset.sum_congr rfl fun i _ => integral_add (ig u v hu hv hU hV i) (ia u v hu hv hU hV i)
  simp only [mul_comm (laplacian f _)]
  rw [hsplit f g hf hg hCf hCg,hsplit g f hg hf hCg hCf]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm]
  congr 1
  · symm
    simpa only [mul_comm] using integral_gradient_mul i hf hg hCf hCg
  · simpa only [mul_comm] using integral_gradient_mul i hg hf hCg hCf

theorem integrable_mul_envGenerator_of_bounded {f g : Environment dfix → ℝ} {C : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hCf : ∀ ω, |f ω| ≤ C)
    (hCg : ∀ ω, |g ω| ≤ C) :
    Integrable (fun ω => f ω * envGenerator g ω) (environmentLaw dfix) := by
  have hC : 0 ≤ C := zero_le_of_abs_le hCg
  have h : (fun ω => f ω * envGenerator g ω) =
      fun ω => ∑ c : Choice, f ω * jumpRate ω 0 c * (g (translate (spatialJump c) ω)-g ω) := by
    funext ω
    unfold envGenerator
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [h]
  apply integrable_finsetSum
  intro c hc
  apply integrable_of_bounded ((hf.mul (measurable_jumpRate 0 c)).mul
    ((hg.comp (measurable_translate (spatialJump c))).sub hg)) (C := C * 1 * (2*C))
  intro ω
  change |f ω * jumpRate ω 0 c * (g (translate (spatialJump c) ω)-g ω)| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg (jumpRate_nonneg ω 0 c)]
  apply mul_le_mul (mul_le_mul (hCf ω) (jumpRate_le_one ω 0 c) (jumpRate_nonneg ω 0 c) hC)
  · exact (abs_sub _ _).trans (by linarith [hCg (translate (spatialJump c) ω),hCg ω])
  · positivity
  · positivity

theorem integral_mul_auxEnvGenerator_eq_integral_adj (ν : ℝ) {f g : Environment dfix → ℝ}
    {C : ℝ} (hf : Measurable f) (hg : Measurable g) (hCf : ∀ ω, |f ω| ≤ C)
    (hCg : ∀ ω, |g ω| ≤ C) :
    ∫ ω, f ω * auxEnvGenerator ν g ω ∂(environmentLaw dfix) =
      ∫ ω, adjAuxEnvGenerator ν f ω * g ω ∂(environmentLaw dfix) := by
  have iH := integrable_mul_laplacian_of_bounded hf hg hCf hCg
  have iH' := integrable_mul_laplacian_of_bounded hg hf hCg hCf
  have iG := integrable_mul_envGenerator_of_bounded hf hg hCf hCg
  have iG' := integrable_mul_envGenerator_of_bounded hg hf hCg hCf
  have hh : (fun ω => adjEnvGenerator f ω * g ω) =
      fun ω => -2 * (g ω * laplacian f ω) - g ω * envGenerator f ω := by
    funext ω
    linear_combination g ω * envGenerator_add_adjEnvGenerator f ω
  have iA : Integrable (fun ω => adjEnvGenerator f ω * g ω) (environmentLaw dfix) := by
    rw [hh]
    exact (iH'.const_mul _).sub iG'
  have hl : (fun ω => f ω * auxEnvGenerator ν g ω) =
      fun ω => f ω * envGenerator g ω - (ν-1)*(f ω*laplacian g ω) := by
    funext ω
    rw [auxEnvGenerator_eq_sub]
    ring
  have hr : (fun ω => adjAuxEnvGenerator ν f ω * g ω) =
      fun ω => adjEnvGenerator f ω * g ω - (ν-1)*(g ω*laplacian f ω) := by
    funext ω
    rw [adjAuxEnvGenerator_eq_sub]
    ring
  rw [hl,hr,integral_sub iG (iH.const_mul _),integral_sub iA (iH'.const_mul _),
    integral_const_mul,integral_const_mul,integral_mul_envGenerator_eq_integral_adj hf hg hCf hCg,
    integral_mul_laplacian_comm hf hg hCf hCg]
  congr 2
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)

theorem integral_auxEnvGenerator_eq_zero (ν : ℝ) {f : Environment dfix → ℝ}
    {C : ℝ} (hf : Measurable f) (hC : ∀ ω, |f ω| ≤ C) :
    ∫ ω, auxEnvGenerator ν f ω ∂(environmentLaw dfix) = 0 := by
  have h := integral_mul_auxEnvGenerator_eq_integral_adj ν (f := fun _ => 1)
    measurable_const hf (C := max C 1) (fun _ => by simp) (fun ω => (hC ω).trans (le_max_left _ _))
  simpa [adjAuxEnvGenerator] using h
end OrientedLines

namespace OrientedLines
variable {dfix : ℕ}

theorem auxLatticeGenerator_coord (ν : ℝ) (ω : Environment dfix) (x : Lattice) (i : Axis) :
    auxLatticeGenerator ν ω (fun y => (y i : ℝ)) x = (drift ω x i : ℝ) := by
  rw [auxLatticeGenerator_eq]
  have h (j : Axis) : ((unitVec j i : ℤ) : ℝ) = if j = i then 1 else 0 := by
    by_cases h : j = i
    · subst j; simp [unitVec]
    · simp [unitVec,h,Ne.symm h]
  simp only [Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub,h]
  have hz (j : Axis) : (x i : ℝ) + (if j = i then 1 else 0) +
      ((x i : ℝ) - (if j = i then 1 else 0)) - 2*(x i : ℝ) = 0 := by ring
  simp_rw [hz]
  simp only [Finset.sum_const_zero,mul_zero,zero_add]
  have hs (j : Axis) : (drift ω x j : ℝ)/2 *
      ((x i : ℝ) + (if j = i then 1 else 0) - ((x i : ℝ) - (if j = i then 1 else 0))) =
      if j = i then (drift ω x j : ℝ) else 0 := by
    split_ifs <;> ring
  simp_rw [hs]
  simp

theorem auxLatticeGenerator_coord_mul (ν : ℝ) (ω : Environment dfix) (x : Lattice) (i j : Axis) :
    auxLatticeGenerator ν ω (fun y => (y i : ℝ)*(y j : ℝ)) x =
      (drift ω x i : ℝ)*(x j : ℝ)+(drift ω x j : ℝ)*(x i : ℝ)+(if i=j then ν else 0) := by
  rw [auxLatticeGenerator_eq]
  have h (k l : Axis) : ((unitVec k l : ℤ) : ℝ) = if k = l then 1 else 0 := by
    by_cases h : k = l
    · subst k; simp [unitVec]
    · simp [unitVec,h,Ne.symm h]
  simp only [Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub,h]
  have hs (k : Axis) : ((x i : ℝ)+(if k=i then 1 else 0))*((x j : ℝ)+(if k=j then 1 else 0))+
      ((x i : ℝ)-(if k=i then 1 else 0))*((x j : ℝ)-(if k=j then 1 else 0))-
      2*((x i : ℝ)*(x j : ℝ)) = if k=i ∧ k=j then 2 else 0 := by
    split_ifs <;> first | (exfalso; tauto) | ring
  have hd (k : Axis) : (drift ω x k : ℝ)/2 *
      (((x i : ℝ)+(if k=i then 1 else 0))*((x j : ℝ)+(if k=j then 1 else 0))-
      ((x i : ℝ)-(if k=i then 1 else 0))*((x j : ℝ)-(if k=j then 1 else 0))) =
      (if k=i then (drift ω x k : ℝ)*(x j : ℝ) else 0)+
      (if k=j then (drift ω x k : ℝ)*(x i : ℝ) else 0) := by
    split_ifs <;> ring
  simp_rw [hs,hd]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  by_cases hij : i=j
  · subst j
    simp only [and_self,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring
  · have hh (k : Axis) : ¬(k=i ∧ k=j) := fun hk => hij (hk.1.symm.trans hk.2)
    simp [hh,hij]

theorem auxLatticeGenerator_free (ν : ℝ) (ω : Environment dfix) (x : Lattice) (i : Axis)
    (hi : dfix ≤ (i : ℕ)) :
    auxLatticeGenerator ν ω (fun y => (y i : ℝ)) x = 0 := by
  simp [auxLatticeGenerator_coord,drift,not_lt_of_ge hi]

theorem auxLatticeGenerator_free_mul (ν : ℝ) (ω : Environment dfix) (x : Lattice) (i j : Axis)
    (hi : dfix ≤ (i : ℕ)) (hj : dfix ≤ (j : ℕ)) :
    auxLatticeGenerator ν ω (fun y => (y i : ℝ)*(y j : ℝ)) x =
      if i=j then ν else 0 := by
  simp [auxLatticeGenerator_coord_mul,drift,not_lt_of_ge hi,not_lt_of_ge hj]

end OrientedLines
