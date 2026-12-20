module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OrientedLines.Model.FacePotential

/-!
# Smooth cutoff on a cube

We choose the smooth transition function of mathlib, establish uniform bounds on its
first and second differences, and apply the finite product estimates to the six factors
in the cutoff of Section 4.1.
-/

@[expose] public section

namespace OrientedLines.Discrete
open Finset Filter Set
open scoped Topology
local notation "smooth" => Real.smoothTransition

theorem smoothTransition_deriv_zero (x : ℝ) (hx : x < 0 ∨ 1 < x) :
    deriv smooth x = 0 := by
  rcases hx with hx|hx
  · have h : smooth =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [h.deriv_eq, deriv_const]
  · have h : smooth =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [h.deriv_eq, deriv_const]

theorem smoothTransition_second_deriv_zero (x : ℝ) (hx : x < 0 ∨ 1 < x) :
    deriv (deriv smooth) x = 0 := by
  rcases hx with hx|hx
  · have h : deriv smooth =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact smoothTransition_deriv_zero y (Or.inl hy)
    rw [h.deriv_eq, deriv_const]
  · have h : deriv smooth =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact smoothTransition_deriv_zero y (Or.inr hy)
    rw [h.deriv_eq, deriv_const]

theorem exists_bound_of_continuous_zero_outside_Icc (g : ℝ → ℝ)
    (hg : Continuous g) (hz : ∀ x, x < 0 ∨ 1 < x → g x=0) :
    ∃ C : ℝ, 0≤C ∧ ∀ x, ‖g x‖≤C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (f := fun x => ‖g x‖)
    (hg.norm.continuousOn : ContinuousOn (fun x => ‖g x‖) (Icc (0:ℝ) 1))
  refine ⟨max C 0,le_max_right _ _,fun x=>?_⟩
  by_cases hx : x∈Icc (0:ℝ) 1
  · exact (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · rw [hz x (by
      by_cases h : x < 0
      · exact Or.inl h
      · right
        by_contra! h'
        exact hx ⟨le_of_not_gt h,h'⟩),norm_zero]
    exact le_max_right _ _

theorem exists_smoothTransition_difference_bounds :
    ∃ C : ℝ, 1≤C ∧
      (∀ x y : ℝ, |smooth y-smooth x| ≤ C* |y-x|) ∧
      (∀ x h k : ℝ, |(smooth (x+k+h)-smooth (x+k))-(smooth (x+h)-smooth x)| ≤ C* |h| * |k|) := by
  have hf : ContDiff ℝ 2 smooth := Real.smoothTransition.contDiff
  have hf' : ContDiff ℝ 1 (deriv smooth) := (contDiff_succ_iff_deriv.1 hf).2.2
  obtain ⟨L,hL,hL'⟩ := exists_bound_of_continuous_zero_outside_Icc _ (hf.continuous_deriv (by norm_num))
    smoothTransition_deriv_zero
  obtain ⟨M,hM,hM'⟩ := exists_bound_of_continuous_zero_outside_Icc _ (hf'.continuous_deriv (by norm_num))
    smoothTransition_second_deriv_zero
  let C := max 1 (max L M)
  have hLC : L≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hMC : M≤C := (le_max_right _ _).trans (le_max_right _ _)
  have h₁ (x y : ℝ) : |smooth y-smooth x| ≤ C* |y-x| := by
    simpa only [Real.norm_eq_abs] using
      (Convex.norm_image_sub_le_of_norm_deriv_le (f:=smooth)
        (fun x _ => hf.differentiable (by norm_num) x)
        (fun x _=> (hL' x).trans hLC) (convex_univ : Convex ℝ (univ:Set ℝ))
        (mem_univ x) (mem_univ y))
  have h₂ (x y : ℝ) : ‖deriv smooth y-deriv smooth x‖≤C*‖y-x‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hf'.differentiable (by norm_num) x)
      (fun x _=> (hM' x).trans hMC) (convex_univ : Convex ℝ (univ:Set ℝ))
      (mem_univ x) (mem_univ y)
  refine ⟨C,le_max_left _ _,h₁,fun x h k=>?_⟩
  let g := fun t : ℝ => smooth (t+h)-smooth t
  have hg (t : ℝ) : HasDerivAt g (deriv smooth (t+h)-deriv smooth t) t := by
    have ht := (hf.differentiable (by norm_num) (t+h)).hasDerivAt
    have hh := ht.comp t ((hasDerivAt_id t).add_const h)
    simpa [g,Function.comp_def, Pi.sub_def] using hh.sub ((hf.differentiable (by norm_num) t).hasDerivAt)
  have hgb (t : ℝ) : ‖deriv g t‖≤C* |h| := by
    rw [(hg t).deriv]
    simpa only [add_sub_cancel_left,Real.norm_eq_abs] using h₂ t (t+h)
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hg t).differentiableAt) (fun t _=>hgb t)
    (convex_univ : Convex ℝ (univ:Set ℝ)) (mem_univ x) (mem_univ (x+k))
  simpa only [g,Real.norm_eq_abs,add_sub_cancel_left] using hh


section Product
variable {ι : Type*}

theorem abs_prod_sub_prod_le (s : Finset ι) (a b : ι → ℝ) (A : ℝ)
    (hA : 0≤A) (ha : ∀ j∈s, 0≤a j ∧ a j≤1) (hb : ∀ j∈s, 0≤b j ∧ b j≤1)
    (hd : ∀ j∈s, |a j-b j| ≤ A) :
    |(∏ j∈s,a j)-(∏ j∈s,b j)| ≤ (s.card:ℝ)*A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have ha₀ := ha i (mem_insert_self i s)
    have hb₀ := hb i (mem_insert_self i s)
    have ha₁ := fun j hj => ha j (mem_insert_of_mem hj)
    have hb₁ := fun j hj => hb j (mem_insert_of_mem hj)
    have hd₁ := fun j hj => hd j (mem_insert_of_mem hj)
    have hbprod : 0≤∏ j∈s,b j := prod_nonneg fun j hj=>(hb₁ j hj).1
    have hbprod₁ : (∏ j∈s,b j)≤1 := prod_le_one (fun j hj=>(hb₁ j hj).1) (fun j hj=>(hb₁ j hj).2)
    have hh := ih ha₁ hb₁ hd₁
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ |a i| * |(∏ j∈s,a j)-(∏ j∈s,b j)| + |a i-b i| * |∏ j∈s,b j| := by
        simpa only [smul_eq_mul,Real.norm_eq_abs] using
          norm_smul_sub_smul_le (a i) (b i) (∏ j∈s,a j) (∏ j∈s,b j)
      _ ≤ 1*((s.card:ℝ)*A)+A*1 := by
        rw [abs_of_nonneg ha₀.1,abs_of_nonneg hbprod]
        exact add_le_add (mul_le_mul ha₀.2 hh (abs_nonneg _) zero_le_one)
          (mul_le_mul (hd i (mem_insert_self i s)) hbprod₁ hbprod hA)
      _ = _ := by ring

theorem abs_prod_mixed_sub_le (s : Finset ι) (a b c d : ι → ℝ) (A H : ℝ)
    (hA : 0≤A) (hH : 0≤H)
    (ha : ∀ j∈s, 0≤a j ∧ a j≤1) (hb : ∀ j∈s, 0≤b j ∧ b j≤1)
    (hc : ∀ j∈s, 0≤c j ∧ c j≤1) (hd : ∀ j∈s, 0≤d j ∧ d j≤1)
    (hab : ∀ j∈s, |a j-b j| ≤ A) (hac : ∀ j∈s, |a j-c j| ≤ A)
    (hbd : ∀ j∈s, |b j-d j| ≤ A) (hcd : ∀ j∈s, |c j-d j| ≤ A)
    (hm : ∀ j∈s, |(a j-b j)-(c j-d j)| ≤ H) :
    |((∏ j∈s,a j)-(∏ j∈s,b j))-((∏ j∈s,c j)-(∏ j∈s,d j))| ≤
      (s.card:ℝ)*H+(s.card:ℝ)^2*A^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have aa := ha i (mem_insert_self i s)
    have bb := hb i (mem_insert_self i s)
    have cc := hc i (mem_insert_self i s)
    have dd := hd i (mem_insert_self i s)
    have ha' := fun j hj => ha j (mem_insert_of_mem hj)
    have hb' := fun j hj => hb j (mem_insert_of_mem hj)
    have hc' := fun j hj => hc j (mem_insert_of_mem hj)
    have hd' := fun j hj => hd j (mem_insert_of_mem hj)
    have hab' := fun j hj => hab j (mem_insert_of_mem hj)
    have hac' := fun j hj => hac j (mem_insert_of_mem hj)
    have hbd' := fun j hj => hbd j (mem_insert_of_mem hj)
    have hcd' := fun j hj => hcd j (mem_insert_of_mem hj)
    have hm' := fun j hj => hm j (mem_insert_of_mem hj)
    have hh := ih ha' hb' hc' hd' hab' hac' hbd' hcd' hm'
    let u := ∏ j∈s,a j
    let v := ∏ j∈s,b j
    let w := ∏ j∈s,c j
    let z := ∏ j∈s,d j
    have hu : 0≤u ∧ u≤1 := ⟨prod_nonneg fun j hj=>(ha' j hj).1,
      prod_le_one (fun j hj=>(ha' j hj).1) (fun j hj=>(ha' j hj).2)⟩
    have hvw : |u-w| ≤ (s.card:ℝ)*A := abs_prod_sub_prod_le s a c A hA ha' hc' hac'
    have huv : |u-v| ≤ (s.card:ℝ)*A := abs_prod_sub_prod_le s a b A hA ha' hb' hab'
    rw [prod_insert hi,prod_insert hi,prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    change |(a i*u-b i*v)-(c i*w-d i*z)| ≤ _
    rw [show (a i*u-b i*v)-(c i*w-d i*z) =
      ((a i-b i)-(c i-d i))*u+(c i-d i)*(u-w)+(b i-d i)*(u-v)+d i*((u-v)-(w-z)) by ring]
    have h₁ := mul_le_mul (hm i (mem_insert_self i s)) hu.2 hu.1 hH
    have h₂ := mul_le_mul (hcd i (mem_insert_self i s)) hvw (abs_nonneg _) hA
    have h₃ := mul_le_mul (hbd i (mem_insert_self i s)) huv (abs_nonneg _) hA
    have h₄ := mul_le_mul dd.2 hh (abs_nonneg _) zero_le_one
    calc
      _ ≤ |((a i-b i)-(c i-d i))*u|+|(c i-d i)*(u-w)|+
          |(b i-d i)*(u-v)|+|d i*((u-v)-(w-z))| := by
        linarith only [abs_add_le (((a i-b i)-(c i-d i))*u) ((c i-d i)*(u-w)),
          abs_add_le (((a i-b i)-(c i-d i))*u+(c i-d i)*(u-w)) ((b i-d i)*(u-v)),
          abs_add_le (((a i-b i)-(c i-d i))*u+(c i-d i)*(u-w)+(b i-d i)*(u-v))
            (d i*((u-v)-(w-z)))]
      _ ≤ H*1+A*((s.card:ℝ)*A)+A*((s.card:ℝ)*A)+1*((s.card:ℝ)*H+(s.card:ℝ)^2*A^2) := by
        rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hu.1,abs_of_nonneg dd.1]
        exact add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
      _ ≤ _ := by nlinarith [sq_nonneg A]
end Product

namespace Box
variable (U : Box 3)

/-- The two factors `η((xᵢ-bᵢ)/ρ)` and `η((bᵢ+n-xᵢ)/ρ)`,
with `η(t) = smoothTransition (t-2)`. -/
noncomputable def cutoffArg (ρ : ℝ) (x : Site 3) (j : Fin 3 × Bool) : ℝ :=
  (if j.2 then (x j.1 : ℝ) - U.corner j.1 else
    U.corner j.1 + U.size j.1 - (x j.1 : ℝ)) / ρ - 2

noncomputable def cubeCutoff (ρ : ℝ) (x : Site 3) : ℝ :=
  ∏ j : Fin 3 × Bool, smooth (U.cutoffArg ρ x j)

theorem cubeCutoff_nonneg (ρ : ℝ) (x : Site 3) : 0≤U.cubeCutoff ρ x :=
  Finset.prod_nonneg fun _ _=>Real.smoothTransition.nonneg _

theorem cubeCutoff_le_one (ρ : ℝ) (x : Site 3) : U.cubeCutoff ρ x≤1 :=
  Finset.prod_le_one (fun _ _=>Real.smoothTransition.nonneg _) (fun _ _=>Real.smoothTransition.le_one _)

theorem cubeCutoff_nonzero_interior (ρ : ℝ) (hρ : 1≤ρ) (x : Site 3)
    (hx : U.cubeCutoff ρ x≠0) :
    ∀ i, U.corner i+1<x i ∧ x i+2<U.corner i+U.size i := by
  have hp : 0<ρ := by linarith
  have harg (j : Fin 3 × Bool) : 0<U.cutoffArg ρ x j := by
    by_contra! h
    exact hx (Finset.prod_eq_zero (Finset.mem_univ j) (Real.smoothTransition.zero_of_nonpos h))
  intro i
  have h₁ := harg (i,true)
  have h₂ := harg (i,false)
  simp only [cutoffArg, if_true, if_false, Bool.false_eq_true] at h₁ h₂
  have hh₁ : 2*ρ < (x i:ℝ)-(U.corner i:ℝ) := (lt_div_iff₀ hp).mp (sub_pos.mp h₁)
  have hh₂ : 2*ρ < (U.corner i:ℝ)+(U.size i:ℝ)-(x i:ℝ) := (lt_div_iff₀ hp).mp (sub_pos.mp h₂)
  constructor
  · exact_mod_cast (show (U.corner i:ℝ)+1<(x i:ℝ) by linarith)
  · exact_mod_cast (show (x i:ℝ)+2<(U.corner i:ℝ)+(U.size i:ℝ) by linarith)

theorem cubeCutoff_eq_one (ρ : ℕ) (hρ : 0<ρ) (x : Site 3)
    (hx : ∀ i, U.corner i+(3*ρ:ℕ)≤x i ∧ x i+(3*ρ:ℕ)≤U.corner i+U.size i) :
    U.cubeCutoff ρ x=1 := by
  have hp : 0<(ρ:ℝ) := by exact_mod_cast hρ
  apply Finset.prod_eq_one
  intro j _
  apply Real.smoothTransition.one_of_one_le
  rcases j with ⟨i,b⟩
  have h₁ : (U.corner i:ℝ)+3*(ρ:ℝ)≤(x i:ℝ) := by exact_mod_cast (hx i).1
  have h₂ : (x i:ℝ)+3*(ρ:ℝ)≤(U.corner i:ℝ)+(U.size i:ℝ) := by exact_mod_cast (hx i).2
  cases b <;> simp only [cutoffArg,Bool.false_eq_true,if_false,if_true] <;>
    apply le_sub_iff_add_le.mpr <;> apply (le_div_iff₀ hp).mpr <;> linarith

theorem cutoffArg_add (ρ : ℝ) (x z : Site 3) (l : Fin 3 × Bool) :
    U.cutoffArg ρ (x+z) l = U.cutoffArg ρ x l +
      (if l.2 then (z l.1:ℝ) else -(z l.1:ℝ))/ρ := by
  rcases l with ⟨j,b⟩
  cases b <;> simp [cutoffArg,Pi.add_apply,add_div,sub_div] <;> ring

theorem cutoffArg_step_abs_le (ρ : ℝ) (hρ : 0<ρ) (z : Site 3)
    (hz : ∀ j, |(z j:ℝ)|≤1) (l : Fin 3 × Bool) :
    |(if l.2 then (z l.1:ℝ) else -(z l.1:ℝ))/ρ| ≤ 1/ρ := by
  rw [abs_div,abs_of_pos hρ]
  apply div_le_div_of_nonneg_right _ hρ.le
  cases l.2 <;> simpa using hz l.1

theorem abs_unit_apply_le_one (j k : Fin 3) : |(unit j k:ℝ)|≤1 := by
  by_cases h : k=j
  · subst k; simp [unit_self]
  · simp [unit_of_ne h]

theorem exists_cubeCutoff_difference_bounds :
    ∃ C : ℝ, 0≤C ∧ ∀ (U : Box 3) (ρ : ℝ), 0<ρ → ∀ x : Site 3,
      (∀ j, |U.cubeCutoff ρ (x-unit j)-U.cubeCutoff ρ x|≤C/ρ) ∧
      (∀ k, |U.cubeCutoff ρ (x+unit k)-U.cubeCutoff ρ x|≤C/ρ) ∧
      (∀ j k, |(U.cubeCutoff ρ (x+unit k-unit j)-U.cubeCutoff ρ (x+unit k))-
        (U.cubeCutoff ρ (x-unit j)-U.cubeCutoff ρ x)|≤C/ρ^2) := by
  obtain ⟨L,hL,h₁,h₂⟩ := exists_smoothTransition_difference_bounds
  let C := 6*L+36*L^2
  have hL₀ : 0≤L := by linarith
  refine ⟨C,by positivity,fun U ρ hρ x=>?_⟩
  have hA : 0≤L/ρ := by positivity
  have hH : 0≤L/ρ^2 := by positivity
  have hfactor (x z : Site 3) (hz : ∀ j, |(z j:ℝ)|≤1) (l : Fin 3 × Bool) :
      |smooth (U.cutoffArg ρ (x+z) l)-smooth (U.cutoffArg ρ x l)|≤L/ρ := by
    refine (h₁ _ _).trans ?_
    rw [U.cutoffArg_add,add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_left (cutoffArg_step_abs_le ρ hρ z hz l) hL₀).trans_eq (by ring)
  have hrange (x : Site 3) (l : Fin 3 × Bool) :
      0≤smooth (U.cutoffArg ρ x l) ∧ smooth (U.cutoffArg ρ x l)≤1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hstep (x z : Site 3) (hz : ∀ j, |(z j:ℝ)|≤1) :
      |U.cubeCutoff ρ (x+z)-U.cubeCutoff ρ x|≤6*(L/ρ) := by
    have h := abs_prod_sub_prod_le (univ : Finset (Fin 3 × Bool))
      (fun l=>smooth (U.cutoffArg ρ (x+z) l)) (fun l=>smooth (U.cutoffArg ρ x l)) _
      hA (fun l _=>hrange _ _) (fun l _=>hrange _ _) (fun l _=>hfactor x z hz l)
    simpa [cubeCutoff] using h
  have hn (j : Fin 3) : ∀ k, |((-unit j) k:ℝ)|≤1 := by
    intro k; simpa [Pi.neg_apply] using abs_unit_apply_le_one j k
  have hC₁ : 6*(L/ρ)≤C/ρ := by
    rw [show 6*(L/ρ)=6*L/ρ by ring]
    exact div_le_div_of_nonneg_right (by dsimp [C]; nlinarith [sq_nonneg L]) hρ.le
  refine ⟨fun j=> (by simpa [sub_eq_add_neg] using (hstep x (-unit j) (hn j)).trans hC₁),
    fun k=> (hstep x (unit k) (abs_unit_apply_le_one k)).trans hC₁,fun j k=>?_⟩
  let z := -unit j
  let y := unit k
  have hz := hn j
  have hy := abs_unit_apply_le_one k
  have hmix (l : Fin 3 × Bool) :
      |(smooth (U.cutoffArg ρ (x+y+z) l)-smooth (U.cutoffArg ρ (x+y) l))-
        (smooth (U.cutoffArg ρ (x+z) l)-smooth (U.cutoffArg ρ x l))|≤L/ρ^2 := by
    let a := (if l.2 then (z l.1:ℝ) else -(z l.1:ℝ))/ρ
    let b := (if l.2 then (y l.1:ℝ) else -(y l.1:ℝ))/ρ
    simp only [U.cutoffArg_add]
    refine (h₂ (U.cutoffArg ρ x l) a b).trans ?_
    have ha : |a|≤1/ρ := cutoffArg_step_abs_le ρ hρ z hz l
    have hb : |b|≤1/ρ := cutoffArg_step_abs_le ρ hρ y hy l
    calc
      _ ≤ L*(1/ρ)*(1/ρ) := mul_le_mul (mul_le_mul_of_nonneg_left ha hL₀) hb (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hh := abs_prod_mixed_sub_le (univ : Finset (Fin 3 × Bool))
    (fun l=>smooth (U.cutoffArg ρ (x+y+z) l)) (fun l=>smooth (U.cutoffArg ρ (x+y) l))
    (fun l=>smooth (U.cutoffArg ρ (x+z) l)) (fun l=>smooth (U.cutoffArg ρ x l))
    _ _ hA hH (fun l _=>hrange _ _) (fun l _=>hrange _ _) (fun l _=>hrange _ _) (fun l _=>hrange _ _)
    (fun l _=>hfactor (x+y) z hz l)
    (fun l _=>by rw [show x+y+z=x+z+y by abel]; exact hfactor (x+z) y hy l)
    (fun l _=>hfactor x y hy l) (fun l _=>hfactor x z hz l) (fun l _=>hmix l)
  have hh' : |(U.cubeCutoff ρ (x+y+z)-U.cubeCutoff ρ (x+y))-
      (U.cubeCutoff ρ (x+z)-U.cubeCutoff ρ x)|≤6*(L/ρ^2)+6^2*(L/ρ)^2 := by
    simpa [cubeCutoff] using hh
  rw [show C/ρ^2=6*(L/ρ^2)+6^2*(L/ρ)^2 by dsimp [C]; ring]
  simpa [y,z,sub_eq_add_neg] using hh'

end Box
end OrientedLines.Discrete
