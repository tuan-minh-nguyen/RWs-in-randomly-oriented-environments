module

public import OrientedLines.Analysis.PerturbationCalculus
import OrientedLines.Analysis.LoomisWhitney

/-! # Product derivative estimates in Proposition 3.1 -/

@[expose] public section

namespace OrientedLines.Analysis
open Finset
/-- The first four derivative functions of a product of finitely many factors.
The input at order zero is the factor itself. -/
noncomputable def productDeriv (fs : List (ℕ → ℝ → ℝ)) (n : ℕ) (t : ℝ) : ℝ :=
  match fs with
  | [] => if n=0 then 1 else 0
  | f::gs => if n=0 then f 0 t*productDeriv gs 0 t
    else if n=1 then f 1 t*productDeriv gs 0 t+f 0 t*productDeriv gs 1 t
    else if n=2 then f 2 t*productDeriv gs 0 t+2*f 1 t*productDeriv gs 1 t+f 0 t*productDeriv gs 2 t
    else f 3 t*productDeriv gs 0 t+3*f 2 t*productDeriv gs 1 t+
      3*f 1 t*productDeriv gs 2 t+f 0 t*productDeriv gs 3 t

theorem productDeriv_zero (fs : List (ℕ → ℝ → ℝ)) (t : ℝ) :
    productDeriv fs 0 t = (fs.map fun f => f 0 t).prod := by
  induction fs with
  | nil => simp [productDeriv]
  | cons f gs ih => simp [productDeriv,ih]

theorem hasDerivAt_productDeriv (fs : List (ℕ → ℝ → ℝ))
    (h : ∀ f ∈ fs, ∀ n < 3, ∀ t, HasDerivAt (f n) (f (n+1) t) t)
    (n : ℕ) (hn : n<3) (t : ℝ) :
    HasDerivAt (productDeriv fs n) (productDeriv fs (n+1) t) t := by
  induction fs generalizing n with
  | nil =>
    interval_cases n <;> simp [productDeriv] <;> apply hasDerivAt_const
  | cons f fs ih =>
    have hf := h f (by simp)
    have hg := ih (fun g hg => h g (by simp [hg]))
    have hf0 := hf 0 (by decide) t
    have hf1 := hf 1 (by decide) t
    have hf2 := hf 2 (by decide) t
    have hg0 := hg 0 (by decide)
    have hg1 := hg 1 (by decide)
    have hg2 := hg 2 (by decide)
    interval_cases n
    · exact hf0.mul hg0
    · have hh := (hf1.mul hg0).add (hf0.mul hg1)
      refine hh.congr_deriv ?_
      change f 2 t*productDeriv fs 0 t+f 1 t*productDeriv fs 1 t+
        (f 1 t*productDeriv fs 1 t+f 0 t*productDeriv fs 2 t) =
        f 2 t*productDeriv fs 0 t+2*f 1 t*productDeriv fs 1 t+f 0 t*productDeriv fs 2 t
      ring
    · have hh := ((hf2.mul hg0).add ((hf1.const_mul 2).mul hg1)).add (hf0.mul hg2)
      refine hh.congr_deriv ?_
      change f 3 t*productDeriv fs 0 t+f 2 t*productDeriv fs 1 t+
        (2*f 2 t*productDeriv fs 1 t+2*f 1 t*productDeriv fs 2 t)+
        (f 1 t*productDeriv fs 2 t+f 0 t*productDeriv fs 3 t) =
        f 3 t*productDeriv fs 0 t+3*f 2 t*productDeriv fs 1 t+
        3*f 1 t*productDeriv fs 2 t+f 0 t*productDeriv fs 3 t
      ring

theorem iteratedDeriv_productDeriv (fs : List (ℕ → ℝ → ℝ))
    (h : ∀ f ∈ fs, ∀ n < 3, ∀ t, HasDerivAt (f n) (f (n+1) t) t)
    {n : ℕ} (hn : n ≤ 3) :
    iteratedDeriv n (productDeriv fs 0) = productDeriv fs n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih (by omega)]
    funext t
    exact (hasDerivAt_productDeriv fs h n (by omega) t).deriv

/-- Uniform bounds on pointwise zeroth derivatives, the squared first derivative
sum, and the sums of absolute second and third derivatives. -/
def DerivativeSumBound {ι : Type*} (S : Finset ι) (D : ι → ℕ → ℝ) (M : ℝ) : Prop :=
  (∀ b ∈ S, |D b 0| ≤ M) ∧
  (∑ b ∈ S, |D b 1|^2) ≤ M^2 ∧
  (∑ b ∈ S, |D b 2|) ≤ M ∧
  (∑ b ∈ S, |D b 3|) ≤ M

theorem DerivativeSumBound.first_le {ι : Type*} {S : Finset ι} {D : ι → ℕ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (h : DerivativeSumBound S D M) {b : ι} (hb : b ∈ S) :
    |D b 1| ≤ M := by
  have h' := (Finset.single_le_sum (f:=fun c => |D c 1|^2) (fun _ _ => sq_nonneg _) hb).trans h.2.1
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hM h'

/-- The mixed product of two first derivatives is controlled by the two squared sums. -/
theorem sum_first_mul_first_le {ι : Type*} {S : Finset ι} {D E : ι → ℕ → ℝ}
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hD : DerivativeSumBound S D M) (hE : DerivativeSumBound S E N) :
    ∑ b ∈ S, |D b 1| * |E b 1| ≤ M*N := by
  have h := sum_mul_le_sqrt_mul_sqrt S (fun b => |D b 1|) (fun b => |E b 1|)
    (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
  refine h.trans ?_
  rw [← Real.sqrt_sq hM,← Real.sqrt_sq hN]
  exact mul_le_mul (Real.sqrt_le_sqrt hD.2.1) (Real.sqrt_le_sqrt hE.2.1)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The binomial formulas for a two-factor product at orders zero through three. -/
noncomputable def mulDerivatives {ι : Type*} (D E : ι → ℕ → ℝ) (b : ι) (n : ℕ) : ℝ :=
  if n=0 then D b 0*E b 0
  else if n=1 then D b 1*E b 0+D b 0*E b 1
  else if n=2 then D b 2*E b 0+2*D b 1*E b 1+D b 0*E b 2
  else D b 3*E b 0+3*D b 2*E b 1+3*D b 1*E b 2+D b 0*E b 3

theorem DerivativeSumBound.mul {ι : Type*} {S : Finset ι} {D E : ι → ℕ → ℝ}
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hD : DerivativeSumBound S D M) (hE : DerivativeSumBound S E N) :
    DerivativeSumBound S (mulDerivatives D E) (8*M*N) := by
  have hMN : 0 ≤ M*N := mul_nonneg hM hN
  have h0D := hD.1
  have h0E := hE.1
  have h1D (b : ι) (hb : b ∈ S) := hD.first_le hM hb
  have h1E (b : ι) (hb : b ∈ S) := hE.first_le hN hb
  constructor
  · intro b hb
    simp only [mulDerivatives,if_true,abs_mul]
    exact (mul_le_mul (h0D b hb) (h0E b hb) (abs_nonneg _) hM).trans (by nlinarith)
  constructor
  · have hpoint (b : ι) (hb : b∈S) :
        |mulDerivatives D E b 1|^2 ≤ 2*N^2*|D b 1|^2+2*M^2*|E b 1|^2 := by
      simp only [mulDerivatives,show (1:ℕ) ≠ 0 by decide,if_false,if_true]
      calc
        _ ≤ (|D b 1*E b 0|+|D b 0*E b 1|)^2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 2
        _ ≤ 2*|D b 1*E b 0|^2+2*|D b 0*E b 1|^2 := by
          nlinarith only [sq_nonneg (|D b 1*E b 0|-|D b 0*E b 1|)]
        _ = 2*|E b 0|^2*|D b 1|^2+2*|D b 0|^2*|E b 1|^2 := by simp only [abs_mul]; ring
        _ ≤ _ := by gcongr <;> [exact h0E b hb; exact h0D b hb]
    calc
      _ ≤ ∑ b∈S, (2*N^2*|D b 1|^2+2*M^2*|E b 1|^2) := Finset.sum_le_sum hpoint
      _ = 2*N^2*(∑ b∈S, |D b 1|^2)+2*M^2*(∑ b∈S, |E b 1|^2) := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      _ ≤ 2*N^2*M^2+2*M^2*N^2 := by gcongr <;> [exact hD.2.1; exact hE.2.1]
      _ ≤ _ := by nlinarith only [sq_nonneg (M*N)]
  constructor
  · have hpoint (b : ι) (hb : b∈S) :
        |mulDerivatives D E b 2| ≤ N*|D b 2|+2*(|D b 1| * |E b 1|)+M*|E b 2| := by
      simp only [mulDerivatives,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,if_false,if_true]
      calc
        _ ≤ |D b 2*E b 0+2*D b 1*E b 1|+|D b 0*E b 2| := abs_add_le _ _
        _ ≤ |D b 2*E b 0|+|2*D b 1*E b 1|+|D b 0*E b 2| := add_le_add_left (abs_add_le _ _) _
        _ ≤ _ := by
          simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
          rw [mul_comm |D b 2|,mul_assoc 2]
          gcongr <;> [exact h0E b hb; exact h0D b hb]
    calc
      _ ≤ ∑ b∈S, (N*|D b 2|+2*(|D b 1| * |E b 1|)+M*|E b 2|) := Finset.sum_le_sum hpoint
      _ = N*(∑ b∈S, |D b 2|)+2*(∑ b∈S, |D b 1| * |E b 1|)+M*(∑ b∈S, |E b 2|) := by simp only [Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ N*M+2*(M*N)+M*N := by gcongr <;> [exact hD.2.2.1; exact sum_first_mul_first_le hM hN hD hE; exact hE.2.2.1]
      _ ≤ _ := by nlinarith
  · have hpoint (b : ι) (hb : b∈S) :
        |mulDerivatives D E b 3| ≤ N*|D b 3|+3*N*|D b 2|+3*M*|E b 2|+M*|E b 3| := by
      simp only [mulDerivatives,show (3:ℕ) ≠ 0 by decide,show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,if_false]
      calc
        _ ≤ |D b 3*E b 0+3*D b 2*E b 1+3*D b 1*E b 2|+|D b 0*E b 3| := abs_add_le _ _
        _ ≤ |D b 3*E b 0+3*D b 2*E b 1|+|3*D b 1*E b 2|+|D b 0*E b 3| :=
          add_le_add_left (abs_add_le _ _) _
        _ ≤ |D b 3*E b 0|+|3*D b 2*E b 1|+|3*D b 1*E b 2|+|D b 0*E b 3| :=
          add_le_add_left (add_le_add_left (abs_add_le _ _) _) _
        _ = |E b 0| * |D b 3|+3*|E b 1| * |D b 2|+3*|D b 1| * |E b 2|+|D b 0| * |E b 3| := by
          simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
          ring
        _ ≤ _ := by gcongr <;> [exact h0E b hb;exact h1E b hb;exact h1D b hb;exact h0D b hb]
    calc
      _ ≤ ∑ b∈S, (N*|D b 3|+3*N*|D b 2|+3*M*|E b 2|+M*|E b 3|) := Finset.sum_le_sum hpoint
      _ = N*(∑ b∈S, |D b 3|)+3*N*(∑ b∈S, |D b 2|)+3*M*(∑ b∈S, |E b 2|)+M*(∑ b∈S, |E b 3|) := by simp only [Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ N*M+3*N*M+3*M*N+M*N := by gcongr <;> [exact hD.2.2.2; exact hD.2.2.1; exact hE.2.2.1; exact hE.2.2.2]
      _ = _ := by ring

end OrientedLines.Analysis
namespace OrientedLines.Analysis

theorem productDeriv_sum_bound {ι : Type*} (S : Finset ι)
    (fs : List (ι → ℕ → ℝ → ℝ)) (s : ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ f ∈ fs, DerivativeSumBound S (fun b n => f b n (s b)) M) :
    DerivativeSumBound S (fun b n => productDeriv (fs.map fun f => f b) n (s b))
      ((8*M)^fs.length) := by
  induction fs with
  | nil =>
    simp [DerivativeSumBound,productDeriv]
  | cons f fs ih =>
    have hf := h f (by simp)
    have hg := ih (fun g hg => h g (by simp [hg]))
    have hh := DerivativeSumBound.mul hM (by positivity : 0 ≤ (8*M)^fs.length) hf hg
    have heq : (fun b n => productDeriv ((f::fs).map fun f => f b) n (s b)) =
        mulDerivatives (fun b n => f b n (s b)) (fun b n => productDeriv (fs.map fun f => f b) n (s b)) := by
      funext b n
      simp only [List.map_cons,productDeriv,mulDerivatives]
    rw [heq]
    simpa only [List.length_cons,pow_succ,mul_comm ((8*M)^fs.length) (8*M)] using hh

end OrientedLines.Analysis
namespace OrientedLines.Analysis
open RealInnerProductSpace ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]

/-- The zeroth derivative bound follows by testing the perturbed minimum at the
original minimizer. -/
theorem abs_pertEnergy_zero_le (V : Submodule ℝ H) (L : H →L[ℝ] H) (Y : H)
    (hL : ∀ x, L (L x)=0) (hY : ∀ v : V, ⟪Y,(v:H)⟫ = 0)
    {s C : ℝ} (hs : |s| ≤ 2) (_hC : 0 ≤ C) (hLC : ‖L‖ ≤ C) :
    |pertEnergyDeriv V L Y 0 s| ≤ (1+2*C)^2*‖Y‖^2 := by
  obtain ⟨w,hw,hmin⟩ := exists_pertEnergyDeriv_minimizer V L hL Y hY s
  have hn : 0 ≤ pertEnergyDeriv V L Y 0 s := hw ▸ sq_nonneg _
  rw [abs_of_nonneg hn]
  have h := hmin 0
  simp only [Submodule.coe_zero,add_zero] at h
  refine h.trans ?_
  have hb : ‖Y+s • L Y‖ ≤ (1+2*C)*‖Y‖ := by
    calc
      _ ≤ ‖Y‖+‖s • L Y‖ := norm_add_le _ _
      _ = ‖Y‖+|s| * ‖L Y‖ := by rw [norm_smul,Real.norm_eq_abs]
      _ ≤ ‖Y‖+2*(C*‖Y‖) := by
        gcongr
        exact (L.le_opNorm Y).trans (mul_le_mul_of_nonneg_right hLC (norm_nonneg _))
      _ = _ := by ring
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by ring)

/-- The single-factor derivative sum bounds under (Lb). -/
theorem pertEnergy_derivativeSumBound {ι : Type*} (S : Finset ι)
    (V : Submodule ℝ H) (L : ι → H →L[ℝ] H) (Y : H)
    (hY : ∀ v : V, ⟪Y,(v:H)⟫ = 0)
    (hL : ∀ b x, L b (L b x) = 0) {C B E : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hE : ‖Y‖^2 ≤ E)
    (hbound : ∀ b ∈ S, ‖L b‖ ≤ C)
    (hsum : ∑ b∈S, (‖L b Y‖^2+‖(adjoint (L b)) Y‖^2) ≤ B*‖Y‖^2)
    (s : ι → ℝ) (hs : ∀ b ∈ S, |s b| ≤ 2) :
    DerivativeSumBound S (fun b n => pertEnergyDeriv V (L b) Y n (s b))
      ((1+(1+2*C)^2+2596*(1+2*C)^16*B+(2*1298^2)*(1+2*C)^34*B)*E) := by
  let K := 1+(1+2*C)^2+2596*(1+2*C)^16*B+(2*1298^2)*(1+2*C)^34*B
  have hE0 : 0 ≤ E := (sq_nonneg _).trans hE
  have hA : 0 ≤ 2596*(1+2*C)^16*B := by positivity
  have hD : 0 ≤ (2*1298^2)*(1+2*C)^34*B := by positivity
  have hK : 1 ≤ K := by dsimp [K]; linarith only [hA,hD,sq_nonneg (1+2*C)]
  have hKA : 2596*(1+2*C)^16*B ≤ K := by dsimp [K]; linarith only [hD,sq_nonneg (1+2*C)]
  have hKD : (2*1298^2)*(1+2*C)^34*B ≤ K := by dsimp [K]; linarith only [hA,sq_nonneg (1+2*C)]
  have hK0 : (1+2*C)^2 ≤ K := by dsimp [K]; linarith only [hA,hD]
  change DerivativeSumBound S _ (K*E)
  constructor
  · intro b hb
    exact (abs_pertEnergy_zero_le V (L b) Y (hL b) hY (hs b hb) hC (hbound b hb)).trans
      (mul_le_mul hK0 hE (sq_nonneg _) (by linarith))
  constructor
  · have h := sum_sq_pertEnergy_first_le S V L Y hL C B hC hbound hsum s hs
    simp_rw [show ∀ b, deriv (pertEnergyDeriv V (L b) Y 0) (s b) = pertEnergyDeriv V (L b) Y 1 (s b)
      from fun b => (hasDerivAt_pertEnergyDeriv V (L b) Y (hL b) 0 (by decide) (s b)).deriv] at h
    refine h.trans ?_
    have hEsq : ‖Y‖^4 ≤ E^2 := by
      rw [show ‖Y‖^4 = (‖Y‖^2)^2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) hE 2
    have hKDsq : (2*1298^2)*(1+2*C)^34*B ≤ K^2 := hKD.trans (by nlinarith)
    calc
      _ = ((2*1298^2)*(1+2*C)^34*B)*‖Y‖^4 := by ring
      _ ≤ K^2*E^2 := mul_le_mul hKDsq hEsq (by positivity) (sq_nonneg _)
      _ = _ := by ring
  have hsum' (n : ℕ) (hn : 2≤n) (hn' : n≤3) :
      ∑ b∈S, |pertEnergyDeriv V (L b) Y n (s b)| ≤ K*E := by
    have h := sum_abs_pertEnergy_derivs_le S V L Y hL C B hC hbound hsum n hn hn' s hs
    simp_rw [iteratedDeriv_pertEnergy_eq V _ Y (hL _) n hn'] at h
    refine h.trans ?_
    calc
      _ = (2596*(1+2*C)^16*B)*‖Y‖^2 := by ring
      _ ≤ _ := mul_le_mul hKA hE (sq_nonneg _) (by linarith)
  exact ⟨hsum' 2 (by decide) (by decide),hsum' 3 (by decide) (by decide)⟩

end OrientedLines.Analysis
namespace OrientedLines.Analysis
open RealInnerProductSpace ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]

/-- The joint derivative estimates of Proposition 3.1, Step 1, for the actual
finite product of perturbed minima. The bound is independent of the number of
stream variables and of the dimension of the affine response spaces. -/
theorem pertEnergy_product_derivativeSumBound {ι α : Type*} (S : Finset ι) (js : List α)
    (V : α → Submodule ℝ H) (L : α → ι → H →L[ℝ] H) (Y : α → H)
    (hY : ∀ j ∈ js, ∀ v : V j, ⟪Y j,(v:H)⟫ = 0)
    (hL : ∀ j ∈ js, ∀ b x, L j b (L j b x) = 0) {C B E : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hE0 : 0 ≤ E) (hE : ∀ j ∈ js, ‖Y j‖^2 ≤ E)
    (hbound : ∀ j ∈ js, ∀ b ∈ S, ‖L j b‖ ≤ C)
    (hsum : ∀ j ∈ js, ∑ b∈S, (‖L j b (Y j)‖^2+‖(adjoint (L j b)) (Y j)‖^2) ≤ B*‖Y j‖^2)
    (s : ι → ℝ) (hs : ∀ b ∈ S, |s b| ≤ 2) :
    let M := (1+(1+2*C)^2+2596*(1+2*C)^16*B+(2*1298^2)*(1+2*C)^34*B)*E
    let F := fun b t => (js.map fun j => pertEnergyDeriv (V j) (L j b) (Y j) 0 t).prod
    DerivativeSumBound S (fun b n => iteratedDeriv n (F b) (s b)) ((8*M)^js.length) := by
  dsimp only
  let M := (1+(1+2*C)^2+2596*(1+2*C)^16*B+(2*1298^2)*(1+2*C)^34*B)*E
  let fs := js.map (fun j b n t => pertEnergyDeriv (V j) (L j b) (Y j) n t)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hf : ∀ f ∈ fs, DerivativeSumBound S (fun b n => f b n (s b)) M := by
    intro f hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    exact pertEnergy_derivativeSumBound S (V j) (L j) (Y j) (hY j hj) (hL j hj)
      hC hB (hE j hj) (hbound j hj) (hsum j hj) s hs
  have hprod := productDeriv_sum_bound S fs s hM hf
  have hder (b : ι) (n : ℕ) (hn : n≤3) :
      iteratedDeriv n (fun t => (js.map fun j => pertEnergyDeriv (V j) (L j b) (Y j) 0 t).prod) (s b) =
        productDeriv (fs.map fun f => f b) n (s b) := by
    let gs := fs.map fun f => f b
    have h : ∀ f ∈ gs, ∀ n<3, ∀ t, HasDerivAt (f n) (f (n+1) t) t := by
      intro f hf n hn t
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
      exact hasDerivAt_pertEnergyDeriv (V j) (L j b) (Y j) (hL j hj b) n hn t
    have hz : productDeriv gs 0 = fun t => (js.map fun j => pertEnergyDeriv (V j) (L j b) (Y j) 0 t).prod := by
      funext t
      rw [productDeriv_zero]
      simp [gs,fs,List.map_map,Function.comp_def]
    rw [← hz,iteratedDeriv_productDeriv gs h hn]
  have hz0 : fs.length = js.length := by simp [fs]
  rw [hz0] at hprod
  change DerivativeSumBound S _ ((8*M)^js.length)
  unfold DerivativeSumBound at *
  simp_rw [hder _ 0 (by decide), hder _ 1 (by decide), hder _ 2 (by decide), hder _ 3 (by decide)]
  exact hprod
end OrientedLines.Analysis

namespace OrientedLines.Analysis
open Set Finset

/-- A sum bound uniform over independent changes of each coordinate also bounds
the sum of the individual suprema. -/
theorem sum_csSup_le_of_forall_selection {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (C : ℝ)
    (h : ∀ s : ι → ℝ, (∀ b∈S, |s b| ≤ 2) → ∑ b∈S, f b (s b) ≤ C) :
    ∑ b∈S, sSup (f b '' Icc (-2:ℝ) 2) ≤ C := by
  classical
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / ((S.card:ℝ)+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hex (b : ι) : ∃ t ∈ Icc (-2:ℝ) 2,
      sSup (f b '' Icc (-2:ℝ) 2) - δ < f b t := by
    have hne : (f b '' Icc (-2:ℝ) 2).Nonempty := ⟨f b 0,⟨0,by norm_num,rfl⟩⟩
    obtain ⟨x,⟨t,ht,rfl⟩,hx⟩ := exists_lt_of_lt_csSup hne
      (show sSup (f b '' Icc (-2:ℝ) 2)-δ < sSup (f b '' Icc (-2:ℝ) 2) by linarith)
    exact ⟨t,ht,hx⟩
  choose s hs hsup using hex
  have hsel := h s fun b _ => abs_le.mpr (hs b)
  have hle : ∑ b∈S, sSup (f b '' Icc (-2:ℝ) 2) ≤ ∑ b∈S, (f b (s b)+δ) :=
    Finset.sum_le_sum fun b _ => by linarith only [hsup b]
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hle
  have hδC : (S.card:ℝ)*δ ≤ ε := by
    dsimp [δ]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [hε]
  linarith only [hle,hsel,hδC]

/-- The squared sum of first derivative suprema and the sums of second and third
derivative suprema in Step 1, for the actual products of perturbed minima. -/
theorem product_derivative_sup_sums {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℝ) (M : ℝ)
    (h : ∀ s : ι → ℝ, (∀ b∈S, |s b| ≤ 2) →
      DerivativeSumBound S (fun b n => iteratedDeriv n (F b) (s b)) M) :
    (∑ b∈S, sSup ((fun t => |deriv (F b) t|^2) '' Icc (-2:ℝ) 2)) ≤ M^2 ∧
    (∑ b∈S, sSup ((fun t => |iteratedDeriv 2 (F b) t|) '' Icc (-2:ℝ) 2)) ≤ M ∧
    (∑ b∈S, sSup ((fun t => |iteratedDeriv 3 (F b) t|) '' Icc (-2:ℝ) 2)) ≤ M := by
  constructor
  · apply sum_csSup_le_of_forall_selection
    intro s hs
    simpa [iteratedDeriv_one] using (h s hs).2.1
  constructor
  · apply sum_csSup_le_of_forall_selection
    intro s hs
    exact (h s hs).2.2.1
  · apply sum_csSup_le_of_forall_selection
    intro s hs
    exact (h s hs).2.2.2
end OrientedLines.Analysis
