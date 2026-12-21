module

public import OrientedLines.Model.CutoffMoments
public import OrientedLines.Model.DyadicDefect

/-! # The data and rough moments in Section 5 -/

@[expose] public section
open MeasureTheory Finset
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- The three families of data in the corrector estimates. -/
def CorrectorDatum (dfix : ℕ) (S : ℝ) (p q : Axis → ℝ) : Prop :=
  ((∑ j,p j^2) ≤ 4 ∧ (∀ j, dfix ≤ j.val → p j = 0) ∧ q = S • p) ∨
  (∃ i : Axis, p = (fun j => (Pi.single i (1:ℝ) : Axis → ℝ) j / Real.sqrt (lineWeights dfix S 1 j))
      ∧ q = 0) ∨
  (∃ i : Axis, p = 0 ∧ q = fun j => Real.sqrt (lineWeights dfix S 1 j) * (Pi.single i (1:ℝ) : Axis → ℝ) j)

/-- The normalized squared datum and the two absolute sums have the uniform bounds
needed in the estimates for the minimizing potentials. -/
theorem correctorDatum_bounds {dfix : ℕ} {S : ℝ} (hS : 1≤S)
    {p q : Axis → ℝ} (hP : CorrectorDatum dfix S p q) :
    let a := lineWeights dfix S 1
    (∑ j, (Real.sqrt (a j)*p j)^2) + (∑ j, (q j/Real.sqrt (a j))^2) ≤ 8*S ∧
    (∑ j, |p j|) ≤ 6 ∧ (∑ j, |q j|) ≤ 6*S := by
  dsimp only
  let a := lineWeights dfix S 1
  change (∑ j, (Real.sqrt (a j)*p j)^2) + (∑ j, (q j/Real.sqrt (a j))^2) ≤ 8*S ∧
    (∑ j, |p j|) ≤ 6 ∧ (∑ j, |q j|) ≤ 6*S
  have ha (j : Axis) : 1≤a j := by dsimp [a,lineWeights]; split <;> linarith
  have haS (j : Axis) : a j≤S := by dsimp [a,lineWeights]; split <;> linarith
  have ha0 (j : Axis) : 0<a j := by linarith only [ha j]
  have hroot (j : Axis) : 0<Real.sqrt (a j) := Real.sqrt_pos.2 (ha0 j)
  have hroot1 (j : Axis) : 1≤Real.sqrt (a j) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (ha j)
  have hrootS (j : Axis) : Real.sqrt (a j)≤S := by
    rw [← Real.sqrt_sq (by linarith : 0≤S)]
    exact Real.sqrt_le_sqrt ((haS j).trans (by nlinarith only [hS,sq_nonneg (S-1)]))
  have hsum (f : Axis→ℝ) (B : ℝ) (hb : ∀ j, |f j| ≤ B) : (∑ j, |f j|) ≤ 3*B :=
    (Finset.sum_le_sum fun j _=>hb j).trans_eq (by simp [Axis])
  rcases hP with ⟨hp,hfree,rfl⟩|⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
  · have hpa (j : Axis) : a j * p j^2 = S*p j^2 := by
      by_cases hj : j.val<dfix
      · simp [a,lineWeights,hj]
      · simp [hfree j (Nat.le_of_not_gt hj)]
    have hqa (j : Axis) : ((S • p) j / Real.sqrt (a j))^2 = S*p j^2 := by
      by_cases hj : j.val<dfix
      · simp only [Pi.smul_apply,smul_eq_mul,div_pow,mul_pow,a,lineWeights,if_pos hj,Real.sq_sqrt (show 0≤S by linarith)]
        field_simp [show S≠0 by linarith]
        <;> ring
      · simp [hfree j (Nat.le_of_not_gt hj)]
    have hpb (j : Axis) : |p j| ≤ 2 := by
      have hh := (Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>p j^2)
        (fun j _=>sq_nonneg (p j)) (Finset.mem_univ j)).trans hp
      apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
      rw [sq_abs]
      norm_num
      exact hh
    refine ⟨?_,by simpa only [show (3:ℝ)*2=6 by norm_num] using hsum p 2 hpb,?_⟩
    · have hsa (j : Axis) : (Real.sqrt (a j)*p j)^2=S*p j^2 := by rw [mul_pow,Real.sq_sqrt (ha0 j).le,hpa]
      simp_rw [hsa,hqa,← Finset.mul_sum]
      nlinarith only [mul_le_mul_of_nonneg_left hp (show 0≤S by linarith)]
    · convert hsum (S • p) (2*S) (fun j=>by
        rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by linarith : 0≤S)]
        nlinarith only [mul_le_mul_of_nonneg_left (hpb j) (show 0≤S by linarith)]) using 1 <;> ring
  · have he (j : Axis) : Real.sqrt (a j)*((Pi.single i (1:ℝ) : Axis → ℝ) j/Real.sqrt (a j)) = (Pi.single i 1 : Axis → ℝ) j := by
      field_simp [(hroot j).ne']
    have hnorm : (∑ j : Axis, ((Pi.single i (1:ℝ) : Axis → ℝ) j)^2)=1 := by
      rw [Finset.sum_eq_single i] <;> simp [Pi.single_apply]
    refine ⟨?_,?_,?_⟩
    · simp only [Pi.zero_apply,zero_div]
      change (∑ j, (Real.sqrt (a j)*((Pi.single i 1 : Axis→ℝ) j/Real.sqrt (a j)))^2) +
        (∑ _j : Axis, (0:ℝ)^2) ≤ 8*S
      simp only [he,hnorm,zero_pow (by decide : 2≠0),Finset.sum_const_zero,add_zero]
      linarith
    · have hb (j : Axis) : |(Pi.single i (1:ℝ) : Axis → ℝ) j / Real.sqrt (a j)| ≤ 2 := by
        rw [abs_div,abs_of_pos (hroot j),div_le_iff₀ (hroot j)]
        by_cases hj : j=i
        · subst j; simp; linarith only [hroot1 i]
        · simp [hj]
      simpa only [show (3:ℝ)*2=6 by norm_num] using hsum _ 2 hb
    · simp
      linarith
  · have he (j : Axis) : (Real.sqrt (a j)*(Pi.single i (1:ℝ) : Axis → ℝ) j)/Real.sqrt (a j) = (Pi.single i 1 : Axis → ℝ) j := by
      field_simp [(hroot j).ne']
    have hnorm : (∑ j : Axis, ((Pi.single i (1:ℝ) : Axis → ℝ) j)^2)=1 := by
      rw [Finset.sum_eq_single i] <;> simp [Pi.single_apply]
    refine ⟨?_,by simp,?_⟩
    · simp only [Pi.zero_apply,mul_zero]
      change (∑ _j : Axis, (0:ℝ)^2) +
        (∑ j, (Real.sqrt (a j)*(Pi.single i 1 : Axis→ℝ) j/Real.sqrt (a j))^2) ≤ 8*S
      simp only [he,hnorm,zero_pow (by decide : 2≠0),Finset.sum_const_zero,zero_add]
      linarith
    · have hb (j : Axis) : |Real.sqrt (a j)*(Pi.single i (1:ℝ) : Axis → ℝ) j| ≤ 2*S := by
        rw [abs_mul,abs_of_pos (hroot j)]
        by_cases hj : j=i
        · subst j; simp; linarith only [hrootS i,hS]
        · simp [hj]; linarith
      convert hsum _ (2*S) hb using 1 <;> ring

/-- The rate-one minimizing energy has moments of order S² for each corrector datum. -/
theorem corrector_energy_moments {dfix : ℕ} (hd : dfix=2∨dfix=3) (C : ℝ) (hC : 0<C)
    (U : Box 3) (l : ℕ) (hs : ∀ i, U.size i = 2^l) (S : ℝ) (hS : 1≤S)
    (hr : if dfix=2 then 1+Real.log ((2:ℝ)^l)≤C*S^(3/2:ℝ) else 1+Real.log ((2:ℝ)^l)≤C*S^2)
    (k : ℕ) (hk : 1≤k) (p q : Axis→ℝ) (hP : CorrectorDatum dfix S p q) :
    let m := dyadicMultipliers dfix (by linarith : 0<S) (by norm_num : (0:ℝ)<1) l
    let E := fun ω=>U.coarseForm (fun _ _ => 1) (multiplierPlaquette m ω) p q
    MemLp E k (environmentLaw dfix) ∧ lpNorm E k (environmentLaw dfix) ≤
      8*(2+2304*(Real.exp 2)^2*(2*Real.pi*(5*C)))*(k:ℝ)*S^2 := by
  dsimp only
  let a := lineWeights dfix S 1
  let m := dyadicMultipliers dfix (by linarith : 0<S) (by norm_num : (0:ℝ)<1) l
  let pn := fun j=>Real.sqrt (a j)*p j
  let qn := fun j=>q j/Real.sqrt (a j)
  have ha (j : Axis) : 0<a j := lineWeights_pos dfix (by linarith) (by norm_num) j
  have hsize : ∀ i, 0<U.size i := by intro i; rw [hs]; positivity
  have hR := log_cutoff_range (dfix:=dfix) (ν:=1) le_rfl hS (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=l)) hC.le
    (by simpa only [Real.sqrt_one,mul_one] using hr)
  rw [one_div,← inv_pow] at hR
  have hh := lpNorm_stationary_cutoff_normalized_coarseForm_le U hsize hd le_rfl hS
    (by positivity : 0≤5*C) (by positivity : 0<(2:ℝ)⁻¹^l) (pow_le_one₀ (by positivity) (by norm_num)) hR k hk pn qn
  dsimp only at hh
  change MemLp (fun ω=>U.coarseForm (fun _ _=>1) (multiplierPlaquette m ω)
    (fun j=>pn j/Real.sqrt (a j)) (fun j=>Real.sqrt (a j)*qn j)) k _ ∧
    lpNorm (fun ω=>U.coarseForm (fun _ _=>1) (multiplierPlaquette m ω)
      (fun j=>pn j/Real.sqrt (a j)) (fun j=>Real.sqrt (a j)*qn j)) k _ ≤ _ at hh
  have hp : (fun j=>pn j/Real.sqrt (a j)) = p := by
    funext j
    dsimp [pn]
    field_simp [(Real.sqrt_pos.2 (ha j)).ne']
  have hq : (fun j=>Real.sqrt (a j)*qn j) = q := by
    funext j
    dsimp [qn]
    field_simp [(Real.sqrt_pos.2 (ha j)).ne']
  rw [hp,hq] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  have h := (correctorDatum_bounds hS hP).1
  change (∑ j,pn j^2)+(∑ j,qn j^2)≤8*S at h
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤(2+2304*(Real.exp 2)^2*(2*Real.pi*(5*C)))*(k:ℝ)*S by positivity)]

end OrientedLines
