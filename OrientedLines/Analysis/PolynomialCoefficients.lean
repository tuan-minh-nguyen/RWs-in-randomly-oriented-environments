module

public import OrientedLines.Analysis.ResponseComparison

/-! # Absolute coefficients and degrees of multivariate polynomials -/

@[expose] public section
namespace OrientedLines.Analysis
open Finset MvPolynomial
variable {K : Type*} [DecidableEq K]

/-- Sum of the absolute coefficients. -/
noncomputable def coeffAbsSum (p : MvPolynomial K ℝ) : ℝ := ∑ d∈p.support,|p.coeff d|

theorem coeffAbsSum_nonneg (p : MvPolynomial K ℝ) : 0≤coeffAbsSum p :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem coeffAbsSum_eq_of_subset {p : MvPolynomial K ℝ} {s : Finset (K→₀ℕ)}
    (hs : p.support ⊆ s) : coeffAbsSum p = ∑ d∈s,|p.coeff d| := by
  unfold coeffAbsSum
  apply sum_subset hs
  intro d _ hd
  rw [MvPolynomial.notMem_support_iff.mp hd,abs_zero]

theorem coeffAbsSum_add_le (p q : MvPolynomial K ℝ) :
    coeffAbsSum (p+q)≤coeffAbsSum p+coeffAbsSum q := by
  rw [coeffAbsSum_eq_of_subset (MvPolynomial.support_add (p:=p) (q:=q)),
    coeffAbsSum_eq_of_subset (subset_union_left (s₂:=q.support)),
    coeffAbsSum_eq_of_subset (subset_union_right (s₁:=p.support)),←sum_add_distrib]
  exact sum_le_sum fun d _ => by rw [coeff_add]; exact abs_add_le _ _

@[simp] theorem coeffAbsSum_monomial (d : K→₀ℕ) (a : ℝ) :
    coeffAbsSum (monomial d a)=|a| := by
  by_cases ha : a=0
  · simp [ha,coeffAbsSum]
  · simp [coeffAbsSum,support_monomial,ha]

theorem coeffAbsSum_sum_le {ι : Type*} (s : Finset ι) (p : ι→MvPolynomial K ℝ) :
    coeffAbsSum (∑ i∈s,p i)≤∑ i∈s,coeffAbsSum (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffAbsSum]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (coeffAbsSum_add_le _ _).trans (add_le_add_right ih _)

theorem coeffAbsSum_mul_le (p q : MvPolynomial K ℝ) :
    coeffAbsSum (p*q)≤coeffAbsSum p*coeffAbsSum q := by
  have he : p*q = ∑ v∈p.support,∑ w∈q.support,
      monomial (v+w) (p.coeff v*q.coeff w) := by
    calc
      p*q = (∑ v∈p.support,monomial v (p.coeff v)) *
          (∑ w∈q.support,monomial w (q.coeff w)) := by rw [← MvPolynomial.as_sum p,← MvPolynomial.as_sum q]
      _ = _ := by
        simp only [sum_mul,mul_sum,MvPolynomial.monomial_mul]
        rw [sum_comm]
  rw [he]
  refine (coeffAbsSum_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ v∈p.support,∑ w∈q.support,coeffAbsSum (monomial (v+w) (p.coeff v*q.coeff w)) :=
      sum_le_sum fun _ _ => coeffAbsSum_sum_le _ _
    _ = _ := by
      simp_rw [coeffAbsSum_monomial,abs_mul,← mul_sum]
      unfold coeffAbsSum
      rw [← sum_mul]

@[simp] theorem coeffAbsSum_one : coeffAbsSum (1 : MvPolynomial K ℝ)=1 := by
  simpa only [monomial_zero',map_one,abs_one] using (coeffAbsSum_monomial (K:=K) 0 1)

theorem coeffAbsSum_prod_le {ι : Type*} (s : Finset ι) (p : ι→MvPolynomial K ℝ) :
    coeffAbsSum (∏ i∈s,p i)≤∏ i∈s,coeffAbsSum (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (coeffAbsSum_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (coeffAbsSum_nonneg _))

theorem totalDegree_prod_le {ι : Type*} (s : Finset ι) (p : ι→MvPolynomial K ℝ) :
    (∏ i∈s,p i).totalDegree≤∑ i∈s,(p i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

theorem coeffAbsSum_C_mul (a : ℝ) (p : MvPolynomial K ℝ) :
    coeffAbsSum (C a*p)=|a| * coeffAbsSum p := by
  by_cases ha : a=0
  · simp [ha,coeffAbsSum]
  · have hs : (C a*p).support=p.support := by
      ext d
      simp [mem_support_iff,coeff_C_mul,ha]
    simp only [coeffAbsSum,hs,coeff_C_mul,abs_mul,mul_sum]

end OrientedLines.Analysis
