module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SumOverResidueClass

/-! # Logarithmic bound for the resolvent sum of a finite-line covariance -/
@[expose] public section
open Finset
namespace OrientedLines

/-- For a geometrically discounted inverse-time bound, the logarithm depends
on the ratio of the time parameter to the initial constant part. -/
theorem tsum_geometric_min_inv_le (N : ℕ) [NeZero N] {q : ℝ}
    (hq0 : 0<q) (hq1 : q<1) :
    (∑' n : ℕ, q^n * min 1 ((N:ℝ)/(n+1))) ≤
      (N:ℝ)*(1+Real.log (1+1/((N:ℝ)*(q⁻¹-1)))) := by
  let F : ℕ→ℝ := fun n=>q^n*min 1 ((N:ℝ)/(n+1))
  have hN : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have hF (n : ℕ) : 0≤F n := mul_nonneg (pow_nonneg hq0.le _) (le_min (by norm_num) (by positivity))
  have hFs : Summable F := (summable_geometric_of_lt_one hq0.le hq1).of_nonneg_of_le hF
    (fun n=>mul_le_of_le_one_right (pow_nonneg hq0.le _) (min_le_left _ _))
  let a := q^N
  have ha0 : 0<a := pow_pos hq0 _
  have ha1 : a<1 := pow_lt_one₀ hq0.le hq1 (NeZero.ne N)
  have hslog := Real.hasSum_pow_div_log_of_abs_lt_one (x:=a) (by rw [abs_of_pos ha0]; exact ha1)
  have hsplit : (∑' n : ℕ,F n)=∑' k : ℕ,∑ r : Fin N,F (k*N+r) := by
    rw [← (Nat.divModEquiv N).symm.tsum_eq F]
    rw [Summable.tsum_prod]
    · simp [Nat.divModEquiv,tsum_fintype]
    · exact hFs.comp_injective (Nat.divModEquiv N).symm.injective
  let G : ℕ→ℝ := fun k=>if k=0 then 1 else a^k/k
  have hG0 (k : ℕ) : 0≤G k := by
    unfold G; split <;> positivity
  have hGs : Summable G := by
    apply (summable_nat_add_iff 1).mp
    simpa [G,Nat.cast_add,Nat.cast_one] using hslog.summable
  have hGsum : (∑' k : ℕ,G k)=1-Real.log (1-a) := by
    rw [hGs.tsum_eq_zero_add]
    simp only [G,if_pos rfl,Nat.succ_ne_zero,if_false,Nat.cast_add,Nat.cast_one]
    rw [hslog.tsum_eq]
    ring
  have hblock (k : ℕ) : (∑ r : Fin N,F (k*N+r))≤(N:ℝ)*G k := by
    calc
      _ ≤ ∑ _r : Fin N,G k := by
        apply Finset.sum_le_sum
        intro r hr
        have hpow : q^(k*N+(r:ℕ))≤a^k := by
          rw [pow_add, Nat.mul_comm k N,pow_mul]
          exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg hq0.le _) _) (pow_le_one₀ hq0.le hq1.le)
        unfold G F
        split
        · rename_i hk
          subst k
          exact (mul_le_of_le_one_right (pow_nonneg hq0.le _) (min_le_left _ _)).trans (pow_le_one₀ hq0.le hq1.le)
        · rename_i hk
          have hk0 : 0<(k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
          calc
            _ ≤ q^(k*N+(r:ℕ))*((N:ℝ)/(↑(k*N+(r:ℕ))+1)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hq0.le _)
            _ ≤ a^k*(1/(k:ℝ)) := by
              apply mul_le_mul hpow _ (by positivity) (pow_nonneg ha0.le _)
              apply (div_le_div_iff₀ (by positivity) hk0).mpr
              push_cast
              nlinarith [show 0≤(r:ℝ) from by positivity]
            _ = _ := by ring
      _ = _ := by simp [nsmul_eq_mul]
  have hblocks : Summable (fun k : ℕ=>∑ r : Fin N,F (k*N+r)) :=
    (hGs.mul_left (N:ℝ)).of_nonneg_of_le (fun k=>Finset.sum_nonneg fun r _=>hF _) hblock
  have hbern : 1+(N:ℝ)*(q⁻¹-1)≤a⁻¹ := by
    have h := one_add_mul_le_pow (a:=q⁻¹-1) (by linarith [inv_nonneg.mpr hq0.le] : -2≤q⁻¹-1) N
    simpa [a,inv_pow] using h
  have hz : 0<(N:ℝ)*(q⁻¹-1) := mul_pos hN (sub_pos.mpr ((one_lt_inv₀ hq0).mpr hq1))
  have hbound : (1-a)⁻¹≤1+1/((N:ℝ)*(q⁻¹-1)) := by
    have hsmall : a≤(1+(N:ℝ)*(q⁻¹-1))⁻¹ := by
      have hh := inv_anti₀ (show 0<1+(N:ℝ)*(q⁻¹-1) by positivity) hbern
      simpa using hh
    have hpos : 0<1-a := sub_pos.mpr ha1
    apply (inv_le_iff_one_le_mul₀ hpos).mpr
    have he : a*(1+(N:ℝ)*(q⁻¹-1))≤1 := (le_inv_mul_iff₀' (by positivity)).mp (by simpa using hsmall)
    generalize hzdef : (N:ℝ)*(q⁻¹-1)=z at hz he ⊢
    field_simp
    nlinarith
  have hlog : -Real.log (1-a) ≤ Real.log (1+1/((N:ℝ)*(q⁻¹-1))) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by positivity : 0<(1-a)⁻¹) hbound
  change (∑' n : ℕ,F n)≤_
  rw [hsplit]
  calc
    _ ≤ ∑' k : ℕ,(N:ℝ)*G k := hblocks.tsum_le_tsum hblock (hGs.mul_left _)
    _ = (N:ℝ)*(1-Real.log (1-a)) := by rw [tsum_mul_left,hGsum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hN.le

end OrientedLines
