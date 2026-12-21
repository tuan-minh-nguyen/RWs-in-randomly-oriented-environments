module
public import OrientedLines.Model.RewardMaximal

/-! # Eighth moments from the squared jump sum -/
@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped ENNReal NNReal Topology
namespace OrientedLines

private theorem pow_eight_remainder_le (x z B : ℝ) (hx : |x|≤B) (hz : |z|≤B) :
    z^8-x^8-8*x^7*(z-x)≤28*B^6*(z-x)^2 := by
  have hB : 0≤B := (abs_nonneg _).trans hx
  have hmon (k l : ℕ) (hkl : k+l=6) : x^k*z^l≤B^6 := by
    calc
      _ ≤ |x^k*z^l| := le_abs_self _
      _ = |x|^k*|z|^l := by rw [abs_mul,abs_pow,abs_pow]
      _ ≤ B^k*B^l := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _)
        (pow_le_pow_left₀ (abs_nonneg _) hz _) (by positivity) (by positivity)
      _ = _ := by rw [←pow_add,hkl]
  rw [show z^8-x^8-8*x^7*(z-x)=(7*x^6+6*x^5*z+5*x^4*z^2+4*x^3*z^3+
    3*x^2*z^4+2*x*z^5+z^6)*(z-x)^2 by ring]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h0 := hmon 6 0 rfl
  have h1 := hmon 5 1 rfl
  have h2 := hmon 4 2 rfl
  have h3 := hmon 3 3 rfl
  have h4 := hmon 2 4 rfl
  have h5 := hmon 1 5 rfl
  have h6 := hmon 0 6 rfl
  norm_num at h0 h1 h5 h6
  linarith only [h0,h1,h2,h3,h4,h5,h6]

private theorem eighth_young (B Q : ℝ) (_hB : 0≤B) (hQ : 0≤Q) :
    28*B^6*Q≤B^8/8+(168:ℝ)^4/24*Q^4 := by
  have h : 0≤(B^2-168*Q)^2*(3*B^4+2*B^2*(168*Q)+(168*Q)^2) := by positivity
  nlinarith only [h]

section Martingale
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {M : ℝ≥0→Ω→ℝ}
  {T : ℝ≥0} {V : Ω→ℝ}

omit [IsFiniteMeasure μ] in
private theorem integrable_pow_eight_of_bound (hM : Martingale M ℱ μ)
    (hV : Integrable (fun ω=>V ω^8) μ)
    {u : ℝ≥0} (hu : ∀ ω,|M u ω|≤V ω) :
    Integrable (fun ω=>M u ω^8) μ := by
  apply hV.mono' (((hM.stronglyMeasurable u).mono (ℱ.le u)).pow 8).aestronglyMeasurable
  exact Eventually.of_forall fun ω=>by
    change ‖M u ω^8‖≤V ω^8
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu ω) 8

private theorem integral_martingale_pow_seven_increment_zero (hM : Martingale M ℱ μ)
    (hV : Integrable (fun ω=>V ω^8) μ)
    {u v : ℝ≥0} (huv : u≤v) (hu : ∀ ω,|M u ω|≤V ω) (hv : ∀ ω,|M v ω|≤V ω) :
    Integrable (fun ω=>(M u ω)^7*(M v ω-M u ω)) μ ∧
      (∫ ω,(M u ω)^7*(M v ω-M u ω) ∂μ)=0 := by
  let D := fun ω=>M u ω^7
  let I := fun ω=>M v ω-M u ω
  have hD : StronglyMeasurable[ℱ u] D := (hM.stronglyMeasurable u).pow 7
  have hI : Integrable I μ := (hM.integrable v).sub (hM.integrable u)
  have hprod : Integrable (D*I) μ := by
    apply (hV.const_mul 2).mono' (((hD.mono (ℱ.le u)).measurable.mul
      (((hM.stronglyMeasurable v).mono (ℱ.le v)).measurable.sub
        ((hM.stronglyMeasurable u).mono (ℱ.le u)).measurable)).aestronglyMeasurable)
    apply Eventually.of_forall
    intro ω
    change ‖(M u ω)^7*(M v ω-M u ω)‖≤2*V ω^8
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    calc
      _ ≤ |M u ω|^7*(|M v ω|+|M u ω|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ ≤ (V ω)^7*(V ω+V ω) := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hu ω) 7)
        (add_le_add (hv ω) (hu ω)) (by positivity) (pow_nonneg ((abs_nonneg _).trans (hu ω)) _)
      _ = _ := by ring
  refine ⟨hprod,?_⟩
  change (∫ ω,(D*I) ω ∂μ)=0
  rw [←integral_condExp (ℱ.le u)]
  have hc := condExp_mul_of_stronglyMeasurable_left hD hprod hI
  have hi : μ[I|ℱ u]=ᵐ[μ] 0 := by
    have he := condExp_sub (hM.integrable v) (hM.integrable u) (ℱ u)
    have hs : μ[M u|ℱ u]=M u :=
      condExp_of_stronglyMeasurable (ℱ.le u) (hM.stronglyMeasurable u) (hM.integrable u)
    filter_upwards [he,hM.condExp_ae_eq huv] with ω h₁ h₂
    change μ[M v-M u|ℱ u] ω=0
    rw [h₁,Pi.sub_apply,h₂,hs,sub_self]
  calc
    _ = ∫ ω,(0:ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hc,hi] with ω h₁ h₂
      rw [h₁,Pi.mul_apply,h₂,Pi.zero_apply,mul_zero]
    _ = 0 := integral_zero _ _


/-- A finite partition bound whose right side contains only the fourth
moment of the squared-increment sum and a small part of the maximal moment. -/
private theorem integral_martingale_partition_pow_eight_le (hM : Martingale M ℱ μ)
    (hM0 : ∀ ω,M 0 ω=0) (hV : Integrable (fun ω=>V ω^8) μ)
    (hbound : ∀ u≤T,∀ ω,|M u ω|≤V ω)
    (S : Ω→ℝ) (hS : Integrable S μ) (n : ℕ)
    (hmax : ∀ᵐ ω ∂μ,∀ k≤n+1,(M (rewardPartitionTime 0 T n k) ω)^8≤S ω)
    (hQ : Integrable (fun ω=>rewardPartitionSquares (fun u=>M u ω) 0 T n ^4) μ) :
    (∫ ω,(M T ω)^8 ∂μ)≤(∫ ω,S ω ∂μ)/8+(168:ℝ)^4/24*
      ∫ ω,rewardPartitionSquares (fun u=>M u ω) 0 T n ^4 ∂μ := by
  let P := rewardPartitionTime 0 T n
  let Q := fun ω=>rewardPartitionSquares (fun u=>M u ω) 0 T n
  let R (k : ℕ) (ω : Ω) := (M (P (k+1)) ω)^8-(M (P k) ω)^8-
    8*(M (P k) ω)^7*(M (P (k+1)) ω-M (P k) ω)
  have hP (k : ℕ) (hk : k≤n+1) : P k≤T := by
    have h := monotone_rewardPartitionTime 0 T n hk
    rwa [rewardPartitionTime_end 0 T bot_le] at h
  have hRi (k : ℕ) (hk : k∈range (n+1)) : Integrable (R k) μ := by
    have hk' := Nat.le_of_lt (Finset.mem_range.mp hk)
    have hk'' := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have h1 := integrable_pow_eight_of_bound hM hV (hbound _ (hP _ hk'))
    have h2 := integrable_pow_eight_of_bound hM hV (hbound _ (hP _ hk''))
    have h3 := (integral_martingale_pow_seven_increment_zero hM hV
      (monotone_rewardPartitionTime 0 T n (Nat.le_succ k)) (hbound _ (hP _ hk'))
      (hbound _ (hP _ hk''))).1
    have h4 := h3.const_mul 8
    convert (h2.sub h1).sub h4 using 1
    funext ω
    dsimp [R]
    ring
  have hRsum : (∫ ω,∑ k∈range (n+1),R k ω ∂μ)=∫ ω,(M T ω)^8 ∂μ := by
    rw [integral_finsetSum _ hRi]
    have he (k : ℕ) (hk : k∈range (n+1)) :
        (∫ ω,R k ω ∂μ)=(∫ ω,(M (P (k+1)) ω)^8 ∂μ)-(∫ ω,(M (P k) ω)^8 ∂μ) := by
      have hk' := Nat.le_of_lt (Finset.mem_range.mp hk)
      have hk'' := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have h1 := integrable_pow_eight_of_bound hM hV (hbound _ (hP _ hk'))
      have h2 := integrable_pow_eight_of_bound hM hV (hbound _ (hP _ hk''))
      obtain ⟨h3,h4⟩ := integral_martingale_pow_seven_increment_zero hM hV
        (monotone_rewardPartitionTime 0 T n (Nat.le_succ k)) (hbound _ (hP _ hk'))
        (hbound _ (hP _ hk''))
      have heq : R k=(fun ω=>(M (P (k+1)) ω)^8-(M (P k) ω)^8)-
          (fun ω=>8*((M (P k) ω)^7*(M (P (k+1)) ω-M (P k) ω))) := by
        funext ω; dsimp [R]; ring
      change Integrable (fun ω=>(M (P k) ω)^7*(M (P (k+1)) ω-M (P k) ω)) μ at h3
      change (∫ ω,(M (P k) ω)^7*(M (P (k+1)) ω-M (P k) ω) ∂μ)=0 at h4
      rw [heq]
      change (∫ ω,((fun ω=>(M (P (k+1)) ω)^8)-(fun ω=>(M (P k) ω)^8)) ω-
        8*((M (P k) ω)^7*(M (P (k+1)) ω-M (P k) ω)) ∂μ)=_
      rw [integral_sub (h2.sub h1) (h3.const_mul 8)]
      simp only [Pi.sub_apply]
      rw [integral_sub h2 h1,integral_const_mul,h4,mul_zero,sub_zero]
    rw [Finset.sum_congr rfl he,sum_rewardPartition_sub (fun u=>∫ ω,(M u ω)^8 ∂μ) 0 T bot_le n]
    simp [hM0]
  have hpoint : ∀ᵐ ω ∂μ,(∑ k∈range (n+1),R k ω)≤S ω/8+(168:ℝ)^4/24*(Q ω)^4 := by
    filter_upwards [hmax] with ω hω
    have hSn : 0≤S ω := (by positivity : 0≤(M (P 0) ω)^8).trans (hω 0 (Nat.zero_le _))
    let B := (S ω)^(1/8:ℝ)
    have hB : 0≤B := Real.rpow_nonneg hSn _
    have hB8 : B^8=S ω := by
      dsimp [B]
      rw [←Real.rpow_natCast,←Real.rpow_mul hSn]
      norm_num
    have hMB (k : ℕ) (hk : k≤n+1) : |M (P k) ω|≤B := by
      apply (pow_le_pow_iff_left₀ (abs_nonneg _) hB (by decide : (8:ℕ)≠0)).1
      rw [hB8,show |M (P k) ω|^8=(M (P k) ω)^8 by rw [show (8:ℕ)=2*4 by norm_num,pow_mul,pow_mul,sq_abs]]
      exact hω k hk
    have hQn : 0≤Q ω := Finset.sum_nonneg fun _ _=>sq_nonneg _
    calc
      _ ≤ ∑ k∈range (n+1),28*B^6*(M (P (k+1)) ω-M (P k) ω)^2 :=
        Finset.sum_le_sum fun k hk=>pow_eight_remainder_le _ _ _
          (hMB k (Nat.le_of_lt (Finset.mem_range.mp hk)))
          (hMB (k+1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
      _ = 28*B^6*Q ω := by rw [←Finset.mul_sum]; rfl
      _ ≤ _ := by simpa only [hB8] using eighth_young B (Q ω) hB hQn
  have hi : Integrable (fun ω=>S ω/8+(168:ℝ)^4/24*(Q ω)^4) μ :=
    (hS.div_const 8).add (hQ.const_mul _)
  have hmain := integral_mono_ae (integrable_finsetSum _ hRi) hi hpoint
  rw [hRsum,integral_add (hS.div_const 8) (hQ.const_mul _),integral_div,integral_const_mul] at hmain
  exact hmain

end Martingale

/-- The eighth terminal moment is bounded by the fourth moment of the sum
of squared jumps. The finite-variation bound is only used for integrability. -/
theorem integral_compensatedReward_pow_eight_le {dfix : ℕ} (ω : Environment dfix)
    (r : Lattice→Choice→ℝ) (T : ℝ≥0)
    (hM : Martingale (compensatedReward ω r) walkHistoryFiltration (quenchedLaw ω 0))
    (hV : MemLp (rewardVariationBound ω r T) 8 (quenchedLaw ω 0)) :
    (∫ z,(compensatedReward ω r T z)^8 ∂quenchedLaw ω 0)≤
      2*((168:ℝ)^4/24)*∫ z,(walkRewardSum (fun x c=>(r x c)^2) T z)^4 ∂quenchedLaw ω 0 := by
  let M := compensatedReward ω r
  let V := rewardVariationBound ω r T
  let μ := quenchedLaw ω 0
  let Q (n : ℕ) (z : WalkSpace) := rewardPartitionSquares (fun u=>M u z) 0 T n
  let J (z : WalkSpace) := walkRewardSum (fun x c=>(r x c)^2) T z
  have h0 (z) : M 0 z=0 := by simp [M,compensatedReward,walkRewardSum_zero,walkOccupation_zero]
  have hb (u : ℝ≥0) (hu : u≤T) (z : WalkSpace) : |M u z|≤V z := by
    have h := abs_compensatedReward_sub_le ω r (show (0:ℝ≥0)≤u from bot_le) z
    rw [show compensatedReward ω r 0 z=0 from h0 z,sub_zero] at h
    have hm := abs_compensatedReward_sub_le ω r hu z
    have hn := rewardVariationBound_nonneg ω r 0 z
    linarith [abs_nonneg (M T z-M u z)]
  have hVi : Integrable (fun z=>V z^8) μ := by
    convert hV.integrable_norm_pow (by decide : (8:ℕ)≠0) using 1
    funext z
    rw [Real.norm_eq_abs,abs_of_nonneg (rewardVariationBound_nonneg ω r T z)]
  have h8 : MemLp (M T) 8 μ := hV.mono' ((hM.stronglyMeasurable T).mono (walkHistoryFiltration.le T)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs]; exact hb T le_rfl z)
  let t (n k : ℕ) := rewardPartitionTime 0 T (n-1) k
  have ht (n) : Monotone (t n) := monotone_rewardPartitionTime 0 T _
  have htT (n) : t n n≤T := by
    have h := ht n (show n≤n-1+1 by omega)
    exact h.trans_eq (rewardPartitionTime_end 0 T bot_le _)
  obtain ⟨S,hSi,hS,hmax⟩ := Whitt.Scalar.exists_integrable_grid_bound_pow_eight hM h8 t ht htT
  have hQm (n) : Measurable (Q n) := by
    unfold Q rewardPartitionSquares
    exact Finset.measurable_sum _ fun k _=>(((hM.stronglyMeasurable _).mono (walkHistoryFiltration.le _)).measurable.sub
      ((hM.stronglyMeasurable _).mono (walkHistoryFiltration.le _)).measurable).pow_const 2
  have hQb (n) (z) : ‖(Q n z)^4‖≤V z^8 := by
    have hn : 0≤Q n z := Finset.sum_nonneg fun _ _=>sq_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),show V z^8=(V z^2)^4 by ring]
    exact pow_le_pow_left₀ hn (rewardPartitionSquares_compensated_le ω r 0 T bot_le n z) 4
  have hQi (n) : Integrable (fun z=>(Q n z)^4) μ := hVi.mono' ((hQm n).pow_const 4).aestronglyMeasurable
    (Eventually.of_forall (hQb n))
  have hmain (n) : (∫ z,(M T z)^8 ∂μ)≤(∫ z,S z ∂μ)/8+(168:ℝ)^4/24*∫ z,(Q n z)^4 ∂μ := by
    apply integral_martingale_partition_pow_eight_le hM h0 hVi hb S hSi n _ (hQi n)
    filter_upwards [hmax] with z hz
    intro k hk
    simpa only [t,Nat.add_sub_cancel] using hz (n+1) k hk
  have hlim : Tendsto (fun n=>∫ z,(Q n z)^4 ∂μ) atTop (𝓝 (∫ z,J z^4 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z=>V z^8)
      (fun n=>((hQm n).pow_const 4).aestronglyMeasurable) hVi
      (fun n=>Eventually.of_forall (hQb n))
    apply Eventually.of_forall
    intro z
    have h := (tendsto_rewardPartitionSquares_compensated ω r 0 T bot_le z).pow 4
    simpa only [Q,J,M,walkRewardSum_zero,sub_zero] using h
  have hfin := ge_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.mul hlim)) (Eventually.of_forall hmain)
  change (∫ z,(M T z)^8 ∂μ)≤2*((168:ℝ)^4/24)*∫ z,J z^4 ∂μ
  linarith only [hS,hfin]

/-- Eighth running moment bound for a compensated reward. -/
theorem lintegral_rewardRunningSquare_pow_four_le {dfix : ℕ} (ω : Environment dfix)
    (r : Lattice→Choice→ℝ) (T : ℝ≥0)
    (hM : Martingale (compensatedReward ω r) walkHistoryFiltration (quenchedLaw ω 0))
    (hV : MemLp (rewardVariationBound ω r T) 8 (quenchedLaw ω 0)) :
    (∫⁻ z,(rewardRunningSquare ω r T z)^4 ∂quenchedLaw ω 0)≤
      ENNReal.ofReal (8*((168:ℝ)^4/24)*∫ z,(walkRewardSum (fun x c=>(r x c)^2) T z)^4 ∂quenchedLaw ω 0) := by
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  let t (k _i : ℕ) := min T ((q k:ℝ)).toNNReal
  let M := compensatedReward ω r
  let μ := quenchedLaw ω 0
  have h8 : MemLp (M T) 8 μ := hV.mono' ((hM.stronglyMeasurable T).mono (walkHistoryFiltration.le T)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by
      rw [Real.norm_eq_abs]
      have h := abs_compensatedReward_sub_le ω r (show (0:ℝ≥0)≤T from bot_le) z
      simpa [compensatedReward,rewardVariationBound,walkRewardSum_zero,walkOccupation_zero,M] using h)
  obtain ⟨S,hSi,hS,hmax⟩ := Whitt.Scalar.exists_integrable_grid_bound_pow_eight hM h8 t
    (fun k _ _ _=>le_rfl) (fun k=>min_le_left _ _)
  have hSn : 0≤ᵐ[μ] S := hmax.mono fun z hz=>(by positivity : 0≤M (t 0 0) z^8).trans (hz 0 0 le_rfl)
  have hb : ∀ᵐ z ∂μ, (rewardRunningSquare ω r T z)^4≤ENNReal.ofReal (S z) := by
    filter_upwards [hmax] with z hz
    rw [rewardRunningSquare_eq_rat,ENNReal.iSup_pow]
    apply iSup_le
    intro a
    obtain ⟨k,rfl⟩ := hq a
    rw [←ENNReal.ofReal_pow (sq_nonneg _),←pow_mul]
    exact ENNReal.ofReal_le_ofReal (hz k k le_rfl)
  have hl := integral_compensatedReward_pow_eight_le ω r T hM hV
  exact (lintegral_mono_ae hb).trans (by
    rw [←ofReal_integral_eq_lintegral_ofReal hSi hSn]
    apply ENNReal.ofReal_le_ofReal
    linarith only [hS,hl])

end OrientedLines
