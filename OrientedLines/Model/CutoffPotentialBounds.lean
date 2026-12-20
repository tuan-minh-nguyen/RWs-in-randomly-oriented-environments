module

public import OrientedLines.Model.StreamCoefficients
import OrientedLines.Analysis.Summability
import OrientedLines.Analysis.PotentialProduct
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Quantitative bounds for the minimizing potentials

The complementary-event energy moment in Lemma 4.3 is absorbed using
the lower scale condition in (range). The resulting normalized pair
estimate retains the exact expected energy defect. The estimates are then
summed over the six normalized data, with the trace identity and the
product estimate for finite spatial contractions.
-/

@[expose] public section
open MeasureTheory OrientedLines.Discrete OrientedLines.Analysis
namespace OrientedLines
variable {dfix : ℕ}

theorem Discrete.Box.card_interior_le_cube (U : Box 3) (R : ℕ)
    (hR : ∀ j, U.size j = R) : U.interior.card ≤ (R+1)^3 := by
  calc
    U.interior.card ≤ U.vertices.card := Finset.card_le_card U.interior_subset_vertices
    _ = (R+1)^3 := by
      rw [Box.vertices, Fintype.card_piFinset]
      have h : ∀ j : Axis, (Finset.Icc (U.corner j) (U.corner j + U.size j)).card = R+1 := by
        intro j
        rw [Int.card_Icc, hR j]
        omega
      simp [h]

/-- On a cube of side R, the square root of the exceptional-event bound is
bounded by an explicit inverse power, independently of the Fourier weights. -/
theorem sqrt_cutoff_error_le (U : Box 3) (R : ℕ) (hR : 1 ≤ R)
    (hsize : ∀ j, U.size j = R) :
    Real.sqrt ((U.interior.card : ℝ)*Fintype.card (OrientedAxis dfix)*
      (2*Real.exp (-2*Real.pi/((R:ℝ)^2)⁻¹))) ≤ 448/(R:ℝ)^6 := by
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : (0:ℝ) < R := by linarith
  have hc : (U.interior.card : ℝ) ≤ ((R:ℝ)+1)^3 := by
    exact_mod_cast U.card_interior_le_cube R hsize
  have hd : (Fintype.card (OrientedAxis dfix) : ℝ) ≤ 3 := by
    exact_mod_cast (Fintype.card_subtype_le (fun i : Axis => (i : ℕ) < dfix))
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hpow : Real.exp (-(Real.pi*(R:ℝ)^2)) ≤ 64/(R:ℝ)^8 := by
    have h := exp_neg_le_pow (t := Real.pi*(R:ℝ)^2) (by positivity) (k := 2) (by decide)
    norm_num at h
    refine h.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (R:ℝ)^2 ≤ Real.pi*(R:ℝ)^2 := by nlinarith
    calc 64*(R:ℝ)^8 = 64*((R:ℝ)^2)^4 := by ring
      _ ≤ 64*(Real.pi*(R:ℝ)^2)^4 := by gcongr
  have he : Real.exp (-2*Real.pi/((R:ℝ)^2)⁻¹) =
      (Real.exp (-(Real.pi*(R:ℝ)^2)))^2 := by
    rw [← Real.exp_nat_mul, div_inv_eq_mul]
    push_cast
    congr 1
    ring
  rw [he]
  have hrad : (U.interior.card : ℝ)*Fintype.card (OrientedAxis dfix) ≤
      24*(R:ℝ)^4 := by
    calc
      _ ≤ ((R:ℝ)+1)^3*3 := by gcongr
      _ ≤ (2*(R:ℝ))^3*3 := by gcongr; linarith
      _ ≤ 24*(R:ℝ)^4 := by
        have hh : (R:ℝ)^3 ≤ (R:ℝ)^4 := by
          calc (R:ℝ)^3 = (R:ℝ)^3*1 := by ring
            _ ≤ (R:ℝ)^3*(R:ℝ) := by gcongr
            _ = (R:ℝ)^4 := by ring
        nlinarith
  have hh : (U.interior.card : ℝ)*Fintype.card (OrientedAxis dfix) *
      (2*Real.exp (-(Real.pi*(R:ℝ)^2))^2) ≤
      (7*(R:ℝ)^2*Real.exp (-(Real.pi*(R:ℝ)^2)))^2 := by
    calc
      _ ≤ (24*(R:ℝ)^4)*(2*Real.exp (-(Real.pi*(R:ℝ)^2))^2) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg ((R:ℝ)^2*Real.exp (-(Real.pi*(R:ℝ)^2)))]
  calc
    _ ≤ Real.sqrt ((7*(R:ℝ)^2*Real.exp (-(Real.pi*(R:ℝ)^2)))^2) := Real.sqrt_le_sqrt hh
    _ = 7*(R:ℝ)^2*Real.exp (-(Real.pi*(R:ℝ)^2)) := Real.sqrt_sq (by positivity)
    _ ≤ 7*(R:ℝ)^2*(64/(R:ℝ)^8) := by gcongr
    _ = _ := by field_simp; ring

end OrientedLines

namespace OrientedLines
open OrientedLines.Discrete
/-- The lower scale condition in (range) implies a linear bound on the parameter. -/
theorem scale_le_of_range {c s R : ℝ} (hc : 0 < c) (hs : 1 ≤ s)
    (hR : 1 ≤ R) (hrange : c*s^(3/2:ℝ) ≤ 1+Real.log R) :
    s ≤ (2/c)*R := by
  have hpow : s ≤ s^(3/2:ℝ) := by
    calc
      s = s^(1:ℝ) := (Real.rpow_one s).symm
      _ ≤ s^(3/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have hlog := Real.log_le_sub_one_of_pos (show 0 < R by linarith)
  calc
    s ≤ R/c := by
      apply (le_div_iff₀ hc).2
      nlinarith [mul_le_mul_of_nonneg_left hpow hc.le]
    _ ≤ (2/c)*R := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc]
      linarith

/-- A polynomial upper bound on the explicit energy moment for normalized single
directions. The bounds on p and q also allow arbitrary data of these magnitudes. -/
theorem cutoff_energy_bound_poly (R : ℕ) (hR : 1 ≤ R)
    {A s ν : ℝ} (hA : 0 ≤ A) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (hs : s ≤ A*R) (p q : Axis → ℝ)
    (hp : ∀ j, |p j| ≤ 1) (hq : ∀ j, |q j| ≤ s) :
    ν*(∑ j,p j^2) + ν⁻¹*(∑ j,q j^2) +
      98304*ν⁻¹*(∑ j, |p j|)^2*
        (s*(Real.pi⁻¹*Real.log (1/((R:ℝ)^2)⁻¹)+Real.pi^2)) ≤
      (3*A+3*A^2+884736*A*(2+Real.pi^2))*(R:ℝ)^2 := by
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : (0:ℝ) < R := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hν0 : 0 < ν := by linarith
  have hi : ν⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ hν
  have hp2 : ∑ j,p j^2 ≤ 3 := by
    calc
      _ ≤ ∑ _j : Axis, (1:ℝ)^2 := Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]; gcongr; exact hp j
      _ = _ := by simp
  have hq2 : ∑ j,q j^2 ≤ 3*s^2 := by
    calc
      _ ≤ ∑ _j : Axis, s^2 := Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]; gcongr; exact hq j
      _ = _ := by simp [mul_comm]
  have hpa : ∑ j, |p j| ≤ 3 := by
    calc
      _ ≤ ∑ _j : Axis, (1:ℝ) := Finset.sum_le_sum fun j _ => hp j
      _ = _ := by simp
  have hlog : Real.log (1/((R:ℝ)^2)⁻¹) ≤ 2*(R:ℝ) := by
    rw [one_div, inv_inv, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hr0]
  have hlog0 : 0 ≤ Real.log (1/((R:ℝ)^2)⁻¹) := by
    rw [one_div, inv_inv]
    exact Real.log_nonneg (by nlinarith)
  have hpi : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hV : s*(Real.pi⁻¹*Real.log (1/((R:ℝ)^2)⁻¹)+Real.pi^2) ≤
      (A*(R:ℝ))*((2+Real.pi^2)*(R:ℝ)) := by
    gcongr
    calc
      _ ≤ 1*(2*(R:ℝ))+Real.pi^2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg Real.pi) (show 0 ≤ (R:ℝ)-1 by linarith)]
  have h1 : ν*(∑ j,p j^2) ≤ 3*A*(R:ℝ)^2 := by
    calc
      _ ≤ (A*(R:ℝ))*3 := by gcongr; exact hνs.trans hs
      _ ≤ _ := by nlinarith [mul_nonneg hA (show 0 ≤ (R:ℝ)*((R:ℝ)-1) by positivity)]
  have h2 : ν⁻¹*(∑ j,q j^2) ≤ 3*A^2*(R:ℝ)^2 := by
    calc
      _ ≤ 1*(3*(A*(R:ℝ))^2) := by
        gcongr
        exact hq2.trans (by gcongr)
      _ = _ := by ring
  have h3 : 98304*ν⁻¹*(∑ j, |p j|)^2*
      (s*(Real.pi⁻¹*Real.log (1/((R:ℝ)^2)⁻¹)+Real.pi^2)) ≤
        884736*A*(2+Real.pi^2)*(R:ℝ)^2 := by
    calc
      _ ≤ 98304*1*3^2*((A*(R:ℝ))*((2+Real.pi^2)*(R:ℝ))) := by gcongr
      _ = _ := by ring
  linarith
end OrientedLines

namespace OrientedLines
open OrientedLines.Discrete
variable {dfix : ℕ}
/-- Absorption of the complementary-event remainder in Lemma 4.3.
The constant depends only on the lower scale constant in (range). -/
theorem cutoff_error_energy_le_inv_scale (U : Box 3) (R : ℕ) (hR : 1 ≤ R)
    (hsize : ∀ j, U.size j = R) {c s ν : ℝ} (hc : 0 < c)
    (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (hrange : c*s^(3/2:ℝ) ≤ 1+Real.log (R:ℝ))
    (p q : Axis → ℝ) (hp : ∀ j, |p j| ≤ 1) (hq : ∀ j, |q j| ≤ s) :
    Real.sqrt ((U.interior.card : ℝ)*Fintype.card (OrientedAxis dfix)*
      (2*Real.exp (-2*Real.pi/((R:ℝ)^2)⁻¹))) *
      (ν*(∑ j,p j^2) + ν⁻¹*(∑ j,q j^2) +
        98304*ν⁻¹*(∑ j, |p j|)^2*
          (s*(Real.pi⁻¹*Real.log (1/((R:ℝ)^2)⁻¹)+Real.pi^2))) ≤
      448*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2))/s := by
  let A := 2/c
  let C := 3*A+3*A^2+884736*A*(2+Real.pi^2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : (0:ℝ) < R := by linarith
  have hs0 : 0 < s := by linarith
  have hν0 : 0 < ν := by linarith
  have hs : s ≤ A*R := scale_le_of_range hc (by linarith) hr hrange
  have he := cutoff_energy_bound_poly R hR hA hν hνs hs p q hp hq
  have htail := sqrt_cutoff_error_le (dfix := dfix) U R hR hsize
  calc
    _ ≤ (448/(R:ℝ)^6)*(C*(R:ℝ)^2) := by
      have hlog : 0 ≤ Real.log (1/((R:ℝ)^2)⁻¹) := by
        rw [one_div, inv_inv]
        exact Real.log_nonneg (by nlinarith)
      gcongr
    _ = 448*C/(R:ℝ)^4 := by field_simp
    _ ≤ 448*A*C/s := by
      rw [div_le_div_iff₀ (by positivity) hs0]
      have hR4 : (R:ℝ) ≤ (R:ℝ)^4 := by
        calc (R:ℝ) = (R:ℝ)^(1:ℕ) := by ring
          _ ≤ (R:ℝ)^4 := pow_le_pow_right₀ hr (by decide)
      have h := hs.trans (mul_le_mul_of_nonneg_left hR4 hA)
      calc 448*C*s ≤ 448*C*(A*(R:ℝ)^4) := by gcongr
        _ = _ := by ring
    _ = _ := rfl
end OrientedLines

namespace OrientedLines
open MeasureTheory OrientedLines.Discrete OrientedLines.Analysis
variable {dfix : ℕ}
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 400000 in
/-- The expected minimizing-potential comparison on a cube for each normalized
gradient/flux pair. No assumption on the expected coarse matrix is used. -/
theorem integral_normalized_pair_potential_le (U : Box 3) (R : ℕ) (hR : 1 ≤ R)
    (hsize : ∀ j, U.size j = R) (hU : 0 < U.volume) (i : Axis)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    {c s ν : ℝ} (hc : 0 < c)
    (hσ : ∀ i j, 1 ≤ σ i j) (hs : ∀ i j, σ i j ≤ s)
    (hν : 3 ≤ ν) (hνs : ν ≤ s)
    (hrange : c*s^(3/2:ℝ) ≤ 1+Real.log (R:ℝ)) :
    let a := if (i : ℕ) < dfix then s else ν
    let p : Axis → ℝ := Pi.single i (Real.sqrt a)⁻¹
    let q : Axis → ℝ := Pi.single i (Real.sqrt a)
    let K := fun j => ballComplCutoff (T := 2*Real.pi)
      (fun k => zero_lt_one.trans_le (hσ j k)) (Real.sqrt_pos.2
        (show 0 < ((R:ℝ)^2)⁻¹ by positivity))
    let κ := fun ω => stationaryPlaquette (streamCoeff (fun j k => multiplierField j (cutLp (K j) k))) ω
    let hν' : ∀ (x : Site 3) (i : Axis), 0 < (fun _ _ => ν) x i := fun _ _ => by linarith
    let E := fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p 0 +
      U.coarseForm (fun _ _ => ν) (κ ω) 0 q
    let X := fun ω => U.inner (U.minimisingPotential hU hν' (κ ω) (p,0))
      (U.minimisingPotential hU hν' (κ ω) (p,0)) +
      U.inner (U.minimisingPotential hU hν' (κ ω) (0,q))
      (U.minimisingPotential hU hν' (κ ω) (0,q))
    Integrable X (environmentLaw dfix) ∧
    ν*(∫ ω, X ω ∂environmentLaw dfix)/(R:ℝ)^2 ≤
      20*((∫ ω, E ω ∂environmentLaw dfix)-2) + 10*ν/s +
      896*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2))/s := by
  dsimp only
  let a := if (i:ℕ) < dfix then s else ν
  let p : Axis → ℝ := Pi.single i (Real.sqrt a)⁻¹
  let q : Axis → ℝ := Pi.single i (Real.sqrt a)
  have hν0 : 0 < ν := by linarith
  have hs0 : 0 < s := by linarith
  have ha1 : 1 ≤ a := by dsimp [a]; split <;> linarith
  have ha0 : 0 < a := by linarith
  have has : a ≤ s := by dsimp [a]; split <;> linarith
  have hsqrt : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
  have hsqrt0 := Real.sqrt_pos.2 ha0
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : (0:ℝ) < R := by linarith
  have hcut : 0 < ((R:ℝ)^2)⁻¹ := by positivity
  have hcut1 : ((R:ℝ)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hp : ∀ j, |p j| ≤ 1 := by
    intro j; by_cases hj : j = i
    · subst j; simp [p,abs_of_pos hsqrt0, inv_le_one_of_one_le₀ hsqrt]
    · simp [p,Pi.single_eq_of_ne hj]
  have hq : ∀ j, |q j| ≤ s := by
    intro j; by_cases hj : j = i
    · subst j
      simp only [q,Pi.single_eq_same,abs_of_pos hsqrt0]
      have hh := Real.sq_sqrt ha0.le
      nlinarith
    · simpa [q,Pi.single_eq_of_ne hj] using hs0.le
  have hdot : ∑ j, p j*q j = 1 := by
    have hh : ∀ j, p j*q j = if j = i then 1 else 0 := by
      intro j; by_cases hj : j = i
      · subst j; simp [p,q,hsqrt0.ne']
      · simp [p,q,hj]
    simp [hh]
  have hB : (∑ j : Axis, (if (j:ℕ) < dfix then |p j| else 0)*(U.size j : ℝ))^2 ≤
    (R:ℝ)^2/s := by
    have hh : ∀ j : Axis, (if (j:ℕ) < dfix then |p j| else 0)*(U.size j : ℝ) =
      if j = i then (if (i:ℕ) < dfix then (Real.sqrt s)⁻¹*(R:ℝ) else 0) else 0 := by
      intro j; by_cases hj : j = i
      · subst j; by_cases hi : (i:ℕ) < dfix <;> simp [p,a,hi,hsize,abs_of_pos (Real.sqrt_pos.2 hs0)]
      · simp [p,hj]
    rw [Finset.sum_congr rfl (fun j _ => hh j)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hi : (i:ℕ) < dfix
    · rw [if_pos hi, mul_pow, inv_pow, Real.sq_sqrt hs0.le]
      ring_nf; exact le_rfl
    · simp [hi]; positivity
  have hpcomp := integral_ballCutoff_pair_potential_le U i
    (fun j => by rw [hsize]; omega) hU σ hσ hs hs0.le hcut hcut1 hν p q
  obtain ⟨hI,hcomp⟩ := hpcomp
  refine ⟨hI,?_⟩
  have herror := cutoff_error_energy_le_inv_scale (dfix := dfix) U R hR hsize hc
    (show 1 ≤ ν by linarith) hνs hrange p q hp hq
  dsimp only at hcomp
  rw [hdot,hsize,mul_one] at hcomp
  let K := fun j => ballComplCutoff (T := 2*Real.pi)
      (fun k => zero_lt_one.trans_le (hσ j k)) (Real.sqrt_pos.2 hcut)
  let κ := fun ω => stationaryPlaquette (streamCoeff (fun j k => multiplierField j (cutLp (K j) k))) ω
  let E := fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p 0 +
      U.coarseForm (fun _ _ => ν) (κ ω) 0 q
  let D := (∫ ω, E ω ∂environmentLaw dfix)-2
  let C := 448*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by
    apply sub_nonneg.mpr
    have hE : Integrable E (environmentLaw dfix) :=
      ((U.memLp_coarseForm_two (σ := fun _ _ => ν) (fun _ _ => hν0.le)
        (measurable_cutoff_plaquette σ K) (memLp_cutoff_plaquette σ K) (p,0)).add
      (U.memLp_coarseForm_two (σ := fun _ _ => ν) (fun _ _ => hν0.le)
        (measurable_cutoff_plaquette σ K) (memLp_cutoff_plaquette σ K) (0,q))).integrable (by norm_num)
    have hpt (ω : Environment dfix) : (2:ℝ) ≤ E ω := by
      have h := U.two_dot_le_coarseForm_add hU (fun j => by rw [hsize]; omega)
        (fun _ _ => hν0) (κ ω) p q
      rw [hdot,mul_one] at h
      exact h
    simpa using integral_mono (integrable_const (2:ℝ)) hE hpt
  have hL : (R:ℝ)*(R+1) ≤ 2*(R:ℝ)^2 := by nlinarith
  have hcomp' := hcomp.trans (show _ ≤
      20*(R:ℝ)^2*D + 10*ν*((R:ℝ)^2/s) + 2*(R:ℝ)^2*(C/s) by
    change 10*((R:ℝ)*(R+1))*D + 10*ν*_ + ((R:ℝ)*(R+1))*_ ≤ _
    apply add_le_add
    · apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by nlinarith : 10*((R:ℝ)*(R+1)) ≤ 20*(R:ℝ)^2) hD
      · exact mul_le_mul_of_nonneg_left hB (by positivity)
    · exact (mul_le_mul_of_nonneg_left herror (by positivity : 0 ≤ (R:ℝ)*(R+1))).trans
        (mul_le_mul_of_nonneg_right hL (div_nonneg hC hs0.le)))
  apply (div_le_iff₀ (by positivity : (0:ℝ) < (R:ℝ)^2)).2
  refine hcomp'.trans_eq ?_
  change _ = (20*D+10*ν/s+896*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2))/s)*(R:ℝ)^2
  dsimp [C]
  ring
end OrientedLines

open MeasureTheory
namespace OrientedLines

/-- Squared weighted norm of a linear combination of finitely many functions. -/
theorem weighted_sum_sq_le {ι J : Type*} [Fintype ι] (t : Finset J)
    (w : J → ℝ) (hw : ∀ x ∈ t, 0 ≤ w x) (c : ι → ℝ) (f : ι → J → ℝ) :
    (∑ x ∈ t, w x*(∑ i,c i*f i x)^2) ≤
      (∑ i,c i^2)*(∑ i,∑ x ∈ t,w x*(f i x)^2) := by
  calc
    _ ≤ ∑ x ∈ t, w x*((∑ i,c i^2)*(∑ i,f i x^2)) := by
      exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun i => f i x)) (hw x hx)
    _ = ∑ x ∈ t, (∑ i,c i^2)*(w x*(∑ i,f i x^2)) := by
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]

/-- The corresponding integrated bound, requiring square integrability only
of the finitely many basis responses. -/
theorem integral_weighted_sum_sq_le {ι J Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} (t : Finset J)
    (w : J → ℝ) (hw : ∀ x ∈ t, 0 ≤ w x)
    (c : ι → ℝ) (f : ι → Ω → J → ℝ)
    (hm : ∀ i x, Measurable fun ω => f i ω x)
    (hI : ∀ i, Integrable (fun ω => ∑ x ∈ t,w x*(f i ω x)^2) μ) :
    Integrable (fun ω => ∑ x ∈ t,w x*(∑ i,c i*f i ω x)^2) μ ∧
    (∫ ω, ∑ x ∈ t,w x*(∑ i,c i*f i ω x)^2 ∂μ) ≤
      (∑ i,c i^2)*(∑ i,∫ ω, ∑ x ∈ t,w x*(f i ω x)^2 ∂μ) := by
  let X := fun ω => ∑ x ∈ t,w x*(∑ i,c i*f i ω x)^2
  let Y := fun ω => (∑ i,c i^2)*(∑ i,∑ x ∈ t,w x*(f i ω x)^2)
  have hx : Measurable X := Finset.measurable_sum _ fun x _ =>
    measurable_const.mul ((Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (hm i x)).pow_const 2)
  have hy : Integrable Y μ := (integrable_finsetSum _ fun i _ => hI i).const_mul _
  have hxy (ω : Ω) : X ω ≤ Y ω := weighted_sum_sq_le t w hw c (fun i => f i ω)
  have hX (ω : Ω) : 0 ≤ X ω :=
    Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)
  have hxi : Integrable X μ := Integrable.mono' hy hx.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hX ω)]; exact hxy ω)
  refine ⟨hxi,(integral_mono hxi hy hxy).trans_eq ?_⟩
  dsimp [Y]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hI i)]

end OrientedLines

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d) {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {μ : Measure Ω}

/-- The extension of the minimizing-potential estimate from a finite family
of data to a linear combination, with the Euclidean squared norm of its
coefficients and the sum of the squared response norms. -/
theorem integral_minimisingPotential_sum_le (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (P : ι → Datum d) (c : ι → ℝ)
    (hI : ∀ i, Integrable (fun ω =>
      U.inner (U.minimisingPotential hU hσ (κ ω) (P i))
        (U.minimisingPotential hU hσ (κ ω) (P i))) μ) :
    let u := fun ω => U.minimisingPotential hU hσ (κ ω) (∑ i,c i • P i)
    Integrable (fun ω => U.inner (u ω) (u ω)) μ ∧
    (∫ ω, U.inner (u ω) (u ω) ∂μ) ≤
      (∑ i,c i^2)*(∑ i, ∫ ω, U.inner (U.minimisingPotential hU hσ (κ ω) (P i))
        (U.minimisingPotential hU hσ (κ ω) (P i)) ∂μ) := by
  dsimp only
  let f := fun (i : ι) (ω : Ω) (x : Site d) =>
    (U.minimisingPotential hU hσ (κ ω) (P i) : Site d → ℝ) x
  let w := fun x : Site d => U.vertexWeight x/U.volume
  have hw : ∀ x ∈ U.vertices, 0 ≤ w x := fun x _ =>
    div_nonneg (U.vertexWeight_pos x).le (by positivity)
  have hform (v : Site d → ℝ) : U.inner v v = ∑ x ∈ U.vertices, w x*(v x)^2 := by
    unfold inner
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [w]
    ring
  have hI' (i : ι) : Integrable (fun ω => ∑ x ∈ U.vertices,w x*(f i ω x)^2) μ := by
    simpa only [hform] using hI i
  obtain ⟨hInt,h⟩ := integral_weighted_sum_sq_le U.vertices w hw c f
    (fun i x => U.measurable_minimisingPotential_apply hU hσ hκm (P i) x) hI'
  have he (ω : Ω) : ((U.minimisingPotential hU hσ (κ ω) (∑ i,c i • P i)) : Site d → ℝ) =
      (fun x => ∑ i,c i*f i ω x) := by
    funext x
    rw [map_sum]
    simp [f, map_smul, Finset.sum_apply]
  simp only [hform,he]
  exact ⟨hInt,h⟩

end OrientedLines.Discrete.Box

namespace OrientedLines
variable {dfix : ℕ}
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- Sum the normalized pure gradient and pure flux potential estimates. -/
theorem integral_normalized_potential_le (U : Box 3) (R : ℕ) (hR : 1 ≤ R)
    (hsize : ∀ j, U.size j = R) (hU : 0 < U.volume)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    {c s ν : ℝ} (hc : 0 < c)
    (hσ : ∀ i j, 1 ≤ σ i j) (hs : ∀ i j, σ i j ≤ s)
    (hν : 3 ≤ ν) (hνs : ν ≤ s)
    (hrange : c*s^(3/2:ℝ) ≤ 1+Real.log (R:ℝ))
    (b : Axis ⊕ Axis → ℝ) :
    let a := fun i : Axis => if (i : ℕ) < dfix then s else ν
    let P : Axis ⊕ Axis → Datum 3 := Sum.elim
      (fun i => (Pi.single i (Real.sqrt (a i))⁻¹,0))
      (fun i => (0,Pi.single i (Real.sqrt (a i))))
    let K := fun j => ballComplCutoff (T := 2*Real.pi)
      (fun k => zero_lt_one.trans_le (hσ j k)) (Real.sqrt_pos.2
        (show 0 < ((R:ℝ)^2)⁻¹ by positivity))
    let κ := fun ω => stationaryPlaquette (streamCoeff (fun j k => multiplierField j (cutLp (K j) k))) ω
    let hν' : ∀ (x : Site 3) (i : Axis), 0 < (fun _ _ => ν) x i := fun _ _ => by linarith
    let D := ∑ i : Axis, ((∫ ω, U.coarseForm (fun _ _ => ν) (κ ω) (P (Sum.inl i)).1 0 +
      U.coarseForm (fun _ _ => ν) (κ ω) 0 (P (Sum.inr i)).2 ∂environmentLaw dfix)-2)
    let u := fun ω => U.minimisingPotential hU hν' (κ ω) (∑ i, b i • P i)
    Integrable (fun ω => U.inner (u ω) (u ω)) (environmentLaw dfix) ∧
    ν*(∫ ω, U.inner (u ω) (u ω) ∂environmentLaw dfix)/(R:ℝ)^2 ≤
      (∑ i,b i^2)*(20*D+30*ν/s+
        2688*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2))/s) := by
  dsimp only
  let a := fun i : Axis => if (i:ℕ) < dfix then s else ν
  let P : Axis ⊕ Axis → Datum 3 := Sum.elim
      (fun i => (Pi.single i (Real.sqrt (a i))⁻¹,0))
      (fun i => (0,Pi.single i (Real.sqrt (a i))))
  let K := fun j => ballComplCutoff (T := 2*Real.pi)
      (fun k => zero_lt_one.trans_le (hσ j k)) (Real.sqrt_pos.2
        (show 0 < ((R:ℝ)^2)⁻¹ by positivity))
  let κ := fun ω => stationaryPlaquette (streamCoeff (fun j k => multiplierField j (cutLp (K j) k))) ω
  let hν' : ∀ (x : Site 3) (i : Axis), 0 < (fun _ _ => ν) x i := fun _ _ => by linarith
  let X := fun (j : Axis ⊕ Axis) ω => U.inner (U.minimisingPotential hU hν' (κ ω) (P j))
      (U.minimisingPotential hU hν' (κ ω) (P j))
  let E := fun (i : Axis) ω => U.coarseForm (fun _ _ => ν) (κ ω) (P (Sum.inl i)).1 0 +
      U.coarseForm (fun _ _ => ν) (κ ω) 0 (P (Sum.inr i)).2
  let L := 896*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2))/s
  have hpair (i : Axis) : Integrable (fun ω => X (Sum.inl i) ω + X (Sum.inr i) ω) (environmentLaw dfix) ∧
      ν*(∫ ω, X (Sum.inl i) ω + X (Sum.inr i) ω ∂environmentLaw dfix)/(R:ℝ)^2 ≤
      20*((∫ ω, E i ω ∂environmentLaw dfix)-2)+10*ν/s+L :=
    integral_normalized_pair_potential_le U R hR hsize hU i σ hc hσ hs hν hνs hrange
  have hm := measurable_cutoff_plaquette σ K
  have hX (j : Axis ⊕ Axis) : Integrable (X j) (environmentLaw dfix) := by
    cases j with
    | inl i =>
      apply Integrable.mono' (hpair i).1 (U.measurable_minimisingPotential_inner hU hν' hm _).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (U.inner_self_nonneg _)]
        exact le_add_of_nonneg_right (U.inner_self_nonneg _)
    | inr i =>
      apply Integrable.mono' (hpair i).1 (U.measurable_minimisingPotential_inner hU hν' hm _).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (U.inner_self_nonneg _)]
        exact le_add_of_nonneg_left (U.inner_self_nonneg _)
  obtain ⟨hI,hL⟩ := U.integral_minimisingPotential_sum_le hU hν' hm P b hX
  refine ⟨hI,?_⟩
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Axis)) (fun i _ => (hpair i).2)
  simp only [integral_add (hX (Sum.inl _)) (hX (Sum.inr _))] at hsum
  have hsum' : ν*(∑ j,∫ ω, X j ω ∂environmentLaw dfix)/(R:ℝ)^2 ≤
      20*(∑ i, ((∫ ω, E i ω ∂environmentLaw dfix)-2))+30*ν/s+3*L := by
    rw [Fintype.sum_sum_type]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
    apply hsum.trans_eq
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  change ν*(∫ ω, U.inner (U.minimisingPotential hU hν' (κ ω) (∑ i,b i • P i))
      (U.minimisingPotential hU hν' (κ ω) (∑ i,b i • P i)) ∂environmentLaw dfix)/(R:ℝ)^2 ≤ _
  have hν0 : 0 ≤ ν := by linarith
  calc
    _ ≤ ν*((∑ i,b i^2)*(∑ j,∫ ω, X j ω ∂environmentLaw dfix))/(R:ℝ)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL hν0) (sq_nonneg _)
    _ = (∑ i,b i^2)*(ν*(∑ j,∫ ω, X j ω ∂environmentLaw dfix)/(R:ℝ)^2) := by ring
    _ ≤ (∑ i,b i^2)*(20*(∑ i, ((∫ ω, E i ω ∂environmentLaw dfix)-2))+30*ν/s+3*L) :=
      mul_le_mul_of_nonneg_left hsum' (Finset.sum_nonneg fun i _ => sq_nonneg _)
    _ = _ := by
      change (∑ i,b i^2)*(20*(∑ i, ((∫ ω, E i ω ∂environmentLaw dfix)-2))+30*ν/s+3*L) =
        (∑ i,b i^2)*(20*(∑ i, ((∫ ω, E i ω ∂environmentLaw dfix)-2))+30*ν/s+
          2688*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2))/s)
      dsimp only [L]
      ring

end OrientedLines

namespace OrientedLines

/-- A positive semidefinite symmetric bilinear form is bounded on a linear
combination by the squared coefficient norm times the sum of the diagonal values. -/
theorem bilinear_sum_self_le {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hA : ∀ v, 0 ≤ A v v)
    (hsym : ∀ u v, A u v = A v u) (P : ι → V) (b : ι → ℝ) :
    A (∑ i,b i • P i) (∑ i,b i • P i) ≤
      (∑ i,b i^2)*(∑ i,A (P i) (P i)) := by
  have hh := Finset.sum_nonneg (s := (Finset.univ : Finset ι)) fun i _ =>
    Finset.sum_nonneg (s := (Finset.univ : Finset ι)) fun j _ => hA (b i • P j - b j • P i)
  have h (i j : ι) : A (b i • P j - b j • P i) (b i • P j - b j • P i) =
      b i^2*A (P j) (P j)+b j^2*A (P i) (P i)-2*(b i*b j*A (P i) (P j)) := by
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [hsym (P j) (P i)]
    ring
  simp only [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hh
  have he : A (∑ i,b i • P i) (∑ i,b i • P i) =
      ∑ i,∑ j,b i*b j*A (P i) (P j) := by
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    simp only [Finset.mul_sum]
    congr 1
    funext i
    congr 1
    funext j
    rw [hsym (P j) (P i)]
    ring
  rw [he]
  linarith

end OrientedLines

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d) {Ω ι : Type*} [MeasurableSpace Ω]
  [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The expected energy of a linear combination of data is bounded by the
sum of the expected energies of the individual data, times the squared
Euclidean norm of the coefficients. -/
theorem integral_coarseForm_sum_le (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ)
    (P : ι → Datum d) (b : ι → ℝ) :
    (∫ ω, U.coarseForm σ (κ ω) (∑ i,b i • P i).1 (∑ i,b i • P i).2 ∂μ) ≤
      (∑ i,b i^2)*(∑ i,∫ ω, U.coarseForm σ (κ ω) (P i).1 (P i).2 ∂μ) := by
  let A := U.meanCoarseBilHom μ hU hσ hκm hκ
  have he (Q : Datum d) : A Q Q = ∫ ω, U.coarseForm σ (κ ω) Q.1 Q.2 ∂μ := by
    change (∫ ω, U.coarseBil hU hσ (κ ω) Q Q ∂μ) = _
    apply integral_congr_ae
    filter_upwards [] with ω
    exact (U.coarseForm_eq_coarseBil hU hσ (κ ω) Q).symm
  have h := OrientedLines.bilinear_sum_self_le A (U.meanCoarseBil_nonneg μ hU hσ κ)
    (U.meanCoarseBil_comm μ hU hσ κ) P b
  simp only [he] at h
  exact h

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d) {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The expected squared second-potential gradient for arbitrary normalized
data is bounded by the sum of the paired energies. -/
theorem integral_normalized_residual_le (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ)
    (a : Fin d → ℝ) (b : Fin d ⊕ Fin d → ℝ) :
    let σ := fun (_ : Site d) (_ : Fin d) => ν
    let hσ := fun (_ : Site d) (_ : Fin d) => hν
    let P : Fin d ⊕ Fin d → Datum d := Sum.elim
      (fun i => (Pi.single i (Real.sqrt (a i))⁻¹,0))
      (fun i => (0,Pi.single i (Real.sqrt (a i))))
    let D := ∑ i : Fin d, ((∫ ω,U.coarseForm σ (κ ω) (P (Sum.inl i)).1 0 +
        U.coarseForm σ (κ ω) 0 (P (Sum.inr i)).2 ∂μ)-2)
    let r := fun ω => U.residual σ (κ ω) (U.minimiser hU hσ (κ ω) (∑ j,b j • P j))
    Integrable (fun ω => U.edgeInner (r ω) (r ω)) μ ∧
    ν*(∫ ω, U.edgeInner (r ω) (r ω) ∂μ) ≤ (∑ i,b i^2)*(2*d + D) := by
  dsimp only
  let σ := fun (_ : Site d) (_ : Fin d) => ν
  let hσ := fun (_ : Site d) (_ : Fin d) => hν
  let P : Fin d ⊕ Fin d → Datum d := Sum.elim
    (fun i => (Pi.single i (Real.sqrt (a i))⁻¹,0))
    (fun i => (0,Pi.single i (Real.sqrt (a i))))
  have hE := U.integrable_coarseForm (fun x i => (hσ x i).le) hκm hκ
  obtain ⟨hI,hL⟩ := U.integral_minimiser_residual_le hU hν hκm (∑ j,b j • P j) (hE _)
  refine ⟨hI,hL.trans ?_⟩
  apply (U.integral_coarseForm_sum_le hU hσ hκm hκ P b).trans_eq
  congr 1
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have he (i : Fin d) : (∫ ω,U.coarseForm σ (κ ω) (P (Sum.inl i)).1 0 +
        U.coarseForm σ (κ ω) 0 (P (Sum.inr i)).2 ∂μ) =
      (∫ ω,U.coarseForm σ (κ ω) (P (Sum.inl i)).1 (P (Sum.inl i)).2 ∂μ) +
        (∫ ω,U.coarseForm σ (κ ω) (P (Sum.inr i)).1 (P (Sum.inr i)).2 ∂μ) := by
    exact integral_add (hE (P (Sum.inl i))) (hE (P (Sum.inr i)))
  change _ = 2*d + ∑ i : Fin d, ((∫ ω,U.coarseForm σ (κ ω) (P (Sum.inl i)).1 0 +
        U.coarseForm σ (κ ω) 0 (P (Sum.inr i)).2 ∂μ)-2)
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end OrientedLines.Discrete.Box

namespace OrientedLines
variable {dfix : ℕ}
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- Both estimates in (pot), with an explicit scale-dependent constant and
the trace of the normalized expected gradient block. The hypothesis on the
flux diagonals is the defining normalization furnished by
`exists_cutoff_flux_normalisation`. -/
theorem integral_cutoff_normalized_potentials_le (U : Box 3) (R : ℕ) (hR : 1 ≤ R)
    (hsize : ∀ j, U.size j = R) (hU : 0 < U.volume)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    {c s ν : ℝ} (hc : 0 < c)
    (hσ : ∀ i j, 1 ≤ σ i j) (hs : ∀ i j, σ i j ≤ s)
    (hν : 3 ≤ ν) (hνs : ν ≤ s)
    (hrange : c*s^(3/2:ℝ) ≤ 1+Real.log (R:ℝ))
    (b : Axis ⊕ Axis → ℝ) :
    let a := fun i : Axis => if (i : ℕ) < dfix then s else ν
    let P : Axis ⊕ Axis → Datum 3 := Sum.elim
      (fun i => (Pi.single i (Real.sqrt (a i))⁻¹,0))
      (fun i => (0,Pi.single i (Real.sqrt (a i))))
    let K := fun j => ballComplCutoff (T := 2*Real.pi)
      (fun k => zero_lt_one.trans_le (hσ j k)) (Real.sqrt_pos.2
        (show 0 < ((R:ℝ)^2)⁻¹ by positivity))
    let κ := fun ω => stationaryPlaquette (streamCoeff (fun j k => multiplierField j (cutLp (K j) k))) ω
    let hν' : ∀ (x : Site 3) (i : Axis), 0 < (fun _ _ => ν) x i := fun _ _ => by linarith
    let B : Matrix Axis Axis ℝ := Matrix.of fun i j =>
      U.meanCoarseBil (environmentLaw dfix) hU hν' κ (Pi.single i 1,0) (Pi.single j 1,0)
    let D := Matrix.diagonal fun i => (Real.sqrt (a i))⁻¹
    let δ := (D*B*D-1).trace
    let u := fun ω => U.minimisingPotential hU hν' (κ ω) (∑ i, b i • P i)
    let r := fun ω => U.residual (fun _ _ => ν) (κ ω) (U.minimiser hU hν' (κ ω) (∑ i,b i • P i))
    (∀ i, (∫ ω,U.coarseForm (fun _ _ => ν) (κ ω) 0 (Pi.single i (Real.sqrt (a i))) ∂environmentLaw dfix) = 1) →
    0 ≤ δ ∧
    Integrable (fun ω => U.inner (u ω) (u ω)) (environmentLaw dfix) ∧
    Integrable (fun ω => U.edgeInner (r ω) (r ω)) (environmentLaw dfix) ∧
    (∫ ω, U.inner (u ω) (u ω) ∂environmentLaw dfix)/(R:ℝ)^2 ≤
      (∑ i,b i^2)*(20*δ/ν+
        (30+2688*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2)))/s) ∧
    (∫ ω, U.edgeInner (r ω) (r ω) ∂environmentLaw dfix) ≤
      (∑ i,b i^2)*(6*(1+δ)/ν) := by
  dsimp only
  intro hflux
  let a := fun i : Axis => if (i:ℕ) < dfix then s else ν
  let P : Axis ⊕ Axis → Datum 3 := Sum.elim
      (fun i => (Pi.single i (Real.sqrt (a i))⁻¹,0))
      (fun i => (0,Pi.single i (Real.sqrt (a i))))
  let K := fun j => ballComplCutoff (T := 2*Real.pi)
      (fun k => zero_lt_one.trans_le (hσ j k)) (Real.sqrt_pos.2
        (show 0 < ((R:ℝ)^2)⁻¹ by positivity))
  let κ := fun ω => stationaryPlaquette (streamCoeff (fun j k => multiplierField j (cutLp (K j) k))) ω
  let hν' : ∀ (x : Site 3) (i : Axis), 0 < (fun _ _ => ν) x i := fun _ _ => by linarith
  let μ := environmentLaw dfix
  let E := fun (i : Axis) ω => U.coarseForm (fun _ _ => ν) (κ ω) (P (Sum.inl i)).1 0 +
      U.coarseForm (fun _ _ => ν) (κ ω) 0 (P (Sum.inr i)).2
  let L := 2688*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2))
  let e := ∑ i, ((∫ ω, E i ω ∂μ)-2)
  have hν0 : 0 < ν := by linarith
  have hs0 : 0 < s := by linarith
  have hm := measurable_cutoff_plaquette σ K
  have hk (x : Site 3) (i j : Axis) := (memLp_cutoff_plaquette σ K x i j).mono_exponent (show (2:ENNReal) ≤ 4 by norm_num)
  have htrace := U.sum_normalized_pair_defect_eq_trace hU hν' hm hk a hflux
  rw [← htrace]
  have hEp (i : Axis) : Integrable (E i) μ :=
    (U.integrable_coarseForm (fun _ _ => hν0.le) hm hk (P (Sum.inl i))).add
      (U.integrable_coarseForm (fun _ _ => hν0.le) hm hk (P (Sum.inr i)))
  have he0 : 0 ≤ e := by
    apply Finset.sum_nonneg
    intro i hi
    have ha : 0 < a i := by dsimp [a]; split <;> linarith
    have hdot : ∑ j : Axis, (P (Sum.inl i)).1 j * (P (Sum.inr i)).2 j = 1 := by
      have hh (j : Axis) : (P (Sum.inl i)).1 j * (P (Sum.inr i)).2 j = if j=i then 1 else 0 := by
        by_cases hj : j=i <;> simp [P,hj,(Real.sqrt_pos.2 ha).ne']
      simp [hh]
    have hpt (ω : Environment dfix) : 2 ≤ E i ω := by
      have h := U.two_dot_le_coarseForm_add hU (fun j => by rw [hsize]; omega) hν' (κ ω)
        (P (Sum.inl i)).1 (P (Sum.inr i)).2
      rwa [hdot,mul_one] at h
    have h := integral_mono (integrable_const (2:ℝ)) (hEp i) hpt
    simpa [sub_nonneg] using h
  obtain ⟨hI,h1⟩ := integral_normalized_potential_le U R hR hsize hU σ hc hσ hs hν hνs hrange b
  obtain ⟨hJ,h2⟩ := U.integral_normalized_residual_le (μ := μ) hU hν0 hm hk a b
  refine ⟨he0,hI,hJ,?_,?_⟩
  · let X := ∫ ω,U.inner (U.minimisingPotential hU hν' (κ ω) (∑ i,b i • P i))
        (U.minimisingPotential hU hν' (κ ω) (∑ i,b i • P i)) ∂μ
    change X/(R:ℝ)^2 ≤ (∑ i,b i^2)*(20*e/ν+(30+L)/s)
    have h1' : ν*(X/(R:ℝ)^2) ≤ (∑ i,b i^2)*(20*e+30*ν/s+L/s) := by
      rw [← mul_div_assoc]
      exact h1
    have hL : 0 ≤ L/s := by dsimp [L]; positivity
    have hL' : L/s ≤ ν*(L/s) := by nlinarith
    apply (mul_le_mul_iff_right₀ hν0).1
    refine h1'.trans ?_
    have hcoeff : 0 ≤ ∑ i,b i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hscalar : 20*e+30*ν/s+L/s ≤ ν*(20*e/ν+(30+L)/s) := by
      calc
        _ ≤ 20*e+30*ν/s+ν*(L/s) := by linarith
        _ = _ := by field_simp; ring
    calc
      _ ≤ (∑ i,b i^2)*(ν*(20*e/ν+(30+L)/s)) := mul_le_mul_of_nonneg_left hscalar hcoeff
      _ = _ := by ring
  · let r := fun ω => U.residual (fun _ _ => ν) (κ ω) (U.minimiser hU hν' (κ ω) (∑ i,b i • P i))
    let Y := ∫ ω, U.edgeInner (r ω) (r ω) ∂μ
    change Y ≤ (∑ i,b i^2)*(6*(1+e)/ν)
    change ν*Y ≤ (∑ i,b i^2)*(2*(3:ℝ)+e) at h2
    have h2' : ν*Y ≤ (∑ i,b i^2)*(6+e) := by norm_num at h2 ⊢; exact h2
    have hcoeff : 0 ≤ ∑ i,b i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hbound : (∑ i,b i^2)*(6+e) ≤ (∑ i,b i^2)*(6*(1+e)) :=
      mul_le_mul_of_nonneg_left (by linarith) hcoeff
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hν0).2
    rw [mul_comm]
    exact h2'.trans hbound

end OrientedLines

namespace OrientedLines
variable {dfix : ℕ}
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- Product bound in Lemma 4.3 for any deterministic spatial contraction. -/
theorem integral_cutoff_normalized_potential_product_le (U : Box 3) (R : ℕ) (hR : 1 ≤ R)
    (hsize : ∀ j, U.size j = R) (hU : 0 < U.volume)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    {c s ν : ℝ} (hc : 0 < c)
    (hσ : ∀ i j, 1 ≤ σ i j) (hs : ∀ i j, σ i j ≤ s)
    (hν : 3 ≤ ν) (hνs : ν ≤ s)
    (hrange : c*s^(3/2:ℝ) ≤ 1+Real.log (R:ℝ))
    (b b' : Axis ⊕ Axis → ℝ)
    (M : Site 3 → (Site 3 × Axis) → ℝ)
    (hM : ∀ r : Site 3 → Axis → ℝ,
      U.inner (fun x => ∑ e ∈ U.edges, M x e*r e.1 e.2)
        (fun x => ∑ e ∈ U.edges, M x e*r e.1 e.2) ≤ U.edgeInner r r) :
    let a := fun i : Axis => if (i : ℕ) < dfix then s else ν
    let P : Axis ⊕ Axis → Datum 3 := Sum.elim
      (fun i => (Pi.single i (Real.sqrt (a i))⁻¹,0))
      (fun i => (0,Pi.single i (Real.sqrt (a i))))
    let K := fun j => ballComplCutoff (T := 2*Real.pi)
      (fun k => zero_lt_one.trans_le (hσ j k)) (Real.sqrt_pos.2
        (show 0 < ((R:ℝ)^2)⁻¹ by positivity))
    let κ := fun ω => stationaryPlaquette (streamCoeff (fun j k => multiplierField j (cutLp (K j) k))) ω
    let hν' : ∀ (x : Site 3) (i : Axis), 0 < (fun _ _ => ν) x i := fun _ _ => by linarith
    let B : Matrix Axis Axis ℝ := Matrix.of fun i j =>
      U.meanCoarseBil (environmentLaw dfix) hU hν' κ (Pi.single i 1,0) (Pi.single j 1,0)
    let D := Matrix.diagonal fun i => (Real.sqrt (a i))⁻¹
    let δ := (D*B*D-1).trace
    let u := fun ω x => (U.minimisingPotential hU hν' (κ ω) (∑ i, b i • P i) : Site 3 → ℝ) x/R
    let r := fun ω => U.residual (fun _ _ => ν) (κ ω) (U.minimiser hU hν' (κ ω) (∑ i,b' i • P i))
    let C := 30+2688*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2))
    let v := fun ω x => ∑ e ∈ U.edges, M x e*r ω e.1 e.2
    (∀ i, (∫ ω,U.coarseForm (fun _ _ => ν) (κ ω) 0 (Pi.single i (Real.sqrt (a i))) ∂environmentLaw dfix) = 1) →
    δ ≤ 1 →
    Integrable (fun ω => U.inner (u ω) (v ω)) (environmentLaw dfix) ∧
    |∫ ω,U.inner (u ω) (v ω) ∂environmentLaw dfix| ≤
      Real.sqrt (6*C)*Real.sqrt ((s⁻¹+δ/ν)*(ν⁻¹*(1+δ)))*
        Real.sqrt (∑ i,b i^2)*Real.sqrt (∑ i,b' i^2) ∧
    |∫ ω,U.inner (u ω) (v ω) ∂environmentLaw dfix| ≤
      Real.sqrt (12*C)*((Real.sqrt (ν*s))⁻¹+Real.sqrt δ/ν)*
        Real.sqrt (∑ i,b i^2)*Real.sqrt (∑ i,b' i^2) := by
  dsimp only
  intro hflux hδ
  let a := fun i : Axis => if (i:ℕ) < dfix then s else ν
  let P : Axis ⊕ Axis → Datum 3 := Sum.elim
      (fun i => (Pi.single i (Real.sqrt (a i))⁻¹,0))
      (fun i => (0,Pi.single i (Real.sqrt (a i))))
  let K := fun j => ballComplCutoff (T := 2*Real.pi)
      (fun k => zero_lt_one.trans_le (hσ j k)) (Real.sqrt_pos.2
        (show 0 < ((R:ℝ)^2)⁻¹ by positivity))
  let κ := fun ω => stationaryPlaquette (streamCoeff (fun j k => multiplierField j (cutLp (K j) k))) ω
  let hν' : ∀ (x : Site 3) (i : Axis), 0 < (fun _ _ => ν) x i := fun _ _ => by linarith
  let μ := environmentLaw dfix

  let B : Matrix Axis Axis ℝ := Matrix.of fun i j =>
    U.meanCoarseBil μ hU hν' κ (Pi.single i 1,0) (Pi.single j 1,0)
  let D := Matrix.diagonal fun i => (Real.sqrt (a i))⁻¹
  let δ := (D*B*D-1).trace
  let C := 30+2688*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2))
  let w := fun ω => U.minimisingPotential hU hν' (κ ω) (∑ i,b i • P i)
  let u := fun ω x => (w ω : Site 3 → ℝ) x/R
  let r := fun ω => U.residual (fun _ _ => ν) (κ ω) (U.minimiser hU hν' (κ ω) (∑ i,b' i • P i))
  let v := fun ω x => ∑ e ∈ U.edges,M x e*r ω e.1 e.2
  have hν0 : 0 < ν := by linarith
  have hs0 : 0 < s := by linarith
  have hC : 20 ≤ C := by
    have h : 0 ≤ 2688*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2)) := by positivity
    dsimp [C]
    linarith
  obtain ⟨hδ0,hI,_,h1,_⟩ := integral_cutoff_normalized_potentials_le U R hR hsize hU σ hc hσ hs hν hνs hrange b hflux
  obtain ⟨_,_,hJ,_,h2⟩ := integral_cutoff_normalized_potentials_le U R hR hsize hU σ hc hσ hs hν hνs hrange b' hflux
  change 0 ≤ δ at hδ0
  change δ ≤ 1 at hδ
  have hu (x : Site 3) : Measurable fun ω => u ω x :=
    (U.measurable_minimisingPotential_apply hU hν' (measurable_cutoff_plaquette σ K) _ x).div_const _
  have hr (x : Site 3) (i : Axis) : Measurable fun ω => r ω x i :=
    U.measurable_minimiser_residual_apply hU hν0 (measurable_cutoff_plaquette σ K) _ x i
  have hv (x : Site 3) : Measurable fun ω => v ω x :=
    Finset.measurable_sum _ fun e _ => measurable_const.mul (hr e.1 e.2)
  have he (ω : Environment dfix) : U.inner (u ω) (u ω) = U.inner (w ω) (w ω)/(R:ℝ)^2 := by
    unfold Box.inner
    calc
      _ = (∑ x ∈ U.vertices,U.vertexWeight x * (w ω : Site 3 → ℝ) x * (w ω : Site 3 → ℝ) x / (R:ℝ)^2)/U.volume := by
        congr 1
        apply Finset.sum_congr rfl
        intro x hx
        dsimp [u]
        ring
      _ = _ := by rw [← Finset.sum_div]; ring
  have hI' : Integrable (fun ω => U.inner (u ω) (u ω)) μ := by
    simpa only [he] using hI.div_const ((R:ℝ)^2)
  obtain ⟨hInt,hprod⟩ := U.abs_integral_inner_contraction_le hu hv hI' hJ (fun ω => hM (r ω))
  refine ⟨hInt,?_⟩
  have h1' : (∫ ω,U.inner (u ω) (u ω) ∂μ) ≤
      (∑ i,b i^2)*(C*(s⁻¹+δ/ν)) := by
    simp_rw [he]
    rw [integral_div]
    exact h1.trans (mul_le_mul_of_nonneg_left (by
      change 20*δ/ν+C/s ≤ C*(s⁻¹+δ/ν)
      have hh := mul_le_mul_of_nonneg_right hC (div_nonneg hδ0 hν0.le)
      rw [mul_div_assoc,mul_add,← div_eq_mul_inv]
      linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have h2' : (∫ ω,U.edgeInner (r ω) (r ω) ∂μ) ≤
      (∑ i,b' i^2)*(6*(1+δ)/ν) := h2
  have hmid : |∫ ω,U.inner (u ω) (v ω) ∂μ| ≤
      Real.sqrt (6*C)*Real.sqrt ((s⁻¹+δ/ν)*(ν⁻¹*(1+δ)))*
        Real.sqrt (∑ i,b i^2)*Real.sqrt (∑ i,b' i^2) := hprod.trans (by
    calc
      _ ≤ Real.sqrt ((∑ i,b i^2)*(C*(s⁻¹+δ/ν))) *
          Real.sqrt ((∑ i,b' i^2)*(6*(1+δ)/ν)) :=
        mul_le_mul (Real.sqrt_le_sqrt h1') (Real.sqrt_le_sqrt h2') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (6*C)*Real.sqrt ((s⁻¹+δ/ν)*(ν⁻¹*(1+δ)))*
          Real.sqrt (∑ i,b i^2)*Real.sqrt (∑ i,b' i^2) := by
        have hb : 0 ≤ ∑ i,b i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        have hb' : 0 ≤ ∑ i,b' i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        have hC0 : 0 ≤ C := by linarith
        have he : 6*(1+δ)/ν = 6*(ν⁻¹*(1+δ)) := by ring
        simp only [he,Real.sqrt_mul hb, Real.sqrt_mul hb',Real.sqrt_mul hC0,
          Real.sqrt_mul (by norm_num : 0 ≤ (6:ℝ)),Real.sqrt_mul (by positivity : 0 ≤ s⁻¹+δ/ν)]
        ring
  )
  refine ⟨hmid,hmid.trans ?_⟩
  calc
    _ ≤ _ := by
      have h := sqrt_potprod_le hs0 hν0 hδ0 hδ
      have hh := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (6*C))
      have hC0 : 0 ≤ C := by linarith
      have he : Real.sqrt (6*C)*Real.sqrt 2 = Real.sqrt (12*C) := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ 6*C)]
        congr 1
        ring
      have hh' : Real.sqrt (6*C)*Real.sqrt ((s⁻¹+δ/ν)*(ν⁻¹*(1+δ))) ≤
          Real.sqrt (12*C)*((Real.sqrt (ν*s))⁻¹+Real.sqrt δ/ν) := by
        calc
          _ ≤ _ := hh
          _ = _ := by rw [← mul_assoc (Real.sqrt (6*C)) (Real.sqrt 2),he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh' (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end OrientedLines
