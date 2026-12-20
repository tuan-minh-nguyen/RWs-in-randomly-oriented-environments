module

public import OrientedLines.Discrete.Box
public import Mathlib.Analysis.Real.Sqrt

/-! # Dyadic lengths and reference matrices in Proposition 4.1. -/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset

/-- The cube with lower corner zero and side length L. -/
def originCube (L : ℕ) : Box 3 := ⟨0,fun _=>L⟩

/-- Counts of slabs and cubes in a fine rectangle, respectively. -/
def slabCounts (β : ℕ) : Fin 3→ℕ := fun i=>if i=2 then β else 1
def fineCubeCounts (β c : ℕ) : Fin 3→ℕ := fun i=>if i=2 then c else β*c

theorem slabCounts_pos {β : ℕ} (hβ : 0<β) : ∀ i,0<slabCounts β i := by
  intro i
  unfold slabCounts
  split <;> omega

theorem fineCubeCounts_pos {β c : ℕ} (hβ : 0<β) (hc : 0<c) : ∀ i,0<fineCubeCounts β c i := by
  intro i
  unfold fineCubeCounts
  split
  · exact hc
  · exact Nat.mul_pos hβ hc

/-- The exact integer dimensions of the aligned partition of D_L. -/
theorem contraction_cube_sizes (a β b c : ℕ) (i : Fin 3) :
    (originCube (4*(a*β*c)*b)).size i=slabCounts β i*(4*b)*(fineCubeCounts β c i*a) := by
  unfold originCube slabCounts fineCubeCounts
  split <;> simp only <;> ring

/-- The geometric inequalities used in the rectangular estimates, including
the anisotropic third side. The conditions on s are valid for the two
choices of the reference symmetric matrix in the manuscript. -/
theorem contraction_geometry_bounds (a β b c : ℕ)
    (ha : 0<a) (hβ : 0<β) (hb : 0<b) (hc : 0<c)
    {sbar : ℝ} (hsbar : 0<sbar)
    (s : Fin 3→ℝ)
    (hsh : ∀ i, i≠2 → s i=sbar)
    (hslo : sbar≤(β:ℝ)^2*s 2) (hshi : (β:ℝ)^2*s 2≤4*sbar) :
    let ℓ : ℝ := (a:ℝ)*β*c
    let L : ℝ := 4*ℓ*b
    (∀ i,((fineCubeCounts β c i*a:ℕ):ℝ)^2≤(ℓ^2/sbar)*s i) ∧
    (∀ i,((4*b*fineCubeCounts β c i*a:ℕ):ℝ)^2≤(L^2/sbar)*s i) ∧
    (∀ i,L≤(β:ℝ)*((4*b*fineCubeCounts β c i*a:ℕ):ℝ)) ∧
    (∀ i,s i/((4*b*fineCubeCounts β c i*a:ℕ):ℝ)^2≤4*sbar/L^2) ∧
    (∀ i,((fineCubeCounts β c i*a:ℕ):ℝ)/((4*b*fineCubeCounts β c i*a:ℕ):ℝ)≤ℓ/L) := by
  let ℓ : ℝ := (a:ℝ)*β*c
  let L : ℝ := 4*ℓ*b
  have hℓ : 0<ℓ := by dsimp [ℓ]; positivity
  have hL : 0<L := by dsimp [L]; positivity
  have hβ' : (1:ℝ)≤β := by exact_mod_cast hβ
  have hQ (i : Fin 3) : ((fineCubeCounts β c i*a:ℕ):ℝ)=if i=2 then ℓ/(β:ℝ) else ℓ := by
    unfold fineCubeCounts
    split <;> push_cast
    · dsimp [ℓ]
      field_simp
    · dsimp [ℓ]
      ring
  have hW (i : Fin 3) : ((4*b*fineCubeCounts β c i*a:ℕ):ℝ)=if i=2 then L/(β:ℝ) else L := by
    rw [show (4*b*fineCubeCounts β c i*a:ℕ)=4*b*(fineCubeCounts β c i*a) by ring]
    rw [Nat.cast_mul,hQ]
    push_cast
    split <;> dsimp [L] <;> ring
  have hside (t : ℝ) (ht : 0<t) (i : Fin 3) :
      (if i=2 then t/(β:ℝ) else t)^2≤(t^2/sbar)*s i := by
    split
    · rename_i hi
      subst i
      rw [div_pow,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hsbar]
      have hh := mul_le_mul_of_nonneg_right hslo (sq_nonneg t)
      nlinarith only [hh]
    · rename_i hi
      rw [hsh i hi]
      field_simp
      exact le_rfl
  refine ⟨fun i=>by rw [hQ]; exact hside ℓ hℓ i,
    fun i=>by rw [hW]; exact hside L hL i,?_,?_,?_⟩
  · intro i
    rw [hW]
    split
    · dsimp [L,ℓ]
      field_simp
      exact le_rfl
    · exact le_mul_of_one_le_left hL.le hβ'
  · intro i
    rw [hW]
    split
    · rename_i hi
      subst i
      rw [div_pow,div_div_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := mul_le_mul_of_nonneg_right hshi (sq_nonneg L)
      nlinarith only [hh]
    · rename_i hi
      rw [hsh i hi]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg L)
  · intro i
    rw [hQ,hW]
    by_cases hi : i=2
    · simp only [if_pos hi]
      field_simp
      change ℓ*4*(b:ℝ)≤4*ℓ*(b:ℝ)
      ring_nf
      exact le_rfl
    · simp only [if_neg hi]
      change ℓ/L≤ℓ/L
      exact le_rfl


/-- Divisibility of dyadic lengths under the three scale inequalities. -/
theorem contraction_dyadic_factors (R a β ℓ L : ℕ)
    (hR : ∃ j : ℕ,R=2^j) (ha : ∃ j : ℕ,a=2^j) (hβ : ∃ j : ℕ,β=2^j)
    (hℓ : ∃ j : ℕ,ℓ=2^j) (hL : ∃ j : ℕ,L=2^j)
    (hRa : R≤a) (haβ : a*β≤ℓ) (hℓL : 4*ℓ≤L) :
    (R∣a) ∧ ∃ b c : ℕ,0<b ∧ 0<c ∧ ℓ=a*β*c ∧ L=4*ℓ*b := by
  obtain ⟨jR,rfl⟩ := hR
  obtain ⟨ja,rfl⟩ := ha
  obtain ⟨jβ,rfl⟩ := hβ
  obtain ⟨jℓ,rfl⟩ := hℓ
  obtain ⟨jL,rfl⟩ := hL
  have h₁ : jR≤ja := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hRa
  have h₂ : ja+jβ≤jℓ := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (by simpa [pow_add] using haβ)
  have h₃ : 2+jℓ≤jL := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (by simpa [pow_add] using hℓL)
  refine ⟨Nat.pow_dvd_pow 2 h₁,2^(jL-(2+jℓ)),2^(jℓ-(ja+jβ)),by positivity,by positivity,?_,?_⟩
  · rw [←pow_add,←pow_add,Nat.add_sub_of_le h₂]
  · rw [show 4=2^2 by decide,←pow_add,←pow_add,Nat.add_sub_of_le h₃]


/-- Both reference matrices of Proposition 4.1 satisfy the same scalar
bounds. The second alternative is the isotropic choice. -/
theorem contraction_reference_conditions {β : ℕ} (hβ : 0<β)
    {ν sbar : ℝ} (hν : 0<ν) (hsbar : ν≤sbar)
    (s : Fin 3→ℝ)
    (hchoice : ((∀ i≠(2:Fin 3),s i=sbar) ∧ s 2=ν ∧
      Real.sqrt (sbar/ν)≤(β:ℝ) ∧ (β:ℝ)<2*Real.sqrt (sbar/ν)) ∨
      (β=1 ∧ ∀ i,s i=sbar)) :
    (∀ i,0<s i) ∧ (∀ i,ν≤s i) ∧ (∀ i≠(2:Fin 3),s i=sbar) ∧
      (∀ i,sbar≤(β:ℝ)^2*s i) ∧ (β:ℝ)^2*s 2≤4*sbar := by
  have hs : 0<sbar:=hν.trans_le hsbar
  have hβ' : (1:ℝ)≤β := by exact_mod_cast hβ
  rcases hchoice with ⟨hsh,hsv,hlo,hhi⟩|⟨rfl,hiso⟩
  · have hsq : (Real.sqrt (sbar/ν))^2=sbar/ν := Real.sq_sqrt (by positivity)
    have hl := pow_le_pow_left₀ (Real.sqrt_nonneg (sbar/ν)) hlo 2
    rw [hsq,div_le_iff₀ hν] at hl
    have hh := pow_le_pow_left₀ (show (0:ℝ)≤β by positivity) hhi.le 2
    rw [mul_pow,hsq,←mul_div_assoc,le_div_iff₀ hν] at hh
    have hsh' : ∀ i,ν≤s i := by
      intro i
      by_cases hi : i=2
      · rw [hi,hsv]
      · rw [hsh i hi]
        exact hsbar
    refine ⟨fun i=>hν.trans_le (hsh' i),hsh',hsh,?_,?_⟩
    · intro i
      by_cases hi : i=2
      · rw [hi,hsv]
        exact hl
      · rw [hsh i hi]
        have hb : (1:ℝ)≤(β:ℝ)^2 := by nlinarith [sq_nonneg ((β:ℝ)-1)]
        nlinarith only [mul_le_mul_of_nonneg_right hb hs.le]
    · rw [hsv]
      norm_num at hh
      exact hh
  · simp only [hiso,Nat.cast_one,one_pow,one_mul]
    exact ⟨fun _=>hs,fun _=>hsbar,fun _ _=>True.intro,fun _=>le_rfl,by linarith⟩

end OrientedLines.Discrete.Box
