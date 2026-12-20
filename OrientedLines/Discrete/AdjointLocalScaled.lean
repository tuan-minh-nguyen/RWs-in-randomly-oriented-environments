module

public import OrientedLines.Discrete.SlabQuantitative
public import OrientedLines.Analysis.ContractionConstants

/-! # Local flux estimate with its length-scale dependence. -/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset
variable (U : Box 3)
variable (n m r : Fin 3→ℕ) (hn : ∀ i,0<n i) (hm : ∀ i,0<m i) (hr : ∀ i,0<r i)
variable (hsize : ∀ i,U.size i=n i*m i*r i)
local notation "S" => U.coarseUniformPartition n m r hn hm hr hsize
local notation "P" => U.fineUniformPartition n m r hn hm hr hsize
local notation "Q" => U.subUniformPartition n m r hn hm hr hsize

set_option maxHeartbeats 1000000 in
/-- The local flux estimate with the manuscript's quantitative length dependence,
from the anisotropic Poincaré bounds on the slabs and fine cells. -/
theorem local_flux_bound_scaled
    (hU : 0<U.volume) {ν sbar C C₀ a ℓ L β K : ℝ}
    (hν : 0<ν) (hsbar : 0<sbar) (hC : 1≤C) (hC₀ : 1≤C₀)
    (ha : 0≤a) (hℓ : 0≤ℓ) (hL : 0<L) (hℓL : ℓ≤L)
    (hβ : 0≤β) (haβ : a*β≤ℓ) (hβℓ : β≤ℓ) (hK : 0≤K)
    (hder : ∀ x,|deriv slabProfile x|≤C) (hder₂ : ∀ x,|deriv (deriv slabProfile) x|≤C)
    (κ : Site 3→Fin 3→Fin 3→ℝ) (z : Site 3→ℝ)
    (hz : ∀ x∈U.interior,U.adjDiv (U.adjointFlux ν κ z) x=0)
    (hκ : ∀ p : ↥U.plaquettes,|κ p.val.1 p.val.2.1 p.val.2.2|≤K)
    (s : Fin 3→ℝ) (hs : ∀ i,0<s i)
    (hsν : ∀ i,ν≤s i) (hsβ : ∀ i,sbar≤β^2*s i)
    (hW : ∀ k i,L≤β*(((S).cell k).size i:ℝ))
    (hweight : ∀ k i,s i/(((S).cell k).size i:ℝ)^2≤4*sbar/L^2)
    (hratio : ∀ k j i,(((Q k).cell j).size i:ℝ)/(((S).cell k).size i:ℝ)≤ℓ/L)
    (hvar₁ : ∀ k j,((Q k).cell j).inner (fun y=>z y-((Q k).cell j).inner z 1)
      (fun y=>z y-((Q k).cell j).inner z 1)≤
      (63*a^2+36*C₀*ν*ℓ^2/sbar)*((Q k).cell j).edgeInner (grad z) (grad z))
    (hvar₂ : ∀ k,((S).cell k).inner (fun y=>z y-((S).cell k).inner z 1)
      (fun y=>z y-((S).cell k).inner z 1)≤
      (63*a^2+36*C₀*ν*L^2/sbar)*((S).cell k).edgeInner (grad z) (grad z)) :
    let H := 100*C*(1+3*C)*(C₀+1)
    ν*U.edgeInner (fun x i=>edgeAvg ((S).glue (S).slabCutoffs) x i*grad z x i) (grad z)≤
      H*Real.sqrt (ν*U.edgeInner (grad z) (grad z))*
        Real.sqrt (∑ j : (P).Index,(P).cellFraction j*(∑ i,(s i)⁻¹*
          (((P).cell j).edgeMean (((P).cell j).adjointFlux ν κ z) i)^2))+
      (54*H+18*C)*(ℓ/L)*(1+K/ν)*(ν*U.edgeInner (grad z) (grad z)) := by
  let H := 100*C*(1+3*C)*(C₀+1)
  let u := a*Real.sqrt sbar/L
  let v := ℓ*Real.sqrt ν/L
  let w := Real.sqrt ν
  let ρ := ℓ/L
  let A := min ν⁻¹ (β^2/sbar)
  let D := 18*(ν+K)*Real.sqrt A
  let δ := C*β/L
  have hCn : 0≤C := by linarith
  have hH : 0≤H := by dsimp [H]; positivity
  have hu : 0≤u := by dsimp [u]; positivity
  have hv : 0≤v := by dsimp [v]; positivity
  have hw : 0≤w := Real.sqrt_nonneg _
  have hρ : 0≤ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ≤1 := (div_le_one hL).mpr hℓL
  have hv' : v=ρ*w := by dsimp [v,ρ,w]; ring
  have hA : 0≤A := le_min (inv_nonneg.mpr hν.le) (by positivity)
  have hD : 0≤D := by dsimp [D]; positivity
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have hconst := _root_.OrientedLines.contraction_cutoff_constants hC hC₀ hu hv hw hρ hρ₁ hv'
  change 12*C^2*(63*u^2+36*C₀*w^2)≤(H*(w+u))^2 ∧
    24*C^2*(63*u^2+36*C₀*v^2)+24*(C*(1+3*C))^2*ρ^2*(63*u^2+36*C₀*w^2)≤
      (H*(v+u))^2 at hconst
  have hnorm := U.slabCutoffs_weightedEdgeSq_bounds n m r hn hm hr hsize z s
    (fun i=>(hs i).le) hCn hρ (show 0≤4*sbar/L^2 by positivity) hder hder₂ hweight hratio hvar₁ hvar₂
  have hsqrt : (Real.sqrt sbar)^2=sbar := Real.sq_sqrt hsbar.le
  have hνsqrt : (Real.sqrt ν)^2=ν := Real.sq_sqrt hν.le
  have hnorm' : U.weightedEdgeSq s ((S).cutoffField (S).slabCutoffs z)≤
      (H*w+H*u)^2*U.edgeInner (grad z) (grad z) := by
    refine hnorm.1.trans (mul_le_mul_of_nonneg_right ?_ (U.edgeInner_self_nonneg _))
    have he : (3:ℝ)*(C^2*(4*sbar/L^2))*(63*a^2+36*C₀*ν*L^2/sbar)=
        12*C^2*(63*u^2+36*C₀*w^2) := by
      dsimp [u,w]
      rw [div_pow,mul_pow,hsqrt,hνsqrt]
      field_simp
      ring
    norm_num
    rw [he,show H*w+H*u=H*(w+u) by ring]
    exact hconst.1
  have hvar' : (∑ j : (P).Index,(P).cellFraction j*((P).cell j).weightedEdgeSq s
      ((S).cutoffField (S).slabCutoffs z-constField (((P).cell j).edgeMean ((S).cutoffField (S).slabCutoffs z))))≤
      (H*(v+u))^2*U.edgeInner (grad z) (grad z) := by
    refine hnorm.2.trans (mul_le_mul_of_nonneg_right ?_ (U.edgeInner_self_nonneg _))
    have he : (2*(3:ℝ)*(C^2*(4*sbar/L^2))*(63*a^2+36*C₀*ν*ℓ^2/sbar)+
        2*3*((C*(1+3*C)*ρ)^2*(4*sbar/L^2))*(63*a^2+36*C₀*ν*L^2/sbar))=
        24*C^2*(63*u^2+36*C₀*v^2)+24*(C*(1+3*C))^2*ρ^2*(63*u^2+36*C₀*w^2) := by
      dsimp [u,v,w]
      simp only [div_pow,mul_pow,hsqrt,hνsqrt]
      field_simp
      ring
    norm_num at he ⊢
    rw [he]
    exact hconst.2
  have hgrad : ∀ e∈U.edges,|grad ((S).glue (S).slabCutoffs) e.1 e.2|≤δ := by
    intro e he
    apply (S).abs_grad_glue_slabCutoffs_le hCn hder _ he
    intro k i
    have hpos : (0:ℝ)<((S).cell k).size i := by exact_mod_cast (S).cell_size_pos k i
    dsimp [δ]
    rw [div_le_div_iff₀ hpos hL]
    nlinarith only [mul_le_mul_of_nonneg_left (hW k i) hCn]
  have hinv (i : Fin 3) : (s i)⁻¹≤A := by
    apply le_min
    · exact inv_le_inv₀ (hs i) hν |>.mpr (hsν i)
    · rw [inv_eq_one_div,div_le_div_iff₀ (hs i) hsbar]
      nlinarith only [hsβ i]
  have hflux : (∑ j : (P).Index,(P).cellFraction j*((P).cell j).weightedEdgeSq
      (fun i=>(s i)⁻¹) (((P).cell j).adjointFlux ν κ z))≤D^2*U.edgeInner (grad z) (grad z) := by
    refine ((P).sum_adjointFlux_weightedEdgeSq_le ν κ z s hA hinv hκ).trans
      (mul_le_mul_of_nonneg_right ?_ (U.edgeInner_self_nonneg _))
    norm_num
    dsimp [D]
    rw [mul_pow,mul_pow,Real.sq_sqrt hA]
    have hnum : 2*ν^2+288*K^2≤324*(ν+K)^2 := by nlinarith [mul_nonneg hν.le hK]
    have hh := mul_le_mul_of_nonneg_right hnum hA
    nlinarith only [hh]
  have hloc := (P).local_flux_bound hU (S) ν κ z (S).slabCutoffs (S).slabCutoffs_mem_zeroBoundary hz
    s hs hK hδ hκ hgrad (mul_nonneg hH hw) (mul_nonneg hH hu)
    (mul_nonneg hH (add_nonneg hv hu)) hD hnorm' hvar' hflux
  have hDA : Real.sqrt A≤(Real.sqrt ν)⁻¹ := by
    rw [←Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (min_le_left _ _)
  have hDB : Real.sqrt A≤β/Real.sqrt sbar := by
    rw [←Real.sqrt_sq hβ,←Real.sqrt_div (sq_nonneg β)]
    exact Real.sqrt_le_sqrt (min_le_right _ _)
  have huD : u*D≤18*ρ*(ν+K) := by
    have hh := mul_le_mul_of_nonneg_left hDB (show 0≤u*(18*(ν+K)) by positivity)
    calc
      _ ≤ u*(18*(ν+K))*(β/Real.sqrt sbar) := by simpa only [D,←mul_assoc] using hh
      _ = 18*(a*β/L)*(ν+K) := by
        dsimp [u]
        field_simp [Real.sqrt_ne_zero'.mpr hsbar]
      _ ≤ _ := by
        dsimp [ρ]
        gcongr
  have hvD : v*D≤18*ρ*(ν+K) := by
    have hh := mul_le_mul_of_nonneg_left hDA (show 0≤v*(18*(ν+K)) by positivity)
    calc
      _ ≤ v*(18*(ν+K))*(Real.sqrt ν)⁻¹ := by simpa only [D,←mul_assoc] using hh
      _ = _ := by
        dsimp [v,ρ]
        field_simp [Real.sqrt_ne_zero'.mpr hν]
  have hδ' : δ≤C*ρ := by
    dsimp [δ,ρ]
    rw [mul_div_assoc]
    gcongr
  have herr := _root_.OrientedLines.contraction_local_errors hH hCn hν hK hρ huD hvD hδ'
  refine hloc.trans ?_
  change _≤H*Real.sqrt (ν*U.edgeInner (grad z) (grad z))*_+
      (54*H+18*C)*ρ*(1+K/ν)*(ν*U.edgeInner (grad z) (grad z))
  rw [Real.sqrt_mul hν.le]
  apply add_le_add
  · dsimp [w]
    rw [mul_assoc H]
  · have hh := mul_le_mul_of_nonneg_right herr (U.edgeInner_self_nonneg (grad z))
    norm_num at hh ⊢
    refine hh.trans_eq ?_
    field_simp

end OrientedLines.Discrete.Box
