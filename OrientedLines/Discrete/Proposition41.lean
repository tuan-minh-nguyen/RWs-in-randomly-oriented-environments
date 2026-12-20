module

public import OrientedLines.Discrete.ContractionAssembly
public import OrientedLines.Discrete.ContractionGeometry

/-! # Proposition 4.1: contraction of the expected adjoint energy. -/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset MeasureTheory Matrix
open scoped ENNReal Matrix
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The good event, expressed independently of the choice of enumeration of
the aligned cubes of side a. -/
def alignedCubeGoodEvent (U : Box 3) (a : ℕ) {ν : ℝ} (hν : 0<ν)
    (κ : Ω→Site 3→Fin 3→Fin 3→ℝ) (s : Fin 3→ℝ) (C₀ : ℝ) : Set Ω :=
  {ω | ∀ (B : Box 3) (hB : 0<B.volume), (∀ i,B.size i=a) →
    (∀ i,∃ k : ℕ,B.corner i=U.corner i+(k:ℤ)*(a:ℤ)) → B.vertices⊆U.vertices →
    ‖(B.normalizedCoarseMatrix hB hν (κ ω) s).toEuclideanLin.toContinuousLinearMap‖≤C₀}

omit [MeasurableSpace Ω] in
theorem alignedCubeGoodEvent_eq (U : Box 3) (N : Fin 3→ℕ) {a : ℕ}
    (hN : ∀ i,0<N i) (ha : 0<a) (hsize : ∀ i,U.size i=N i*a)
    {ν : ℝ} (hν : 0<ν) (κ : Ω→Site 3→Fin 3→Fin 3→ℝ) (s : Fin 3→ℝ) (C₀ : ℝ) :
    U.alignedCubeGoodEvent a hν κ s C₀=U.coarseGoodEvent N hN ha hsize ν hν κ s C₀ := by
  let P := U.uniformPartition N (fun _=>a) hN (fun _=>ha) hsize
  ext ω
  constructor
  · intro hω k
    apply hω (P.cell k) (P.cell_volume_pos k)
    · exact Partition.uniform_cell_size N (fun _=>a) hN (fun _=>ha) hsize k
    · intro i
      exact ⟨k i,rfl⟩
    · exact P.cell_vertices_subset k
  · intro hω B hB hs hcorner hsub
    have htop (i : Fin 3) : B.corner i+(a:ℤ)≤U.corner i+(U.size i:ℤ) := by
      let x : Site 3 := fun j=>B.corner j+B.size j
      have hx : x∈B.vertices := B.mem_vertices.mpr (fun j=>⟨by dsimp [x]; omega,le_rfl⟩)
      have hh := U.mem_vertices.mp (hsub hx) i
      simpa only [x,hs] using hh.2
    obtain ⟨j,hj⟩ := U.exists_uniform_cell_of_aligned N hN ha hsize B hs hcorner htop
    subst B
    exact hω j

theorem measurableSet_alignedCubeGoodEvent (U : Box 3) (N : Fin 3→ℕ) {a : ℕ}
    (hN : ∀ i,0<N i) (ha : 0<a) (hsize : ∀ i,U.size i=N i*a)
    {ν : ℝ} (hν : 0<ν) (κ : Ω→Site 3→Fin 3→Fin 3→ℝ) (s : Fin 3→ℝ) (C₀ : ℝ)
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j) :
    MeasurableSet (U.alignedCubeGoodEvent a hν κ s C₀) := by
  rw [U.alignedCubeGoodEvent_eq N hN ha hsize hν κ s C₀]
  exact U.measurableSet_coarseGoodEvent N hN ha hsize ν hν κ s C₀ hκm

set_option maxHeartbeats 1000000 in
/-- Proposition 4.1 at the factorized lengths m=aβc and L=4mb. The
constant C in the profile estimates is independent of these lengths. -/
theorem expected_contraction_cube
    {R a β b c : ℕ} (hR : 0<R) (ha : 0<a) (hβ : 0<β) (hb : 0<b) (hc : 0<c) (hRa : R∣a)
    {ν sbar C C₀ ε : ℝ} (hν : 0<ν) (hsbar : ν≤sbar) (hC : 1≤C) (hC₀ : 1≤C₀) (hε : 0≤ε)
    (hder : ∀ x,|deriv slabProfile x|≤C) (hder₂ : ∀ x,|deriv (deriv slabProfile) x|≤C)
    (κ : Ω→Site 3→Fin 3→Fin 3→ℝ)
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (hκ2 : ∀ x i j,MemLp (fun ω=>κ ω x i j) 2 μ)
    (hκskew : ∀ ω x i j,κ ω x i j= -κ ω x j i)
    (τ : Site 3→Ω≃ᵐ Ω) (hτ : ∀ t,MeasurePreserving (τ t) μ μ)
    (hκτ : ∀ t ω x i j,κ ω (siteShift t x) i j=κ (τ t ω) x i j)
    (s p : Fin 3→ℝ)
    (hchoice : ((∀ i≠(2:Fin 3),s i=sbar) ∧ s 2=ν ∧
      Real.sqrt (sbar/ν)≤(β:ℝ) ∧ (β:ℝ)<2*Real.sqrt (sbar/ν)) ∨
      (β=1 ∧ ∀ i,s i=sbar))
    (Q₀ : Box 3) (hQ₀ : ∀ i,Q₀.size i=fineCubeCounts β c i*a) (hQV : 0<Q₀.volume)
    (hεD : MemLp (fun ω=>‖(Q₀.normalizedCoarseMatrix hQV hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖) 2 μ)
    (hεQ : (∫ ω,‖(Q₀.normalizedCoarseMatrix hQV hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖^2 ∂μ)≤ε^2) :
    let ℓ : ℕ := a*β*c
    let L : ℕ := 4*ℓ*b
    let U := originCube L
    let V := originCube R
    let hU : 0<U.volume := U.volume_pos_iff.mpr (fun _=>by dsimp [U,originCube,L,ℓ]; positivity)
    let hV : 0<V.volume := V.volume_pos_iff.mpr (fun _=>hR)
    let H := 100*C*(1+3*C)*(C₀+1)
    let D := 128*H^2*8*C₀+32
    let T := 54*H+18*C
    let G := U.alignedCubeGoodEvent a hν κ s C₀
    let K := fun ω=>U.maxPlaquetteAbs (κ ω)
    let rem := ((ℓ:ℝ)/(L:ℝ))^2*(1+(Real.sqrt (∫ ω,K ω^2 ∂μ)/ν)^2)+(μ Gᶜ).toReal
    U.expectedAdjointEnergy hU hν κ s p μ≤
      D/(D+1/2)*V.expectedAdjointEnergy hV hν κ s p μ+
      ((512*H^2+48)/(D+1/2))*(1+T^2)*(ε^2+rem)*(∑ i,p i^2) := by
  let ℓ : ℕ := a*β*c
  let L : ℕ := 4*ℓ*b
  let U := originCube L
  let V := originCube R
  have hU : 0<U.volume := U.volume_pos_iff.mpr (fun _=>by dsimp [U,originCube,L,ℓ]; positivity)
  have hV : 0<V.volume := V.volume_pos_iff.mpr (fun _=>hR)
  let n := slabCounts β
  let q := fineCubeCounts β c
  have hn := slabCounts_pos hβ
  have hq := fineCubeCounts_pos hβ hc
  have hsize := contraction_cube_sizes a β b c
  let P := U.fineUniformPartition n (fun _=>4*b) (fun i=>q i*a) hn
    (fun _=>Nat.mul_pos (by decide : 0<4) hb) (fun i=>Nat.mul_pos (hq i) ha) hsize
  let j₀ : P.Index := fun i=>⟨0,Nat.mul_pos (hn i) (Nat.mul_pos (by decide : 0<4) hb)⟩
  have hQ : Q₀.size=(P.cell j₀).size := by
    funext i
    rw [hQ₀ i]
    exact (Partition.uniform_cell_size (fun i=>n i*(4*b)) (fun i=>q i*a)
      (fun i=>Nat.mul_pos (hn i) (Nat.mul_pos (by decide : 0<4) hb)) (fun i=>Nat.mul_pos (hq i) ha) hsize j₀ i).symm
  have hD' := Q₀.memLp_normalizedCoarseMatrix_sub_one_norm_two_of_size_eq (P.cell j₀)
    hQV (P.cell_volume_pos j₀) hQ hν κ τ hτ hκτ s hεD
  have hε' : (∫ ω,‖((P.cell j₀).normalizedCoarseMatrix (P.cell_volume_pos j₀) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖^2 ∂μ)≤ε^2 := by
    rw [Q₀.integral_normalizedCoarseMatrix_eq_of_size_eq (P.cell j₀) hQV
      (P.cell_volume_pos j₀) hQ hν κ τ hτ hκτ s]
    exact hεQ
  obtain ⟨hs,hsν,hsh,hsβ,hshi⟩ := contraction_reference_conditions hβ hν hsbar s hchoice
  obtain ⟨hsideQ,hsideW,hW,hweight,hratio⟩ :=
    contraction_geometry_bounds a β b c ha hβ hb hc (hν.trans_le hsbar) s hsh (hsβ 2) hshi
  have hℓL : ℓ≤L := by dsimp [L]; nlinarith [Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hb)]
  have haβ : (a:ℝ)*β≤(ℓ:ℝ) := by
    dsimp [ℓ]
    push_cast
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hc)
  have hβℓ : (β:ℝ)≤(ℓ:ℝ) := by
    have ha' : (1:ℝ)≤a := by exact_mod_cast ha
    have hh : (β:ℝ)≤(a:ℝ)*β := le_mul_of_one_le_left (by positivity) ha'
    exact hh.trans haβ
  have h := U.expected_contraction_aligned n (fun _=>b) q ha hn (fun _=>hb) hq hsize
    hU hν (hν.trans_le hsbar) hC hC₀ (show 0≤(ℓ:ℝ) from Nat.cast_nonneg _)
    (show 0<(L:ℝ) by dsimp [L,ℓ]; positivity) (by exact_mod_cast hℓL)
    (Nat.cast_nonneg β) haβ hβℓ hε hder hder₂ κ hκm hκ2 hκskew τ hτ hκτ s p hs hsν hsβ
    (fun i=>by simpa only [ℓ,Nat.cast_mul] using hsideQ i)
    (fun i=>by simpa only [L,ℓ,Nat.cast_mul,Nat.cast_ofNat] using hsideW i)
    (fun i=>by simpa only [L,ℓ,Nat.cast_mul,Nat.cast_ofNat] using hW i)
    (fun i=>by simpa only [L,ℓ,Nat.cast_mul,Nat.cast_ofNat] using hweight i)
    (fun i=>by simpa only [L,ℓ,Nat.cast_mul,Nat.cast_ofNat] using hratio i)
    j₀ hD' hε' V hR hV (fun _=>rfl) hRa
  dsimp only at h ⊢
  rw [U.alignedCubeGoodEvent_eq (fun i=>n i*(4*b)*q i)
    (fun i=>Nat.mul_pos (Nat.mul_pos (hn i) (Nat.mul_pos (by decide : 0<4) hb)) (hq i))
    ha (U.contraction_cube_grid_size n (fun _=>4*b) q hsize) hν κ s C₀]
  exact h


/-- Proposition 4.1 of the manuscript. The constants depend only on C₀,
and the stream coefficients need only be square integrable. The finite
second-moment hypothesis on Q₀ is expressed by MemLp together with its
numerical integral bound. -/
theorem proposition_4_1 (C₀ : ℝ) (hC₀ : 1≤C₀) :
    ∃ θ C : ℝ,0<θ ∧ θ<1 ∧ 0<C ∧
    ∀ (R a β ℓ L : ℕ) (_hR : ∃ j : ℕ,R=2^j) (_ha : ∃ j : ℕ,a=2^j)
      (_hβ : ∃ j : ℕ,β=2^j) (_hℓ : ∃ j : ℕ,ℓ=2^j) (_hL : ∃ j : ℕ,L=2^j),
      R≤a → a*β≤ℓ → 4*ℓ≤L →
    ∀ (hU : 0<(originCube L).volume) (hV : 0<(originCube R).volume)
      (ν sbar ε : ℝ) (hν : 0<ν), ν≤sbar → 0≤ε →
    ∀ (κ : Ω→Site 3→Fin 3→Fin 3→ℝ),
      (∀ x i j,Measurable fun ω=>κ ω x i j) →
      (∀ x i j,MemLp (fun ω=>κ ω x i j) 2 μ) →
      (∀ ω x i j,κ ω x i j= -κ ω x j i) →
    ∀ (τ : Site 3→Ω≃ᵐ Ω),
      (∀ t,MeasurePreserving (τ t) μ μ) →
      (∀ t ω x i j,κ ω (siteShift t x) i j=κ (τ t ω) x i j) →
    ∀ s p : Fin 3→ℝ,
      (((∀ i≠(2:Fin 3),s i=sbar) ∧ s 2=ν ∧
        Real.sqrt (sbar/ν)≤(β:ℝ) ∧ (β:ℝ)<2*Real.sqrt (sbar/ν)) ∨
        (β=1 ∧ ∀ i,s i=sbar)) →
    ∀ (Q₀ : Box 3) (hQV : 0<Q₀.volume),
      (∀ i,Q₀.size i=if i=2 then ℓ/β else ℓ) →
      MemLp (fun ω=>‖(Q₀.normalizedCoarseMatrix hQV hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖) 2 μ →
      (∫ ω,‖(Q₀.normalizedCoarseMatrix hQV hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖^2 ∂μ)≤ε^2 →
      let G := (originCube L).alignedCubeGoodEvent a hν κ s C₀
      let K := fun ω=>(originCube L).maxPlaquetteAbs (κ ω)
      let rem := ((ℓ:ℝ)/(L:ℝ))^2*(1+(Real.sqrt (∫ ω,K ω^2 ∂μ)/ν)^2)+(μ Gᶜ).toReal
      (originCube L).expectedAdjointEnergy hU hν κ s p μ≤
        θ*(originCube R).expectedAdjointEnergy hV hν κ s p μ+C*(ε^2+rem)*(∑ i,p i^2) := by
  obtain ⟨C',hC',hder,hder₂⟩ := exists_slabProfile_deriv_bounds
  let H := 100*C'*(1+3*C')*(C₀+1)
  let D := 128*H^2*8*C₀+32
  let T := 54*H+18*C'
  have hD : 0<D := by dsimp [D]; positivity
  have hdenom : 0<D+1/2 := by positivity
  refine ⟨D/(D+1/2),((512*H^2+48)/(D+1/2))*(1+T^2),div_pos hD hdenom,
    (div_lt_one hdenom).mpr (by linarith),by positivity,?_⟩
  intro R a β ℓ L hR ha hβ hℓ hL hRa haβ hℓL hU hV ν sbar ε hν hsbar hε
    κ hκm hκ2 hκskew τ hτ hκτ s p hchoice Q₀ hQV hQ hεD hεQ
  have hRpos : 0<R := by obtain ⟨j,rfl⟩ := hR; positivity
  have hapos : 0<a := by obtain ⟨j,rfl⟩ := ha; positivity
  have hβpos : 0<β := by obtain ⟨j,rfl⟩ := hβ; positivity
  obtain ⟨hdiv,b,c,hb,hc,hm,hl⟩ := contraction_dyadic_factors R a β ℓ L
    hR ha hβ hℓ hL hRa haβ hℓL
  subst ℓ
  subst L
  have hQ' (i : Fin 3) : Q₀.size i=fineCubeCounts β c i*a := by
    rw [hQ i]
    unfold fineCubeCounts
    split
    · rw [show a*β*c=c*a*β by ring,Nat.mul_div_cancel _ hβpos]
    · ring
  exact expected_contraction_cube hRpos hapos hβpos hb hc hdiv hν hsbar hC' hC₀ hε
    hder hder₂ κ hκm hκ2 hκskew τ hτ hκτ s p hchoice Q₀ hQ' hQV hεD hεQ

end OrientedLines.Discrete.Box
