module

public import OrientedLines.Discrete.SecondPotential
public import OrientedLines.Discrete.CorrectorIteration
public import OrientedLines.Discrete.MaxPlaquette

/-! # Maximum estimates for the minimizing potentials -/

@[expose] public section

open Finset MeasureTheory
namespace OrientedLines.Discrete.Box

variable {d : ℕ} (U : Box d)

theorem vertices_nonempty : U.vertices.Nonempty :=
  ⟨U.corner,U.mem_vertices.mpr (fun i => ⟨le_rfl,by linarith [Nat.cast_nonneg (α := ℤ) (U.size i)]⟩)⟩

/-- The maximum of the sum of the absolute values of the two potentials. -/
noncomputable def correctorMaximum (hU : 0 < U.volume)
    (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d) : ℝ :=
  U.vertices.sup' U.vertices_nonempty (fun x =>
    |(U.minimisingPotential hU (fun _ _ => zero_lt_one) κ P : Site d → ℝ) x| +
      |U.secondMinimisingPotential hU zero_lt_one κ P x|)

theorem abs_potentials_le_correctorMaximum (hU : 0 < U.volume) (κ : Site d → Fin d → Fin d → ℝ)
    (P : Datum d) {x : Site d} (hx : x ∈ U.vertices) :
    |(U.minimisingPotential hU (fun _ _ => zero_lt_one) κ P : Site d → ℝ) x| +
      |U.secondMinimisingPotential hU zero_lt_one κ P x| ≤ U.correctorMaximum hU κ P := by
  unfold correctorMaximum
  exact Finset.le_sup' (fun y : Site d =>
    |(U.minimisingPotential hU (fun _ _ => zero_lt_one) κ P : Site d → ℝ) y| +
      |U.secondMinimisingPotential hU zero_lt_one κ P y|) hx

theorem correctorMaximum_nonneg (hU : 0 < U.volume) (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d) :
    0 ≤ U.correctorMaximum hU κ P := by
  obtain ⟨x,hx⟩ := U.vertices_nonempty
  exact (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans
    (U.abs_potentials_le_correctorMaximum hU κ P hx)

theorem measurable_correctorMaximum {Ω : Type*} [MeasurableSpace Ω]
    (hU : 0 < U.volume) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, Measurable fun ω => κ ω x i j) (P : Datum d) :
    Measurable fun ω => U.correctorMaximum hU (κ ω) P := by
  unfold correctorMaximum
  have hm (x : Site d) (_ : x ∈ U.vertices) :
      Measurable (fun ω => |(U.minimisingPotential hU (fun _ _ => zero_lt_one) (κ ω) P : Site d → ℝ) x| +
        |U.secondMinimisingPotential hU zero_lt_one (κ ω) P x|) :=
    (U.measurable_minimisingPotential_apply hU (fun _ _ => zero_lt_one) hκ P x).abs.add
      (U.measurable_secondMinimisingPotential_apply hU zero_lt_one hκ P x).abs
  convert Finset.measurable_sup' U.vertices_nonempty hm using 1
  funext ω
  exact (Finset.sup'_apply U.vertices_nonempty (fun x ω =>
    |(U.minimisingPotential hU (fun _ _ => zero_lt_one) (κ ω) P : Site d → ℝ) x| +
      |U.secondMinimisingPotential hU zero_lt_one (κ ω) P x|) ω).symm

/-- The fourth-power gradient estimate from the maximum and the minimizing energy. -/
theorem corrector_grad_four_le (i : Fin d) (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    (κ : Site d → Fin d → Fin d → ℝ) (p q : Fin d → ℝ) :
    let u : Site d → ℝ := U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)
    let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
    U.edgeInner (fun x i => grad u x i ^ 2) (fun x i => grad u x i ^ 2) +
      U.edgeInner (fun x i => grad ψ x i ^ 2) (fun x i => grad ψ x i ^ 2) ≤
        4 * (U.correctorMaximum hU κ (p,q))^2 * U.coarseForm (fun _ _ => 1) κ p q := by
  dsimp only
  let u : Site d → ℝ := U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
  let M := U.correctorMaximum hU κ (p,q)
  have hM : 0 ≤ M := U.correctorMaximum_nonneg hU κ (p,q)
  have he (f : Site d → ℝ) (hf : ∀ x ∈ U.vertices, |f x| ≤ M) :
      U.edgeInner (fun x i => grad f x i ^ 2) (fun x i => grad f x i ^ 2) ≤
        4*M^2 * U.edgeInner (grad f) (grad f) := by
    unfold edgeInner
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨hx,hy⟩ := U.mem_edges.mp he
    have habs : |grad f e.1 e.2| ≤ 2*M := by
      have hh : |f (e.1+unit e.2) - f e.1| ≤ |f (e.1+unit e.2)| + |f e.1| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (f (e.1+unit e.2)) (-f e.1)
      change |f (e.1+unit e.2) - f e.1| ≤ _
      linarith only [hh,hf _ hx,hf _ hy]
    have hsq := mul_self_le_mul_self (abs_nonneg _) habs
    rw [abs_mul_abs_self] at hsq
    have h := mul_le_mul_of_nonneg_right hsq (mul_nonneg (U.edgeWeight_pos e.1 e.2).le (sq_nonneg (grad f e.1 e.2)))
    linarith only [h]
  have hu := he u (fun x hx => le_trans (le_add_of_nonneg_right (abs_nonneg (ψ x))) (U.abs_potentials_le_correctorMaximum hU κ (p,q) hx))
  have hp := he ψ (fun x hx => le_trans (le_add_of_nonneg_left (abs_nonneg (u x))) (U.abs_potentials_le_correctorMaximum hU κ (p,q) hx))
  have hE := U.corrector_grad_energy i hsize hU κ p q
  change U.edgeInner (grad u) (grad u) + U.edgeInner (grad ψ) (grad ψ) ≤ _ at hE
  change U.edgeInner (fun x i => grad u x i ^ 2) (fun x i => grad u x i ^ 2) +
    U.edgeInner (fun x i => grad ψ x i ^ 2) (fun x i => grad ψ x i ^ 2) ≤ _
  have h := mul_le_mul_of_nonneg_left hE (show 0 ≤ 4*M^2 by positivity)
  linarith only [hu,hp,h]

variable (U : Box 3)

private theorem sq_vertex_le_inner (f : Site 3 → ℝ) {x : Site 3} (hx : x ∈ U.vertices)
    (hU : 0<U.volume) :
    f x ^ 2 ≤ 8 * (U.volume:ℝ) * U.inner f f := by
  have h := Finset.single_le_sum (s := U.vertices)
    (f := fun y => U.vertexWeight y * f y * f y)
    (fun y _ => by rw [mul_assoc,← pow_two]; exact mul_nonneg (U.vertexWeight_pos _).le (sq_nonneg _)) hx
  have hh := mul_le_mul_of_nonneg_right (U.vertexWeight_ge_eighth x) (sq_nonneg (f x))
  rw [inner]
  have hvol : (U.volume:ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  rw [show 8 * (U.volume:ℝ) * ((∑ y ∈ U.vertices,U.vertexWeight y * f y * f y) / U.volume) =
    8 * ∑ y ∈ U.vertices,U.vertexWeight y * f y * f y by field_simp [hvol]]
  linarith only [h,hh]

/-- The elementary complement-event maximum bound. -/
theorem correctorMaximum_bad_le (R : ℕ) (hR : 0<R) (hs : ∀ i, U.size i = R) (hU : 0<U.volume)
    (κ : Site 3 → Fin 3 → Fin 3 → ℝ) (p q : Fin 3 → ℝ) :
    U.correctorMaximum hU κ (p,q) ≤ 24 * (R:ℝ)^3 * Real.sqrt (U.coarseForm (fun _ _ => 1) κ p q) := by
  let u : Site 3 → ℝ := U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
  let E := U.coarseForm (fun _ _ => 1) κ p q
  have hE : 0 ≤ E := U.coarseForm_nonneg (fun _ _ => zero_le_one) κ p q
  have hV : (U.volume:ℝ) = (R:ℝ)^3 := by simp [volume,hs]
  have hP := U.corrector_potential_energy R hR hs hU κ p q
  change U.inner u u + U.inner ψ ψ ≤ 36*(R:ℝ)^2*E at hP
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  unfold correctorMaximum
  refine Finset.sup'_le _ _ fun x hx => ?_
  have hu := U.sq_vertex_le_inner u hx hU
  have hp := U.sq_vertex_le_inner ψ hx hU
  have h := mul_le_mul_of_nonneg_left hP (show 0≤8*(U.volume:ℝ) by positivity)
  rw [hV] at h hu hp
  have hh : (|u x| + |ψ x|)^2 ≤ 576 * (R:ℝ)^5 * E := by
    nlinarith only [hu,hp,h,sq_abs (u x),sq_abs (ψ x),sq_nonneg (|u x|-|ψ x|)]
  have hRpow : (R:ℝ)^5 ≤ (R:ℝ)^6 := by
    calc (R:ℝ)^5 = (R:ℝ)^5*1 := (mul_one _).symm
      _ ≤ (R:ℝ)^5*R := mul_le_mul_of_nonneg_left hR1 (by positivity)
      _ = (R:ℝ)^6 := (pow_succ _ _).symm
  have hb := mul_le_mul_of_nonneg_right hRpow hE
  change |u x| + |ψ x| ≤ 24 * (R:ℝ)^3 * Real.sqrt E
  apply (sq_le_sq₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hE]
  nlinarith only [hh,hb]

/-- The elementary stream estimate used to bound the forcing of the joined system. -/
theorem abs_streamOp_constField_le_max (κ : Site 3 → Fin 3 → Fin 3 → ℝ) (p : Fin 3 → ℝ)
    (x : Site 3) (i : Fin 3) :
    |U.streamOp κ (constField p) x i| ≤ 8 * (∑ j, |p j|) * U.maxPlaquetteAbs κ := by
  let K := U.maxPlaquetteAbs κ
  let A := ∑ j, |p j|
  have hK : 0≤K := U.maxPlaquetteAbs_nonneg κ
  have hterm (y : Site 3) (j l k : Fin 3) (hy : (y,j,l) ∈ U.plaquettes) :
      |U.plaquetteWeight y j l * κ y j l * p k / 2| ≤ |p k| * K / 2 := by
    have hw : 0≤U.plaquetteWeight y j l := Finset.prod_nonneg fun t _ => (U.faceWeight_pos _ _).le
    have hw1 : U.plaquetteWeight y j l ≤ 1 := Finset.prod_le_one
      (fun t _ => (U.faceWeight_pos _ _).le) (fun t _ => by unfold faceWeight; split <;> norm_num)
    have hκ := U.abs_plaquette_le_maxPlaquetteAbs κ ⟨(y,j,l),hy⟩
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg hw,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    calc _ ≤ 1 * K * |p k| := mul_le_mul_of_nonneg_right (mul_le_mul hw1 hκ (abs_nonneg _) zero_le_one) (abs_nonneg _)
      _ = _ := by ring
  have hsum (y : Fin 3 → Site 3) (j l : Fin 3 → Fin 3) :
      |∑ k ∈ univ.filter (fun k => (y k,j k,l k) ∈ U.plaquettes),
        U.plaquetteWeight (y k) (j k) (l k) * κ (y k) (j k) (l k) * p k / 2| ≤ A*K/2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk => hterm _ _ _ _ (Finset.mem_filter.mp hk).2).trans ?_)
    calc
      _ ≤ ∑ k : Fin 3, |p k| *K/2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => by positivity)
      _ = _ := by rw [← Finset.sum_div, ← Finset.sum_mul]
  let f₁ := ∑ l ∈ univ.filter (fun l => (x,i,l) ∈ U.plaquettes), U.plaquetteWeight x i l * κ x i l * p l / 2
  let f₂ := ∑ l ∈ univ.filter (fun l => (x-unit l,i,l) ∈ U.plaquettes),
    U.plaquetteWeight (x-unit l) i l * κ (x-unit l) i l * p l / 2
  let f₃ := ∑ l ∈ univ.filter (fun l => (x,l,i) ∈ U.plaquettes), U.plaquetteWeight x l i * κ x l i * p l / 2
  let f₄ := ∑ l ∈ univ.filter (fun l => (x-unit l,l,i) ∈ U.plaquettes),
    U.plaquetteWeight (x-unit l) l i * κ (x-unit l) l i * p l / 2
  have h₁ : |f₁| ≤ A*K/2 := hsum (fun _=>x) (fun _=>i) id
  have h₂ : |f₂| ≤ A*K/2 := hsum (fun l=>x-unit l) (fun _=>i) id
  have h₃ : |f₃| ≤ A*K/2 := hsum (fun _=>x) id (fun _=>i)
  have h₄ : |f₄| ≤ A*K/2 := hsum (fun l=>x-unit l) id (fun _=>i)
  rw [streamOp,U.streamNum_constField]
  change |(f₁+f₂-f₃-f₄) / U.edgeWeight x i| ≤ 8*A*K
  rw [abs_div,abs_of_pos (U.edgeWeight_pos x i),div_le_iff₀ (U.edgeWeight_pos x i)]
  have h : |f₁+f₂-f₃-f₄| ≤ 2*A*K := by
    have ht : |f₁+f₂-f₃-f₄| ≤ |f₁| + |f₂| + |f₃| + |f₄| := by
      have h1 := abs_add_le f₁ f₂
      have h2 := abs_add_le (f₁+f₂) (-f₃)
      have h3 := abs_add_le (f₁+f₂-f₃) (-f₄)
      simp only [abs_neg,← sub_eq_add_neg] at h2 h3
      linarith only [h1,h2,h3]
    linarith only [ht,h₁,h₂,h₃,h₄]
  have hw := mul_le_mul_of_nonneg_left (U.edgeWeight_ge_quarter x i)
    (show 0≤8*A*K by exact mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hK)
  linarith only [h,hw]

/-- The good-event maximum bound in terms of the energy and the maximum stream coefficient. -/
theorem exists_correctorMaximum_good_constant :
    ∃ C > 0, ∀ (U : Box 3) (R : ℕ) (_hR : 0<R) (_hs : ∀ i, U.size i = R)
      (hU : 0<U.volume)
      (κ : Site 3 → Fin 3 → Fin 3 → ℝ) (_hκ : ∀ z i j, κ z i j = -κ z j i)
      (v : Site 3 → Fin 3 → ℝ) (_hv : ∀ z i, v (z+unit i) i = v z i)
      (_hcurl : ∀ z i, (∑ j, (κ z i j-κ (z-unit j) i j)) = -4*v z i)
      (ε : ℝ) (_hε0 : 0≤ε) (_hε : ∀ x ∈ U.interior, ∀ i, |v x i| ≤ 1/2+ε)
      (_hsmall : 32768*(Real.log (8*(R:ℝ)^3))^4*ε ≤ 1)
      (p q : Fin 3 → ℝ),
      U.correctorMaximum hU κ (p,q) ≤ C*(R:ℝ)*
        (6*Real.sqrt (U.coarseForm (fun _ _ => 1) κ p q) +
          ((∑ j, |q j|) + 8*(∑ j, |p j|)*U.maxPlaquetteAbs κ) + 1) := by
  obtain ⟨C,hC,h⟩ := exists_minimiser_corrector_maximum_constant
  refine ⟨C,hC,?_⟩
  intro U R hR hs hU κ hκ v hv hcurl ε hε0 hε hsmall p q
  let u : Site 3 → ℝ := U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
  let E := U.coarseForm (fun _ _ => 1) κ p q
  let S := (∑ j, |q j|) + 8*(∑ j, |p j|)*U.maxPlaquetteAbs κ
  have hS : 0≤S := add_nonneg (Finset.sum_nonneg fun _ _=>abs_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _=>abs_nonneg _)) (U.maxPlaquetteAbs_nonneg κ))
  have hs' : ∀ i, 0<U.size i := fun i => hs i ▸ hR
  have hψ := (U.secondMinimisingPotential_spec hs' hU zero_lt_one κ (p,q)).1
  have hQ (e : Site 3 × Fin 3) (_he : e ∈ U.edges) :
      |(constField q - U.streamOp κ (constField p)) e.1 e.2| ≤ S := by
    change |q e.2 - U.streamOp κ (constField p) e.1 e.2| ≤ _
    have ht := U.abs_streamOp_constField_le_max κ p e.1 e.2
    have hq := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => |q j|)
      (fun j _ => abs_nonneg (q j)) (Finset.mem_univ e.2)
    have ha : |q e.2 - U.streamOp κ (constField p) e.1 e.2| ≤
        |q e.2| + |U.streamOp κ (constField p) e.1 e.2| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (q e.2) (-U.streamOp κ (constField p) e.1 e.2)
    exact ha.trans (add_le_add hq ht)
  have hP := U.corrector_potential_energy R hR hs hU κ p q
  change U.inner u u + U.inner ψ ψ ≤ 36*(R:ℝ)^2*E at hP
  have hE : 0≤E := U.coarseForm_nonneg (fun _ _ => zero_le_one) κ p q
  have hR0 : (0:ℝ)≤R := Nat.cast_nonneg _
  have hr : Real.sqrt (U.inner u u + U.inner ψ ψ + (R:ℝ)^2*(S+1)^2) ≤
      (R:ℝ)*(6*Real.sqrt E+S+1) := by
    calc _ ≤ Real.sqrt ((R:ℝ)^2*(36*E+(S+1)^2)) := Real.sqrt_le_sqrt (by linarith only [hP])
      _ = (R:ℝ)*Real.sqrt (36*E+(S+1)^2) := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hR0]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hR0
        apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
        rw [Real.sq_sqrt (by positivity)]
        nlinarith only [Real.sq_sqrt hE, mul_nonneg (Real.sqrt_nonneg E) hS,Real.sqrt_nonneg E]
  unfold correctorMaximum
  refine Finset.sup'_le _ _ fun x hx => ?_
  have hh := h U R hR hs hU κ hκ v hv hcurl ε hε0 hε hsmall p q ψ hψ S hS hQ x hx
  change |u x| + |ψ x| ≤ _ at hh ⊢
  exact hh.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr hC.le)

end OrientedLines.Discrete.Box
