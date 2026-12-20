module

public import OrientedLines.Discrete.Poincare

/-! # Weighted Poincaré inequality for zero-mean potentials

The vertex weights are products of one-dimensional weights. Changing one
component at a time and summing each one-dimensional estimate with these
weights gives the Poincaré inequality uniformly over rectangular cells.
-/

@[expose] public section

open Finset
namespace OrientedLines.Discrete
namespace Box
variable {d : ℕ} (U : Box d)

private def mix (k : ℕ) (x y : Site d) : Site d := fun j =>
  if j.val < k then y j else x j

private theorem mix_mem {k : ℕ} {x y : Site d} (hx : x ∈ U.vertices) (hy : y ∈ U.vertices) :
    mix k x y ∈ U.vertices := by
  rw [U.mem_vertices]
  intro j
  unfold mix
  split
  · exact U.mem_vertices.mp hy j
  · exact U.mem_vertices.mp hx j

private theorem mix_invol (k : ℕ) (x y : Site d) :
    mix k (mix k x y) (mix k y x) = x := by
  funext j
  unfold mix
  split <;> simp_all

private theorem mix_weight_mul (k : ℕ) (x y : Site d) :
    U.vertexWeight (mix k x y) * U.vertexWeight (mix k y x) = U.vertexWeight x * U.vertexWeight y := by
  unfold vertexWeight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  unfold faceWeight mix
  by_cases h : j.val < k <;> simp [h,mul_comm]

private theorem sum_mix (hsize : ∀ i, 0 < U.size i) (k : ℕ) (F : Site d → ℝ) :
    ∑ x ∈ U.vertices, ∑ y ∈ U.vertices, U.vertexWeight x * U.vertexWeight y * F (mix k x y) =
      (U.volume : ℝ) * ∑ x ∈ U.vertices, U.vertexWeight x * F x := by
  classical
  have hvol := U.sum_vertexWeight_vertices hsize
  rw [← hvol]
  have hperm :
      ∑ p ∈ U.vertices ×ˢ U.vertices,
        U.vertexWeight p.1 * U.vertexWeight p.2 * F (mix k p.1 p.2) =
      ∑ p ∈ U.vertices ×ˢ U.vertices, U.vertexWeight p.1 * U.vertexWeight p.2 * F p.1 := by
    apply Finset.sum_bij (fun p _ => (mix k p.1 p.2, mix k p.2 p.1))
    · intro p hp
      have h := Finset.mem_product.mp hp
      exact Finset.mem_product.mpr ⟨U.mix_mem h.1 h.2,U.mix_mem h.2 h.1⟩
    · intro p hp q hq he
      apply Prod.ext
      · have hh := congrArg (fun z : Site d × Site d => mix k z.1 z.2) he
        simpa only [mix_invol] using hh
      · have hh := congrArg (fun z : Site d × Site d => mix k z.2 z.1) he
        simpa only [mix_invol] using hh
    · intro p hp
      have h := Finset.mem_product.mp hp
      exact ⟨(mix k p.1 p.2,mix k p.2 p.1),
        Finset.mem_product.mpr ⟨U.mix_mem h.1 h.2,U.mix_mem h.2 h.1⟩,
        by simp only [mix_invol,Prod.mk.eta]⟩
    · intro p _
      rw [U.mix_weight_mul]
  rw [Finset.sum_product,Finset.sum_product] at hperm
  rw [hperm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  ring


private noncomputable def lineCost (u : Site d → ℝ) (i : Fin d) (x : Site d) : ℝ :=
  ∑ t ∈ range (U.size i), (grad u (U.liftAt i (U.proj i x) t) i)^2

private theorem lineCost_nonneg (u : Site d → ℝ) (i : Fin d) (x : Site d) : 0 ≤ U.lineCost u i x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem sq_sub_le_lineCost (u : Site d → ℝ) (i : Fin d) {x y : Site d}
    (hx : x ∈ U.vertices) (hy : y ∈ U.vertices) (hxy : U.proj i x = U.proj i y) :
    (u x - u y)^2 ≤ 4*(U.size i : ℝ)*U.lineCost u i x := by
  let f := fun t => u (U.liftAt i (U.proj i x) t) - u (U.proj i x)
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [U.liftAt_zero i (by simp [proj]),sub_self]
  have htel (t : ℕ) : f (t+1)-f t = grad u (U.liftAt i (U.proj i x) t) i := by
    dsimp [f]
    rw [grad,U.liftAt_succ]
    ring
  have h1 := sq_le_mul_sum_sq hf0 (U.toNat_le i hx)
  have h2 := sq_le_mul_sum_sq hf0 (U.toNat_le i hy)
  simp_rw [htel] at h1 h2
  have he1 : f ((x i - U.corner i).toNat) = u x - u (U.proj i x) := by
    dsimp [f]
    rw [U.liftAt_proj i hx]
  have he2 : f ((y i - U.corner i).toNat) = u y - u (U.proj i x) := by
    dsimp [f]
    rw [hxy,U.liftAt_proj i hy]
  rw [he1] at h1
  rw [he2] at h2
  change _ ≤ 4*(U.size i : ℝ)*∑ t ∈ range (U.size i),
    (grad u (U.liftAt i (U.proj i x) t) i)^2
  nlinarith only [h1,h2,sq_nonneg (u x + u y - 2*u (U.proj i x))]

private theorem proj_mix_succ (i : Fin d) (x y : Site d) :
    U.proj i (mix i.val x y) = U.proj i (mix (i.val+1) x y) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [proj]
  · rw [proj,proj,Function.update_of_ne h,Function.update_of_ne h]
    unfold mix
    have hv : j.val ≠ i.val := fun hh => h (Fin.ext hh)
    by_cases hlt : j.val < i.val
    · simp [hlt,show j.val < i.val+1 by omega]
    · simp [hlt,show ¬j.val < i.val+1 by omega]

private theorem sq_sub_le_mixed_lineCosts (u : Site d → ℝ) {x y : Site d}
    (hx : x ∈ U.vertices) (hy : y ∈ U.vertices) :
    (u x-u y)^2 ≤ (4*d:ℝ)*∑ i : Fin d, (U.size i : ℝ)*U.lineCost u i (mix i.val x y) := by
  let f := fun n : ℕ => u (mix n x y)
  have htel : (∑ n ∈ range d, (f n - f (n+1))) = u x-u y := by
    rw [Finset.sum_range_sub']
    congr 1
    have he : mix d x y = y := by funext j; simp [mix,j.isLt]
    change u (mix d x y) = u y
    rw [he]
  have hcs := sq_sum_le_card_mul_sum_sq (s := range d) (f := fun n => f n-f (n+1))
  rw [htel,Finset.card_range,← Fin.sum_univ_eq_sum_range] at hcs
  calc
    _ ≤ (d:ℝ)*∑ i : Fin d, (f i.val-f (i.val+1))^2 := hcs
    _ ≤ (d:ℝ)*∑ i : Fin d, 4*(U.size i : ℝ)*U.lineCost u i (mix i.val x y) := by
      gcongr
      exact U.sq_sub_le_lineCost u i (U.mix_mem hx hy) (U.mix_mem hx hy) (U.proj_mix_succ i x y)
    _ = _ := by simp only [mul_assoc,← Finset.mul_sum]; ring

private theorem edgeWeight_liftAt (i : Fin d) (y : Site d) (t : ℕ) :
    U.edgeWeight (U.liftAt i y t) i = U.edgeWeight y i := by
  unfold edgeWeight
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := by simpa using hj
  rw [faceWeight_eq_axisWeight,faceWeight_eq_axisWeight,U.liftAt_of_ne hji]

private theorem vertexWeight_le_edgeWeight (i : Fin d) (x : Site d) :
    U.vertexWeight x ≤ U.edgeWeight x i := by
  have he : U.vertexWeight x = U.faceWeight x i * U.edgeWeight x i := by
    unfold vertexWeight edgeWeight
    rw [Finset.compl_singleton,Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [he]
  have hw : U.faceWeight x i ≤ 1 := by unfold faceWeight; split <;> norm_num
  exact (mul_le_mul_of_nonneg_right hw (U.edgeWeight_pos x i).le).trans_eq (one_mul _)

private theorem proj_liftAt (i : Fin d) {y : Site d} (hy : y ∈ U.lowerFace i) (t : ℕ) :
    U.proj i (U.liftAt i y t) = y := by
  have hy0 : y i = U.corner i := (Finset.mem_filter.mp hy).2
  funext j
  by_cases h : j = i
  · subst j
    simp [proj,hy0]
  · rw [proj,Function.update_of_ne h,U.liftAt_of_ne h]

private theorem sum_lineCost_le (u : Site d → ℝ) (i : Fin d) :
    ∑ x ∈ U.vertices, U.vertexWeight x * U.lineCost u i x ≤
      ((U.size i : ℝ)+1) * ∑ y ∈ U.lowerFace i,
        U.edgeWeight y i * ∑ t ∈ range (U.size i), (grad u (U.liftAt i y t) i)^2 := by
  rw [U.sum_vertices_eq_sum_lowerFace i,Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  calc
    _ ≤ ∑ t ∈ range (U.size i+1), U.edgeWeight y i *
          ∑ n ∈ range (U.size i), (grad u (U.liftAt i y n) i)^2 := by
      apply Finset.sum_le_sum
      intro t _
      rw [lineCost,U.proj_liftAt i hy]
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [← U.edgeWeight_liftAt i y t]
      exact U.vertexWeight_le_edgeWeight i _
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

private theorem sum_directional_edges_le (u : Site d → ℝ) (i : Fin d) :
    ∑ y ∈ U.lowerFace i, U.edgeWeight y i * ∑ t ∈ range (U.size i), (grad u (U.liftAt i y t) i)^2 ≤
      ∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * (grad u e.1 e.2)^2 := by
  classical
  let f : Site d × ℕ → Site d × Fin d := fun p => (U.liftAt i p.1 p.2, i)
  let S := (U.lowerFace i) ×ˢ Finset.range (U.size i)
  have hs : S.image f ⊆ U.edges := by
    intro e he
    obtain ⟨⟨y,t⟩,hy,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hy,ht⟩ := Finset.mem_product.mp hy
    have hyv := (Finset.mem_filter.mp hy).1
    have ht' := Finset.mem_range.mp ht
    rw [U.mem_edges]
    change U.liftAt i y t ∈ U.vertices ∧ U.liftAt i y t + unit i ∈ U.vertices
    constructor
    · rw [U.mem_vertices]
      intro j
      by_cases hj : j = i
      · subst hj
        rw [liftAt_self]
        omega
      · rw [U.liftAt_of_ne hj]
        exact U.mem_vertices.mp hyv j
    · rw [U.mem_vertices]
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply,liftAt_self,unit_self]
        omega
      · simp only [Pi.add_apply,U.liftAt_of_ne hj,unit_of_ne hj,add_zero]
        exact U.mem_vertices.mp hyv j
  have hinj : Set.InjOn f ↑S := by
    rintro ⟨y,t⟩ hy ⟨y',t'⟩ hy' he
    have h : U.liftAt i y t = U.liftAt i y' t' := congrArg Prod.fst he
    have ht := congrFun h i
    rw [U.liftAt_self,U.liftAt_self] at ht
    have htt : t = t' := by omega
    subst t'
    have hyy : y = y' := by
      calc
        y = U.proj i (U.liftAt i y t) := (U.proj_liftAt i (Finset.mem_product.mp hy).1 t).symm
        _ = U.proj i (U.liftAt i y' t) := congrArg (U.proj i) h
        _ = y' := U.proj_liftAt i (Finset.mem_product.mp hy').1 t
    subst y'
    rfl
  calc
    _ = ∑ p ∈ S, U.edgeWeight p.1 i * (grad u (U.liftAt i p.1 p.2) i)^2 := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
    _ = ∑ e ∈ S.image f, U.edgeWeight e.1 e.2 * (grad u e.1 e.2)^2 := by
      rw [Finset.sum_image (fun p hp q hq h => hinj hp hq h)]
      exact Finset.sum_congr rfl fun p _ => by dsimp [f]; rw [U.edgeWeight_liftAt]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun e _ _ => mul_nonneg (U.edgeWeight_pos _ _).le (sq_nonneg _))

private theorem weighted_pair_sum (hsize : ∀ i, 0 < U.size i) (u : Site d → ℝ)
    (hu : U.inner u (fun _ => 1) = 0) :
    ∑ x ∈ U.vertices, ∑ y ∈ U.vertices, U.vertexWeight x * U.vertexWeight y * (u x-u y)^2 =
      2*(U.volume : ℝ)*∑ x ∈ U.vertices, U.vertexWeight x * (u x)^2 := by
  have h0 : ∑ x ∈ U.vertices, U.vertexWeight x * u x = 0 := by
    unfold inner at hu
    simp only [mul_one] at hu
    exact (div_eq_zero_iff.mp hu).resolve_right (by exact_mod_cast (U.volume_pos_iff.mpr hsize).ne')
  have hw := U.sum_vertexWeight_vertices hsize
  have hy (x : Site d) :
      ∑ y ∈ U.vertices, U.vertexWeight x * U.vertexWeight y * (u x-u y)^2 =
      U.vertexWeight x * ((U.volume : ℝ)*(u x)^2+∑ y ∈ U.vertices, U.vertexWeight y * (u y)^2) := by
    calc
      _ = ∑ y ∈ U.vertices, U.vertexWeight x *
          ((u x)^2 * U.vertexWeight y + U.vertexWeight y*(u y)^2 -
            (2*u x)*(U.vertexWeight y*u y)) := by
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
          ← Finset.mul_sum,← Finset.mul_sum,h0,hw,mul_zero,sub_zero,mul_comm ((u x)^2)]
  simp_rw [hy,mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul]
  have h1 : ∑ x ∈ U.vertices, U.vertexWeight x * ((U.volume:ℝ)*(u x)^2) =
      (U.volume:ℝ)*∑ x ∈ U.vertices,U.vertexWeight x*(u x)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1,hw]
  ring

/-- The weighted Poincaré inequality for a potential of zero vertex mean
on a rectangular cell, uniformly in the side lengths. -/
theorem inner_self_le_meanZero_poincare (hsize : ∀ i, 0 < U.size i) (u : Site d → ℝ)
    (hu : U.inner u (fun _ => 1) = 0) {R : ℝ} (hR : 1 ≤ R)
    (hside : ∀ i, (U.size i : ℝ) ≤ R) :
    U.inner u u ≤ 4*(d:ℝ)^2*R^2*U.edgeInner (grad u) (grad u) := by
  classical
  let E := ∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * (grad u e.1 e.2)^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun e _ => mul_nonneg (U.edgeWeight_pos _ _).le (sq_nonneg _)
  have hV : 0 < (U.volume:ℝ) := by exact_mod_cast U.volume_pos_iff.mpr hsize
  have hc (i : Fin d) : ∑ x ∈ U.vertices, U.vertexWeight x * U.lineCost u i x ≤
      ((U.size i:ℝ)+1)*E := by
    apply (U.sum_lineCost_le u i).trans
    exact mul_le_mul_of_nonneg_left (U.sum_directional_edges_le u i) (by positivity)
  have hpair :
      ∑ x ∈ U.vertices, ∑ y ∈ U.vertices, U.vertexWeight x * U.vertexWeight y * (u x-u y)^2
        ≤ 8*(d:ℝ)^2*R^2*(U.volume:ℝ)*E := by
    calc
      _ ≤ ∑ x ∈ U.vertices, ∑ y ∈ U.vertices,
          U.vertexWeight x * U.vertexWeight y *
            ((4*d:ℝ)*∑ i : Fin d, (U.size i:ℝ)*U.lineCost u i (mix i.val x y)) := by
        refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
        exact mul_le_mul_of_nonneg_left (U.sq_sub_le_mixed_lineCosts u hx hy)
          (mul_nonneg (U.vertexWeight_pos x).le (U.vertexWeight_pos y).le)
      _ = ∑ x ∈ U.vertices, ∑ y ∈ U.vertices, ∑ i : Fin d,
          (4*d:ℝ)*(U.size i:ℝ)*(U.vertexWeight x * U.vertexWeight y * U.lineCost u i (mix i.val x y)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      _ = ∑ i : Fin d, ∑ x ∈ U.vertices, ∑ y ∈ U.vertices,
          (4*d:ℝ)*(U.size i:ℝ)*(U.vertexWeight x * U.vertexWeight y * U.lineCost u i (mix i.val x y)) := by
        simp_rw [Finset.sum_comm (s := U.vertices) (t := (univ : Finset (Fin d)))]
      _ = ∑ i : Fin d,(4*d:ℝ)*(U.size i:ℝ)*((U.volume:ℝ)*
          ∑ x ∈ U.vertices, U.vertexWeight x * U.lineCost u i x) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [← Finset.mul_sum]
        rw [U.sum_mix hsize i.val (U.lineCost u i)]
      _ ≤ ∑ i : Fin d,(4*d:ℝ)*(U.size i:ℝ)*((U.volume:ℝ)*(((U.size i:ℝ)+1)*E)) := by
        gcongr
        exact hc _
      _ ≤ ∑ _i : Fin d, (4*d:ℝ)*R*((U.volume:ℝ)*((2*R)*E)) := by
        apply Finset.sum_le_sum
        intro i _
        gcongr
        · exact hside i
        · linarith [hside i]
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
  rw [U.weighted_pair_sum hsize u hu] at hpair
  unfold inner edgeInner
  have hu' : (∑ x ∈ U.vertices, U.vertexWeight x * u x * u x) =
      ∑ x ∈ U.vertices, U.vertexWeight x*(u x)^2 :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hu']
  have he : (∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * grad u e.1 e.2 * grad u e.1 e.2) = E :=
    Finset.sum_congr rfl fun e _ => by ring
  rw [he,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hV.le
  apply (le_of_mul_le_mul_left ?_ (show 0 < 2*(U.volume:ℝ) by positivity))
  nlinarith only [hpair]

end Box
end OrientedLines.Discrete
