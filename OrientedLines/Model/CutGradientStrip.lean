module

public import OrientedLines.Model.CutGradientStep

/-! # Oscillation of an edge field supported near the boundary -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix
variable {U : Box 3}

private theorem corner_edge (Q : Box 3) (hQ : 0 < Q.volume) (i : Axis) :
    (Q.corner,i) ∈ Q.edges := by
  rw [Q.mem_edges,Q.mem_vertices,Q.mem_vertices]
  constructor
  · intro j
    simp
  · intro j
    have h := Q.volume_pos_iff.mp hQ j
    by_cases hj : j = i
    · subst j
      simp [unit]
      omega
    · simp [unit,Pi.single_eq_of_ne hj]

private theorem corner_outside_strip (Q : Box 3) {R ρ : ℕ} (hR : ∀ j, Q.size j = R)
    (hr : R ≤ ρ) {e : Lattice × Axis} (he : e ∈ Q.edges) (hu : e ∈ U.edges)
    (ho : e ∉ U.boundaryStripEdges (4*ρ)) :
    e ∉ U.boundaryStripEdges (3*ρ) ∧ (Q.corner,e.2) ∉ U.boundaryStripEdges (3*ρ) := by
  have hx := Q.mem_vertices.mp (Q.mem_edges.mp he).1
  have hh (j : Axis) : ¬ (e.1 j ≤ U.corner j + ((4*ρ:ℕ):ℤ) ∨
      U.corner j + U.size j ≤ e.1 j + ((4*ρ:ℕ):ℤ)) :=
    fun h => ho (Finset.mem_filter.mpr ⟨hu,j,h⟩)
  constructor <;> intro hm <;> obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hm).2 <;>
    have hx' := hx j <;> rw [hR] at hx' <;> have := hh j <;>
    (try dsimp only at hj) <;> omega

private theorem cellFluctuation_corner_le (Q : Box 3) (hQ : 0 < Q.volume)
    (F : Environment dfix → Box.EdgeField 3) (hF : ∀ x i, MemLp (fun ω => F ω x i) 2 μ)
    (W : Box.EdgeField 3)
    (h : ∀ e ∈ Q.edges, (∫ ω, (F ω e.1 e.2-F ω Q.corner e.2)^2 ∂μ) ≤ (W e.1 e.2)^2) :
    let G := cellFluctuation F Q
    (∫ ω, Q.edgeInner (G ω) (G ω) ∂μ) ≤ Q.edgeInner W W := by
  intro G
  let B := fun ω => F ω - constField (F ω Q.corner)
  have hB (x : Lattice) (j : Axis) : MemLp (fun ω => B ω x j) 2 μ :=
    (hF x j).sub (hF Q.corner j)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => Q.edgeInner_self_nonneg _)
    (Q.integrable_edgeInner_self_of_memLp_two B hB)
    (ae_of_all _ fun ω => Q.edgeInner_centered_le_const (Q.volume_pos_iff.mp hQ)
      (F ω) (F ω Q.corner))).trans ?_
  simp only [Box.edgeInner,mul_assoc,← sq]
  rw [integral_div,integral_finsetSum _ (fun e _ => (hB e.1 e.2).integrable_sq.const_mul _)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun e he => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h e he) (Q.edgeWeight_pos _ _).le

/-- The corner comparison vanishes off the strip of width 4ρ whenever
the field vanishes off the strip of width 3ρ and the cell side is at most ρ. -/
theorem cellFluctuation_strip_le (P : Partition U) {R L ρ : ℕ}
    (hL : ∀ i, U.size i = L) (hL₀ : 0 < L)
    (hR : ∀ k i, (P.cell k).size i = R) (hr : R ≤ ρ)
    (F : Environment dfix → Box.EdgeField 3) (hF : ∀ x i, MemLp (fun ω => F ω x i) 2 μ)
    (hz : ∀ e ∈ U.edges, e ∉ U.boundaryStripEdges (3*ρ) → ∀ ω, F ω e.1 e.2 = 0)
    (σ : ℝ) (h : ∀ k, ∀ e ∈ (P.cell k).edges,
      (∫ ω, (F ω e.1 e.2 - F ω (P.cell k).corner e.2)^2 ∂μ) ≤ σ^2) :
    cellSecondMoment P (cellFluctuation F) ≤ 72*((4*ρ:ℕ)+1:ℝ)/L*σ^2 := by
  classical
  let W : Box.EdgeField 3 := fun x i => if (x,i) ∈ U.boundaryStripEdges (4*ρ) then σ else 0
  have hw : U.edgeInner W W ≤ 72*((4*ρ:ℕ)+1:ℝ)/L*σ^2 := by
    have hh := (U.integral_edgeInner_boundaryStrip_le («μ»:=environmentLaw dfix) L (4*ρ) hL hL₀
      (fun _ => W) σ (fun _ _ => integrable_const _)
      (fun e _ he => ae_of_all _ fun _ => by simp [W,he])
      (fun e he => by simp [W,he])).2
    simpa only [integral_const,probReal_univ,one_smul] using hh
  refine le_trans ?_ hw
  rw [← P.sum_cells_edgeInner W W]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (cellFluctuation_corner_le (P.cell k) (P.cell_volume_pos k) F hF W ?_) (by positivity)
  intro e he
  by_cases hmem : e ∈ U.boundaryStripEdges (4*ρ)
  · simpa only [W,Prod.mk.eta,if_pos hmem] using h k e he
  · have hu := P.cell_edges_subset k he
    have hc := P.cell_edges_subset k (corner_edge _ (P.cell_volume_pos k) e.2)
    obtain ⟨h₁,h₂⟩ := corner_outside_strip _ (hR k) hr he hu hmem
    have hz' (ω : Environment dfix) : F ω (P.cell k).corner e.2 = 0 := hz _ hc h₂ ω
    simp [hz e hu h₁,hz',W,hmem]

end OrientedLines
