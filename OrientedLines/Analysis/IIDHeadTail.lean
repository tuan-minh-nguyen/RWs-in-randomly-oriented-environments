module

public import Mathlib.Probability.Independence.InfinitePi

/-! # The head and tail of an iid sequence -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
namespace OrientedLines

variable {α : Type*}

/-- Prepend a sample to a sequence. -/
def prependIID (p : α × (ℕ → α)) : ℕ → α
  | 0 => p.1
  | n + 1 => p.2 n

@[simp] theorem prependIID_zero (p : α × (ℕ → α)) : prependIID p 0 = p.1 := rfl
@[simp] theorem prependIID_succ (p : α × (ℕ → α)) (n : ℕ) :
    prependIID p (n + 1) = p.2 n := rfl

variable [MeasurableSpace α]

theorem measurable_prependIID : Measurable (prependIID (α := α)) := by
  refine measurable_pi_lambda _ fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

variable (μ : Measure α) [IsProbabilityMeasure μ]

private def succEmbedding : ℕ ↪ ℕ := ⟨Nat.succ, fun _ _ h => Nat.succ.inj h⟩

/-- Prepending an independent sample with the same law preserves the iid product. -/
theorem map_prod_prependIID :
    Measure.map (prependIID (α := α)) (μ.prod (Measure.infinitePi fun _ : ℕ => μ)) =
      (Measure.infinitePi fun _ : ℕ => μ) := by
  classical
  apply Measure.eq_infinitePi
  intro s A hA
  let u : Finset ℕ := (s.erase 0).image Nat.pred
  have hu : u.map succEmbedding = s.erase 0 := by
    ext n
    cases n with
    | zero => simp [succEmbedding]
    | succ n =>
        constructor
        · intro h
          obtain ⟨j, hj, hjn⟩ := Finset.mem_map.mp h
          have hjn' : j = n := Nat.succ.inj hjn
          subst j
          obtain ⟨l, hl, hln⟩ := Finset.mem_image.mp hj
          have hl0 := (Finset.mem_erase.mp hl).1
          have hls : l = n + 1 := by
            cases l with
            | zero => exact (hl0 rfl).elim
            | succ l => simpa using congrArg Nat.succ hln
          simpa only [hls] using hl
        · intro h
          exact Finset.mem_map.mpr ⟨n, Finset.mem_image.mpr ⟨n + 1, h, rfl⟩, rfl⟩
  let D : Set α := if 0 ∈ s then A 0 else Set.univ
  let V : Set (ℕ → α) := Set.pi u (fun n => A (n + 1))
  have hD : MeasurableSet D := by
    dsimp only [D]
    split
    · exact hA 0
    · exact MeasurableSet.univ
  have hV : MeasurableSet V := MeasurableSet.pi u.countable_toSet fun n _ => hA (n + 1)
  have heq : prependIID ⁻¹' Set.pi s A = D ×ˢ V := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · by_cases h0 : 0 ∈ s
        · simpa [D, h0] using h 0 h0
        · simp [D, h0]
      · intro j hj
        have hj' : j + 1 ∈ s.erase 0 := hu ▸ Finset.mem_map.mpr ⟨j, hj, rfl⟩
        exact h (j + 1) (Finset.mem_of_mem_erase hj')
    · rintro ⟨hd, hv⟩ j hj
      cases j with
      | zero => simpa [D, hj] using hd
      | succ j =>
          have hj' : j + 1 ∈ s.erase 0 := Finset.mem_erase.mpr ⟨by omega, hj⟩
          have hu' : j + 1 ∈ u.map succEmbedding := hu.symm ▸ hj'
          obtain ⟨l, hl, hlj⟩ := Finset.mem_map.mp hu'
          have he : l = j := Nat.succ.inj hlj
          subst l
          exact hv j hl
  rw [Measure.map_apply measurable_prependIID (MeasurableSet.pi s.countable_toSet
    fun n _ => hA n), heq, Measure.prod_prod]
  change μ D * (Measure.infinitePi fun _ : ℕ => μ) V = _
  rw [show V = Set.pi u (fun n => A (n + 1)) from rfl,
    Measure.infinitePi_pi _ (fun n _ => hA (n + 1))]
  have hprod : (∏ j ∈ u, μ (A (j + 1))) = ∏ j ∈ s.erase 0, μ (A j) := by
    rw [← hu, Finset.prod_map]
    rfl
  rw [hprod]
  by_cases h0 : 0 ∈ s
  · simp only [D, if_pos h0]
    rw [← Finset.mul_prod_erase _ _ h0]
  · simp [D, h0]

end OrientedLines
