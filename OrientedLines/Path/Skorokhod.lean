module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import OrientedLines.Path.JumpClock

/-!
# The Skorokhod space on the half-line

`SkorokhodSpace E` is the space `D([0,∞), E)` of càdlàg paths: functions on the
nonnegative reals which are right-continuous at every time and have a left limit
at every time. (At time zero the left-limit condition is vacuous.)

We take the sequential definition of the Skorokhod `J₁` topology with increasing
homeomorphisms of the half-line. A sequence `y n` converges to `x` if there are
increasing bijections `e n` of `[0,∞)` which converge to the identity uniformly
on the whole half-line and such that `y n ∘ e n` converges to `x` uniformly on
every compact time interval. This is the characterisation of convergence in
`D([0,∞))` in Billingsley, *Convergence of Probability Measures*, second
edition, Theorem 16.1; see Ethier and Kurtz, *Markov Processes*,
Proposition 3.5.3, for paths in a metric space. The `J₁` topology is metrisable,
so its open sets are exactly the sets which are sequentially open for this
convergence, and this is how the topology is defined below. Measurability
refers to its Borel sigma-algebra.
-/

@[expose] public section

open Filter Set
open scoped NNReal ENNReal Topology

namespace OrientedLines

/-- The Skorokhod space `D([0,∞), E)`: paths which are right-continuous and have
left limits at every time. -/
structure SkorokhodSpace (E : Type*) [TopologicalSpace E] where
  /-- The underlying function of time. -/
  toFun : ℝ≥0 → E
  rightContinuous : ∀ t, ContinuousWithinAt toFun (Ioi t) t
  leftLimit : ∀ t, ∃ l, Tendsto toFun (𝓝[<] t) (𝓝 l)

namespace SkorokhodSpace

variable {E : Type*}

instance [TopologicalSpace E] : CoeFun (SkorokhodSpace E) (fun _ => ℝ≥0 → E) :=
  ⟨toFun⟩

@[ext]
theorem ext [TopologicalSpace E] {x y : SkorokhodSpace E} (h : ∀ t, x t = y t) : x = y := by
  cases x; cases y; congr; exact funext h

/-- Convergence of a sequence of paths in the Skorokhod `J₁` sense: the changes
of time converge to the identity uniformly on `[0,∞)`, and after the changes of
time the paths converge uniformly on each compact interval `[0,H]`. -/
def IsJ1Limit [PseudoEMetricSpace E] (x : SkorokhodSpace E) (y : ℕ → SkorokhodSpace E) : Prop :=
  ∃ e : ℕ → (ℝ≥0 ≃o ℝ≥0), ∀ H : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε →
    ∀ᶠ n in atTop, (∀ t, edist (e n t) t < ε) ∧
      ∀ t ≤ H, edist (x t) (y n (e n t)) < ε

/-- The Skorokhod `J₁` topology: a set is open if every `J₁`-convergent sequence
whose limit lies in the set is eventually in the set. -/
instance [PseudoEMetricSpace E] : TopologicalSpace (SkorokhodSpace E) where
  IsOpen U := ∀ x ∈ U, ∀ y, x.IsJ1Limit y → ∀ᶠ n in atTop, y n ∈ U
  isOpen_univ := fun _ _ _ _ => Eventually.of_forall fun _ => mem_univ _
  isOpen_inter := by
    intro A B ha hb x hx y h
    exact (ha x hx.1 y h).and (hb x hx.2 y h)
  isOpen_sUnion := by
    intro S h x hx y hy
    obtain ⟨A, ha, hx⟩ := mem_sUnion.mp hx
    exact (h A ha x hx y hy).mono fun _ hn => mem_sUnion.mpr ⟨A, ha, hn⟩

/-- Measurability of sets of paths is Borel measurability for the `J₁` topology. -/
instance [PseudoEMetricSpace E] : MeasurableSpace (SkorokhodSpace E) := borel _

instance [PseudoEMetricSpace E] : BorelSpace (SkorokhodSpace E) := ⟨rfl⟩

theorem isOpen_iff [PseudoEMetricSpace E] {U : Set (SkorokhodSpace E)} :
    IsOpen U ↔ ∀ x ∈ U, ∀ y, x.IsJ1Limit y → ∀ᶠ n in atTop, y n ∈ U :=
  Iff.rfl

/-- A `J₁`-convergent sequence converges in the `J₁` topology. -/
theorem IsJ1Limit.tendsto [PseudoEMetricSpace E] {x : SkorokhodSpace E}
    {y : ℕ → SkorokhodSpace E} (h : x.IsJ1Limit y) : Tendsto y atTop (𝓝 x) := by
  rw [tendsto_nhds]
  intro U hU hx
  exact hU x hx y h

/-- Uniform convergence on every compact time interval implies `J₁` convergence: no
change of time is needed. -/
theorem IsJ1Limit.of_locallyUniform [PseudoEMetricSpace E] {x : SkorokhodSpace E}
    {y : ℕ → SkorokhodSpace E}
    (h : ∀ H : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ t ≤ H, edist (x t) (y n t) < ε) :
    x.IsJ1Limit y := by
  refine ⟨fun _ => OrderIso.refl ℝ≥0, fun H ε hε => ?_⟩
  filter_upwards [h H ε hε] with n hn
  exact ⟨fun t => by simpa using hε, fun t ht => by simpa using hn t ht⟩

/-- A constant sequence converges to its value. -/
theorem IsJ1Limit.const [PseudoEMetricSpace E] (x : SkorokhodSpace E) :
    x.IsJ1Limit (fun _ => x) :=
  IsJ1Limit.of_locallyUniform fun _ ε hε =>
    Eventually.of_forall fun _ t _ => by simpa using hε

/-- A continuous path is a point of the Skorokhod space. -/
def ofContinuous [TopologicalSpace E] (f : ℝ≥0 → E) (hf : Continuous f) : SkorokhodSpace E where
  toFun := f
  rightContinuous := fun _ => hf.continuousAt.continuousWithinAt
  leftLimit := fun t => ⟨f t, hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

@[simp] theorem ofContinuous_apply [TopologicalSpace E] (f : ℝ≥0 → E) (hf : Continuous f)
    (t : ℝ≥0) : ofContinuous f hf t = f t := rfl

/-- A path which is càdlàg on the whole real line, run at speed `c ≥ 0` and
observed on the half-line: `t ↦ X (c * t)`. -/
def ofCadlag [TopologicalSpace E] (X : ℝ → E) (hX : JumpClock.IsCadlagPath X) (c : ℝ≥0) :
    SkorokhodSpace E where
  toFun t := X ((c : ℝ) * (t : ℝ))
  rightContinuous := by
    intro t
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ≥0 => X 0) (Ioi t) t)
    · have hc' : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
      have hδ : Continuous (fun s : ℝ≥0 => (c : ℝ) * (s : ℝ)) := by fun_prop
      have hmaps : MapsTo (fun s : ℝ≥0 => (c : ℝ) * (s : ℝ)) (Ioi t) (Ioi ((c : ℝ) * (t : ℝ))) :=
        fun s hs => mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.mpr hs) hc'
      exact ContinuousWithinAt.comp (g := X) (f := fun s : ℝ≥0 => (c : ℝ) * (s : ℝ))
        (hX.1 ((c : ℝ) * (t : ℝ))) hδ.continuousAt.continuousWithinAt hmaps
  leftLimit := by
    intro t
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨X 0, by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 => X 0) (𝓝[<] t) (𝓝 (X 0)))⟩
    · have hc' : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
      have hδ : Continuous (fun s : ℝ≥0 => (c : ℝ) * (s : ℝ)) := by fun_prop
      obtain ⟨l, hl⟩ := hX.2 ((c : ℝ) * (t : ℝ))
      have hlim : Tendsto (fun s : ℝ≥0 => (c : ℝ) * (s : ℝ)) (𝓝[<] t)
          (𝓝[<] ((c : ℝ) * (t : ℝ))) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hδ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.mpr hs) hc'
      exact ⟨l, hl.comp hlim⟩

@[simp] theorem ofCadlag_apply [TopologicalSpace E] (X : ℝ → E) (hX : JumpClock.IsCadlagPath X)
    (c t : ℝ≥0) : ofCadlag X hX c t = X ((c : ℝ) * (t : ℝ)) := rfl

end SkorokhodSpace

end OrientedLines
