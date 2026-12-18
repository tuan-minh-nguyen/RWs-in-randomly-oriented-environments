module

public import OrientedLines.Model.Reflection

/-!
# Symmetries of the lines

The orientations are independent and fair, one for each line, so `ℙ` is nothing but the fair
product measure over the set of lines, read through the identification of an environment
with a family of orientations indexed by `LineIndex`. Mathlib's `infinitePi_map_piCurry`
supplies that identification.

From it, every symmetry of the lines preserves `ℙ`: a permutation of the lines, because the
product measure is exchangeable, and a reversal of any chosen set of lines, because the fair
law on one orientation is invariant under negation. All the symmetries of Proposition 2.2 are
of this form — the reflections, the reversal of every orientation, and the permutations of two
oriented directions, which are the hardest to treat directly because they move the axis an
orientation belongs to.

## Main results

* `OrientedLines.envCurry`: an environment as a family of orientations indexed by the lines.
* `OrientedLines.lineSymm`: the symmetry given by a permutation of the lines and a set of
  lines to reverse.
* `OrientedLines.measurePreserving_lineSymm`: it preserves `ℙ`.
* `OrientedLines.measurePreserving_permEnv`: in particular a permutation of the axes
  preserves `ℙ`, which is Proposition 2.2's second symmetry argument.
* `OrientedLines.drift_permEnv`: and it acts on the drift field as the permutation of the
  lattice.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace OrientedLines

variable {dfix : ℕ}

/-- the fair product law of the orientations, one for each line -/
noncomputable def lineLaw (dfix : ℕ) : Measure (LineIndex dfix → Bool) :=
  Measure.infinitePi fun _ : LineIndex dfix => fairOrientation

instance (dfix : ℕ) : IsProbabilityMeasure (lineLaw dfix) := by
  unfold lineLaw
  infer_instance

/-- **an environment is a family of orientations indexed by the lines**. -/
noncomputable def envCurry : (LineIndex dfix → Bool) ≃ᵐ Environment dfix :=
  MeasurableEquiv.piCurry fun _ _ => Bool

/-- **the law of the environment is the fair product over the lines**. -/
theorem measurePreserving_envCurry :
    MeasurePreserving (envCurry (dfix := dfix)) (lineLaw dfix) (environmentLaw dfix) :=
  ⟨envCurry.measurable,
    Measure.infinitePi_map_piCurry fun _ (_ : TransversePlane _) => fairOrientation⟩

/-- **a permutation of the lines preserves the product law**. -/
theorem measurePreserving_lineReindex (e : LineIndex dfix ≃ LineIndex dfix) :
    MeasurePreserving (fun (f : LineIndex dfix → Bool) k => f (e k)) (lineLaw dfix)
      (lineLaw dfix) := by
  refine ⟨measurable_pi_lambda _ fun k => measurable_pi_apply _, ?_⟩
  unfold lineLaw
  have h := Measure.infinitePi_map_piCongrLeft
    (μ := fun _ : LineIndex dfix => fairOrientation) e.symm
  convert h using 2
  funext f k
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

/-- **reversing any chosen set of lines preserves the product law**. -/
theorem measurePreserving_lineFlip (c : LineIndex dfix → Bool) :
    MeasurePreserving (fun (f : LineIndex dfix → Bool) k => xor (c k) (f k)) (lineLaw dfix)
      (lineLaw dfix) := by
  refine ⟨measurable_pi_lambda _ fun k =>
    (measurable_of_countable (fun b : Bool => xor (c k) b)).comp (measurable_pi_apply k), ?_⟩
  rw [lineLaw, Measure.infinitePi_map_pi (μ := fun _ : LineIndex dfix => fairOrientation)
    (f := fun k : LineIndex dfix => fun b : Bool => xor (c k) b)
    fun _ => measurable_of_countable _]
  simp only [map_xor_fairOrientation]

/-- **a symmetry of the lines**: permute them by `e` and reverse those in `c`. -/
noncomputable def lineSymm (e : LineIndex dfix ≃ LineIndex dfix) (c : LineIndex dfix → Bool)
    (ω : Environment dfix) : Environment dfix :=
  envCurry fun k => xor (c k) (envCurry.symm ω (e k))

/-- **every symmetry of the lines preserves `ℙ`**. -/
theorem measurePreserving_lineSymm (e : LineIndex dfix ≃ LineIndex dfix)
    (c : LineIndex dfix → Bool) :
    MeasurePreserving (lineSymm e c) (environmentLaw dfix) (environmentLaw dfix) :=
  measurePreserving_envCurry.comp
    ((measurePreserving_lineFlip c).comp
      ((measurePreserving_lineReindex e).comp
        (MeasurePreserving.symm envCurry measurePreserving_envCurry)))

/-! ### Permuting the axes -/

/-- the permutation a permutation of the axes induces on the transverse planes. -/
def planePerm (σ : Equiv.Perm Axis) (i : Axis) : TransversePlane i ≃ TransversePlane (σ i) where
  toFun u := ⟨fun m => u.1 (σ.symm m), by
    show u.1 (σ.symm (σ i)) = 0
    rw [σ.symm_apply_apply]
    exact u.2⟩
  invFun v := ⟨fun m => v.1 (σ m), v.2⟩
  left_inv u := Subtype.ext (funext fun m => by simp)
  right_inv v := Subtype.ext (funext fun m => by simp)

/-- a permutation of the axes that preserves the oriented ones permutes them. -/
def orientedPerm (σ : Equiv.Perm Axis)
    (hσ : ∀ a : Axis, ((σ a : ℕ) < dfix ↔ (a : ℕ) < dfix)) :
    OrientedAxis dfix ≃ OrientedAxis dfix where
  toFun i := ⟨σ i.1, (hσ i.1).2 i.2⟩
  invFun i := ⟨σ.symm i.1, by
    have h := (hσ (σ.symm i.1)).1
    rw [σ.apply_symm_apply] at h
    exact h i.2⟩
  left_inv i := Subtype.ext (σ.symm_apply_apply i.1)
  right_inv i := Subtype.ext (σ.apply_symm_apply i.1)

/-- hence it permutes the lines. -/
def linePerm (σ : Equiv.Perm Axis)
    (hσ : ∀ a : Axis, ((σ a : ℕ) < dfix ↔ (a : ℕ) < dfix)) :
    LineIndex dfix ≃ LineIndex dfix :=
  Equiv.sigmaCongr (orientedPerm σ hσ) fun i => planePerm σ i.1

/-- **the action of a permutation of the axes on the environment**. -/
noncomputable def permEnv (σ : Equiv.Perm Axis)
    (hσ : ∀ a : Axis, ((σ a : ℕ) < dfix ↔ (a : ℕ) < dfix)) :
    Environment dfix → Environment dfix :=
  lineSymm (linePerm σ hσ) fun _ => false

/-- **permuting the axes preserves `ℙ`**: Proposition 2.2's second symmetry argument, that
permuting any two oriented directions preserves the law. -/
theorem measurePreserving_permEnv (σ : Equiv.Perm Axis)
    (hσ : ∀ a : Axis, ((σ a : ℕ) < dfix ↔ (a : ℕ) < dfix)) :
    MeasurePreserving (permEnv σ hσ) (environmentLaw dfix) (environmentLaw dfix) :=
  measurePreserving_lineSymm _ _

/-- the permutation of the lattice induced by a permutation of the axes. -/
def permLattice (σ : Equiv.Perm Axis) (x : Lattice) : Lattice := fun m => x (σ.symm m)

theorem permEnv_apply (σ : Equiv.Perm Axis)
    (hσ : ∀ a : Axis, ((σ a : ℕ) < dfix ↔ (a : ℕ) < dfix)) (ω : Environment dfix)
    (i : OrientedAxis dfix) (u : TransversePlane i.1) :
    permEnv σ hσ ω i u = ω (orientedPerm σ hσ i) (planePerm σ i.1 u) := by
  show xor false (envCurry.symm ω (linePerm σ hσ ⟨i, u⟩)) = _
  rw [Bool.false_xor]
  rfl

/-- the permutation commutes with the projection onto a transverse plane. -/
theorem planePerm_transverse (σ : Equiv.Perm Axis) (j : Axis) (x : Lattice) :
    planePerm σ j (transverse j x) = transverse (σ j) (permLattice σ x) := by
  apply Subtype.ext
  funext m
  show Function.update x j 0 (σ.symm m)
    = Function.update (permLattice σ x) (σ j) 0 m
  by_cases hm : m = σ j
  · subst hm
    rw [Function.update_self, σ.symm_apply_apply, Function.update_self]
  · have hm' : σ.symm m ≠ j := fun hc => hm (by rw [← hc, σ.apply_symm_apply])
    rw [Function.update_of_ne hm', Function.update_of_ne hm]
    rfl

/-- **a permutation of the axes acts on the drift field as the permutation of the lattice**:
the half of Proposition 2.2's second symmetry argument that identifies the action. -/
theorem drift_permEnv (σ : Equiv.Perm Axis)
    (hσ : ∀ a : Axis, ((σ a : ℕ) < dfix ↔ (a : ℕ) < dfix)) (ω : Environment dfix)
    (x : Lattice) (j : Axis) :
    drift (permEnv σ hσ ω) x j = drift ω (permLattice σ x) (σ j) := by
  unfold drift
  by_cases h : (j : ℕ) < dfix
  · rw [dif_pos h, dif_pos ((hσ j).2 h), permEnv_apply, planePerm_transverse]
    rfl
  · rw [dif_neg h, dif_neg (fun hc => h ((hσ j).1 hc))]

end OrientedLines
