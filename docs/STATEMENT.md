# Theorem 1.1 in Lean: frozen statement and proof status

The frozen source statement belongs to an earlier manuscript revision and records the annealed covariance conclusion. The current source `paper/main.tex` states the annealed mean square displacement asymptotics instead. The original audit and its line references below remain historical.

Source: `paper/main.tex` at commit `3f0ec70`, Section 1.1 (lines 53–92) and
Theorem 1.1 (lines 95–133). Lean 4.33.1, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. Checked on 17 December 2026: all
definitions below compile without `sorry` and use only the axioms `propext`,
`Classical.choice` and `Quot.sound`; the theorem statement elaborates with the
proof body `by sorry`.

**Proof status (22 December 2026).** The current theorem for all three models is
proved in [CurrentTheorem.lean](../OrientedLines/Model/CurrentTheorem.lean), including
the exact annealed mean square displacement asymptotics. The two- and three-direction
path limits are conditional on the cited continuous-time martingale FCLT of
Whitt, represented explicitly by
[ContinuousTimeWhitt.lean](../OrientedLines/Model/ContinuousTimeWhitt.lean).
The full one-direction theorem and the covariance limit for every model are
proved without this input. See
[MixedCovariance.lean](../OrientedLines/Model/MixedCovariance.lean) for the stronger
earlier covariance conclusion and its combination with the conditional path
limits. The frozen declaration itself remains unchanged and quarantined.

The combined statement below is the frozen anchor of the formalisation.

## The statement

```lean
theorem invariance_principle (M : StandardBrownianModel) (m : LineModel) :
    (∀ᵐ ω ∂environmentLaw m.dfix,
      TendstoInDistribution
        (fun (T : ℝ≥0) (z : WalkSpace) =>
          scaledPath (spatialScale m.dfix m.logExponent T) T z)
        atTop (M.scaledPath m.limitCoeff) (fun _ => quenchedLaw ω 0) M.P) ∧
    TendstoInDistribution
      (fun (T : ℝ≥0) (q : Environment m.dfix × WalkSpace) =>
        scaledPath (spatialScale m.dfix m.logExponent T) T q.2)
      atTop (M.scaledPath m.limitCoeff) (fun _ => annealedLaw m.dfix 0) M.P ∧
    (∀ (T : ℝ≥0) (i : Axis),
      MemLp
        (fun q : Environment m.dfix × WalkSpace =>
          scaledPath (spatialScale m.dfix m.logExponent T) T q.2 1 i)
        2 (annealedLaw m.dfix 0)) ∧
    ∀ i j : Axis, Tendsto
      (fun T : ℝ≥0 =>
        cov[fun q : Environment m.dfix × WalkSpace =>
              scaledPath (spatialScale m.dfix m.logExponent T) T q.2 1 i,
            fun q : Environment m.dfix × WalkSpace =>
              scaledPath (spatialScale m.dfix m.logExponent T) T q.2 1 j;
            annealedLaw m.dfix 0])
      atTop
      (𝓝 (cov[fun w => M.scaledPath m.limitCoeff w 1 i,
              fun w => M.scaledPath m.limitCoeff w 1 j; M.P]))
```

The complete file, with its imports, is `InvariancePrinciple.lean` in the
approval packet. The four parts of the conclusion are: the quenched limit for
`ℙ`-almost every environment; the annealed limit; square integrability of the
rescaled position at time one under the annealed law; convergence of its
covariance matrix to that of the limit.

## Correspondence with the manuscript

| Manuscript | Lean | File |
| --- | --- | --- |
| `ℤ³`, axes `e₁, e₂, e₃` (55) | `Lattice := Fin 3 → ℤ`, `Axis := Fin 3`, `unitVec` | `Model/Environment.lean` |
| `d_fix ∈ {1,2,3}` (55); "for each `d_fix`" (96) | `m : LineModel` with `m.dfix = 1, 2, 3`; the axis `i` is oriented when `(i : ℕ) < dfix` (axes numbered from 0) | `Model/LineModel.lean` |
| `U_i = {x : x_i = 0}` (55) | `TransversePlane i := {x : Lattice // x i = 0}` | `Model/Environment.lean` |
| `Ω = ∏_{i ≤ d_fix} {-1,1}^{U_i}` (57) | `Environment dfix := (i : OrientedAxis dfix) → TransversePlane i.1 → Bool`; `true` is `+1`, `false` is `-1` (`sgn`) | `Model/Environment.lean` |
| `ℙ = ⊗_i ⊗_x ½(δ₋₁ + δ₁)` (57) | `environmentLaw dfix := Measure.infinitePi fun i => Measure.infinitePi fun _ => fairOrientation` | `Model/Environment.lean` |
| `ω(x,i) = ω(x - x_i e_i, i)` for `i ≤ d_fix`, `0` otherwise (63) | `drift ω x i` | `Model/Environment.lean` |
| generator `(rates)` (74–77): rates `(1 ± ω(x,i))/2` | `jumpRate ω x (i, b) = (1 + sgn b * drift ω x i) / 2`; `jumpRate_sum : ∑ c, jumpRate ω x c = 3` | `Model/JumpChain.lean` |
| `P_ω`: law of the Markov chain with generator `(rates)` started at the origin (73); total rate three, uniform axis, prescribed or fair direction (78) | `quenchedLaw ω 0 := gapLaw.prod (skeletonLaw ω 0)`: independent exponential holding times of rate three and the jump chain with transition probabilities `jumpRate / 3` (Ionescu-Tulcea); `X(t) = continuousPath 0 z t` | `Model/JumpChain.lean`, `Model/Walk.lean` |
| `𝐏(dω, dX) = ℙ(dω) P_ω(dX)` `(annlaw)` (87–92) | `annealedLaw dfix 0 := environmentLaw dfix ⊗ₘ quenchedKernel dfix 0`, with `quenchedKernel dfix 0 ω = quenchedLaw ω 0` | `Model/Walk.lean` |
| `D([0,∞), ℝ³)` with the `J₁` topology (96) | `SkorokhodSpace (EuclideanSpace ℝ (Fin 3))`; open sets are the sequentially open sets for `IsJ1Limit` (Billingsley, Theorem 16.1) | `Path/Skorokhod.lean` |
| `(X_i(Tt)/a_i(T))_{t ≥ 0}` `(limits)` (97–131) | `scaledPath (spatialScale m.dfix m.logExponent T) T z` | `Model/ScaledPath.lean` |
| normalisations `√(T log T)`, `√(T (log T)^{2/3})`, `√(T (log T)^{1/2})`, `√T` | `spatialScale dfix γ T i`, `logExponent = 1, 2/3, 1/2`; evaluated in `spatialScale_one`, `_two`, `_three` | `Model/ScaledPath.lean`, `Model/Cases.lean` |
| standard Brownian motion `B` in `ℝ³` (96) | `M : StandardBrownianModel`: a jointly Gaussian family `B i t`, mean zero, covariance `δ_{ij} min(s,t)`, every path continuous | `Model/Brownian.lean` |
| limits `π^{-1/2} B₁`, `(3/(2π))^{1/3} B_i`, `(2/π)^{1/4} B` | `M.scaledPath m.limitCoeff`, `limitDeviation`; evaluated in `limitCoeff_one`, `_two`, `_three` | `Model/LineModel.lean`, `Model/Cases.lean` |
| "for `ℙ`-almost every `ω` … under `P_ω` as `T → ∞`" (96) | `∀ᵐ ω ∂environmentLaw m.dfix, TendstoInDistribution … atTop … (fun _ => quenchedLaw ω 0) M.P` | — |
| "The same convergences hold under the annealed law" (132) | second part of the conclusion | — |
| "the annealed covariance matrix of the rescaled position at time one converges to the covariance matrix of the corresponding Brownian limit" (132) | third and fourth parts of the conclusion | — |

## What of the statement is proved

Every clause of the earlier statement has a corresponding active-library theorem:
square integrability and covariance convergence are unconditional, and
the two functional limits are proved from the explicitly stated Whitt input
for the mixed-direction models. The current manuscript's mean square
displacement asymptotics are proved unconditionally in
[CurrentTheorem.lean](../OrientedLines/Model/CurrentTheorem.lean).

## Historical statement-design points

1. **Definition of `P_ω`.** The manuscript defines `P_ω` as the law of the
   Markov chain with generator `(rates)`. In Lean it is constructed: the jump
   chain with transition probabilities `(1 ± ω(x,i))/6` and independent
   exponential holding times of rate three. This is the construction used for
   the square-ice theorem. That the constructed process has generator
   `(rates)` is a theorem to be proved in the first layer of the proof.
2. **The clock on a null set.** The partial sums of the holding times form a
   clock when the holding times are positive and their sum diverges. This
   holds almost surely (`ae_goodGaps`, proved). On the complementary null set
   the path is defined with jumps at the times `1, 2, 3, …`
   (`realizedJumpClock`), as in the square-ice formalisation.
3. **The `J₁` topology.** It is defined by its convergent sequences, as in the
   square-ice formalisation, for paths in an arbitrary metric space.
4. **The Brownian motion.** The theorem holds for every `StandardBrownianModel`
   (sample space in `Type`, every path continuous). The square-ice statement
   asserts the existence of one such model. Existence is proved separately here
   (`nonempty_standardBrownianModel`).
5. **One theorem for the three cases**, indexed by `LineModel`. A split into
   three theorems is possible; it changes nothing in the mathematics.
6. **Square integrability.** The third part of the conclusion is not written
   in Theorem 1.1. It makes explicit that the covariance matrix exists. Without
   it the convergence of an off-diagonal entry to zero would also hold for a
   non-integrable coordinate, since the covariance of non-integrable functions
   is zero in Mathlib. An alternative without the normalisation is: for every
   `t ≥ 0` and every axis `i`, the coordinate `X_i(t)` is square integrable
   under the annealed law. It implies the present form.
7. **Encodings.** Orientations are Booleans; `T` ranges over `ℝ≥0`; `ℝ³` is
   `EuclideanSpace ℝ (Fin 3)`.

## Historical independent audit

An auditor who did not write the statement compared it with `paper/main.tex`
on 17 December 2026 (report: `AUDIT_independent.md` in the approval packet).
Verdict: `STATEMENT_VERDICT: PASS`, no blocking defect. Binders: 6 from the
source, 4 typing data, none in excess. The auditor checked in Lean that the
statement for one, two and three oriented axes is equal to the three displays
`(limits)`, that the orientations are fair and independent, the transition law
of the jump chain at every step, the independence and the rate of the holding
times, and the independence of the Brownian coordinates. These lemmas are now
part of the library (`Model/JumpChainStep.lean`, `Model/WalkLaw.lean`,
`Model/EnvironmentLawBasic.lean`, `Model/BrownianBasic.lean`,
`Path/SkorokhodBasic.lean`).

The audit leaves three obligations for the proof, none of which changes the
statement:

1. The identification of the topology of `SkorokhodSpace` with the `J₁`
   topology rests on Billingsley, Theorem 16.1, and on metrisability. Neither
   is proved in Lean. The proof of the theorem needs in any case that the Borel
   sigma-algebra is generated by the evaluations. The auditor read the two
   displays of Theorem 16.1 in a scanned copy only; they should be compared
   with the printed book.
2. That the constructed walk is the Markov chain with generator `(rates)` is
   checked for the jump chain and the holding times, and the discrete-time
   Dynkin identity for the environment chain is proved
   (`Model/MarkovProperty.lean`); the continuous-time Dynkin formula is not yet
   in the library.
3. The covariance in the statement is centred. The manuscript computes second
   moments (lines 2066–2078 and 2133–2138). The proof therefore needs
   `𝐄 X(T) = 0`. **This obligation is discharged**:
   `integral_annealed_continuousPath` in `Model/PathMean.lean` proves
   `𝐄[X_i(t)] = 0` for every axis `i` and every time `t ≥ 0`.

`OrientedLines/Path/Skorokhod.lean` received two lemmas during the audit; its
definitions did not change. The file hashes are pinned again at approval.

## Historical remarks on the earlier manuscript

Found while transcribing; to be confirmed by the author.

- Line 132 states convergence of the annealed covariance matrix. Section 6.2,
  Step 4, and Section 6.3, Step 4, prove convergence of second moments. The two
  agree because the annealed mean of `X(T)` is zero, which is not stated there.
- Line 132: the Brownian covariance matrix is that of the limit at time one.
- The normalisations `√(T (log T)^γ)` are defined for `T > 1` only.
- Line 59: comma after the family `(ω(x,i))`. Line 42 writes the
  normalisations with `t`, the theorem with `T`.

## Proved with the statement layer

| Theorem | File | Content |
| --- | --- | --- |
| `nonempty_standardBrownianModel` | `Model/BrownianExistence.lean` | A standard Brownian motion in `ℝ³` exists. |
| `ae_goodGaps`, `ae_goodGaps_quenchedLaw` | `Model/ClockGood.lean` | The holding times form a clock almost surely. |
| `jumpRate_sum`, `skeletonLaw_first_move` | `Model/JumpChain.lean` | Total rate three; the first move from `x` is `c` with probability `jumpRate ω x c / 3`. |
| `spatialScale_one`, `_two`, `_three`, `limitCoeff_one`, `_two`, `_three` | `Model/Cases.lean` | The normalisations and limits of the three displays `(limits)`. |
| `isCadlagPath_continuousPath`, `continuousPath_zero` | `Model/Walk.lean` | Every path is càdlàg and starts at the origin. |
| `skeleton_step`, `nextChoice_along` | `Model/JumpChainStep.lean` | Given the first `k + 1` moves, the next move is `c` with probability `jumpRate ω x c / 3` at the current position `x`. |
| `iIndep_gaps`, `gap_cdf`, `quenched_indep` | `Model/WalkLaw.lean` | The holding times are independent with distribution function `1 - exp(-3x)` and independent of the jump chain. |
| `measurePreserving_translate`, `drift_translate` | `Model/Translation.lean` | `(τ_x ω)(y,i) = ω(x+y,i)` and `ℙ` is invariant under `τ_x` (Section 2.4, line 473). |

| `envGenerator_eq`, `integral_envGenerator_eq_zero` | `Model/EnvironmentProcess.lean` | The generator of the environment seen from the walker, the identity `(envgen)` of line 482, and the invariance of `ℙ` for the environment process (line 485). |
| `integral_mul_envGenerator`, `integral_mul_envGenerator_nonpos` | `Model/DirichletForm.lean` | The Dirichlet form of the environment process, `∫ f · 𝒢f = -½ ∑ᵢ ∫ (τ_{eᵢ}f - f)²`, and the resulting non-positivity of `𝒢` (Section 2.1, line 485). |
| `ae_eq_const_of_integral_mul_envGenerator_eq_zero` | `Model/DirichletForm.lean` | Ergodicity of the environment process: a bounded measurable function whose Dirichlet form vanishes is almost everywhere constant (Section 2.1). |
| `integral_drift`, `sum_choice_spatialJump`, `integral_annealed_jump`, `integral_annealed_walkState` | `Model/WalkMean.lean` | The walk has mean zero under the annealed law at every jump time: the mean displacement of a move is one third of the local drift, and the drift at the position of the walk has mean zero by stationarity of the environment seen from the walker. |
| `Discrete.Box`, `Discrete.Box.edgeInner_grad`, `Discrete.Box.streamForm_skew` | `Discrete/Box.lean` | The rectangular cells of Section 2.2 with their face weights, the normalised inner products, the weighted adjoint `(adjoint)`, the product rule `(product)`, the plaquette averages `(faceavg)` and the stream form `(stream)`. |
| `transLp`, `laplacianLp`, `inner_laplacianLp_self`, `shiftedLaplacianEquiv`, `norm_shiftedLaplacianEquiv_symm_le` | `Model/LaplacianL2.lean` | The translations as isometries of `L²(ℙ)`, the operator `H = ½∇^*∇` with its Dirichlet identity and self-adjointness, and the resolvent `(λ + H)^{-1}` of `(maxadd)` for every `λ > 0`, with the identity `⟨f, h⟩ = λ‖h‖² + ⟨h, Hh⟩` and the three estimates it yields. |
| `gradient`, `adjGradient`, `integral_gradient_mul`, `laplacian_eq_gradient`, `envGenerator_eq_gradient` | `Model/DiscreteGradient.lean` | The difference operators `∇_i`, `∇_i^*` of Section 2.2, their adjointness on `L²(ℙ)`, and the identities of Section 2.1 in that notation. |
| `adjEnvGenerator`, `adjEnvGenerator_eq`, `integral_mul_envGenerator_eq_integral_adj` | `Model/AdjointGenerator.lean` | The adjoint `G*` of the generator and the duality `⟨f, Gg⟩ = ⟨G*f, g⟩` of the display `(Ggen)`, which is where the doubly stochastic condition enters. |
| `symRate`, `antiRate`, `symRate_eq`, `antiRate_eq`, `symRate_pos`, `integral_antiRate`, `symRate_flip_translate`, `antiRate_flip_translate`, `sum_antiRate`, `sum_jumpRate_flip_translate` | `Model/StandingHypotheses.lean` | The standing hypotheses of Section 2.1 — `(ds)`, `(sv)`, `(ell)`, `(flow)` — verified for the line environments. |
| `quenchedMean`, `quenched_continuousPath_mean`, `integral_annealed_continuousPath` | `Model/PathMean.lean` | **`𝐄[X_i(t)] = 0`** for every axis and every time: the centring recorded as an obligation by the audit of the statement. |
| `quenched_markov_step`, `annealed_markov_step`, `annealed_markov_first` | `Model/MarkovProperty.lean` | The Markov property of the environment chain in test-function form — the discrete-time Dynkin identity, with the transfer operator as the one-step mean. |
| `transfer`, `sum_choice_translate`, `integral_transfer`, `quenched_walk`, `integral_envSeen` | `Model/EnvironmentChain.lean` | The transfer operator of the environment chain, its expression through the generator, the invariance of `ℙ` for it, the quenched expectation after `k` jumps as its `k`-th power, and the stationarity of the environment seen from the walker under the annealed law (Section 2.1). |
| `integral_drift_mul_drift` | `Model/DriftCovariance.lean` | The covariance of the drifts (line 487). |
| `measure_eq_zero_or_one_of_translationInvariant` | `Model/Ergodicity.lean` | Ergodicity of the translation action: every event invariant under all lattice translations has probability zero or one (lines 473–480). |
| `ae_eq_comp_translate_of_generators`, `measure_eq_zero_or_one_of_ae_translationInvariant`, `exists_ae_eq_const_of_ae_translationInvariant` | `Model/Ergodicity.lean` | The almost-sure form: invariance under the three unit translations propagates to the whole lattice, almost-invariant events have probability zero or one, and almost-invariant functions are almost everywhere constant. |
| `measurable_continuousPath`, `measurable_scaledPath_eval`, `abs_continuousPath_le` | `Model/PathMeasurability.lean` | The position of the walk at a fixed time is measurable, and each of its coordinates is bounded by the number of jumps by that time. |
| `memLp_two_scaledPath_statement` | `Model/PathMoments.lean` | **The third part of the conclusion of Theorem 1.1**: for each of the three models and every time scale, every coordinate of the rescaled position at time one is square integrable under the annealed law. |

Checked on 17 December 2026 after a rebuild of the project from a clean state:
no error, no warning, no `sorry`; of the 1,022 declarations under the
`OrientedLines` namespace, 813 of them theorems, none uses an axiom other than
`propext`, `Classical.choice` and `Quot.sound`.
