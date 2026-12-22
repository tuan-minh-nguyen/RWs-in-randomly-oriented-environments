# Theorem 1.1 in Lean

Source: [paper/main.tex, Theorem 1.1](../paper/main.tex#L121), updated on 22 December 2026. The current theorem is in [CurrentTheorem.lean](../OrientedLines/Model/CurrentTheorem.lean).

## Current statement

```lean
theorem invariance_principle_current (W : ContinuousTimeWhitt) (m : LineModel) (B : StandardBrownianModel) :
    (∀ᵐ ω ∂environmentLaw m.dfix,
      TendstoInDistribution (fun T : ℝ≥0=>scaledPath (spatialScale m.dfix m.logExponent T) T)
        atTop (B.scaledPath m.limitCoeff) (fun _=>quenchedLaw ω 0) B.P) ∧
    TendstoInDistribution
      (fun T : ℝ≥0=>fun p : Environment m.dfix×WalkSpace=>scaledPath (spatialScale m.dfix m.logExponent T) T p.2)
      atTop (B.scaledPath m.limitCoeff) (fun _=>annealedLaw m.dfix 0) B.P ∧
    annealedMeanSquare m.dfix ~[atTop] leadingMeanSquare m
```

For each of the three models and any standard Brownian motion in three dimensions, we prove the quenched and annealed path limits and the annealed mean square displacement asymptotic, conditional on `ContinuousTimeWhitt`. This proposition states the cited continuous-time martingale functional central limit theorem in the form used in the proof. It is a premise, not a project-defined axiom. We prove the one-direction theorem and the three mean square displacement asymptotics without that premise.

| Manuscript object or conclusion | Lean declaration and file |
| --- | --- |
| Lattice, independent orientations, environment law | `Lattice`, `Environment`, `environmentLaw`, `drift` in [Environment.lean](../OrientedLines/Model/Environment.lean) |
| Jump rates, total rate three | `jumpRate`, `jumpRate_sum` in [JumpChain.lean](../OrientedLines/Model/JumpChain.lean) |
| Quenched and annealed laws; continuous-time walk | `quenchedLaw`, `annealedLaw`, `continuousPath` in [Walk.lean](../OrientedLines/Model/Walk.lean) |
| Standard Brownian motion | `StandardBrownianModel` in [Brownian.lean](../OrientedLines/Model/Brownian.lean); existence in [BrownianExistence.lean](../OrientedLines/Model/BrownianExistence.lean) |
| Scaling and the three limiting constants | `spatialScale`, `scaledPath` in [ScaledPath.lean](../OrientedLines/Model/ScaledPath.lean); `LineModel` in [LineModel.lean](../OrientedLines/Model/LineModel.lean); [case identities](../OrientedLines/Model/Cases.lean) |
| Space of càdlàg paths with the J1 topology | `SkorokhodSpace`, `IsJ1Limit` in [Skorokhod.lean](../OrientedLines/Path/Skorokhod.lean) |
| Quenched limit for two or three oriented directions | `ae_quenched_invariance_principle` in [CurrentTheorem.lean](../OrientedLines/Model/CurrentTheorem.lean); [continuous-time Whitt input](../OrientedLines/Model/ContinuousTimeWhitt.lean) |
| Annealed limit | `annealed_invariance_principle` in [CurrentTheorem.lean](../OrientedLines/Model/CurrentTheorem.lean) |
| One oriented direction | `invariance_principle_one` in [OneDirectionTheorem.lean](../OrientedLines/Model/OneDirectionTheorem.lean) |
| All three annealed mean square displacement asymptotics | `annealedMeanSquare_asymptotic` in [CurrentTheorem.lean](../OrientedLines/Model/CurrentTheorem.lean) |

The statement of Theorem 1.1 is unchanged from the 21 December revision. [Lemma 6.1](../paper/main.tex#L4175) is now represented by `martingale_approximation_of_summability` in [GenericCorrectorApproximation.lean](../OrientedLines/Model/GenericCorrectorApproximation.lean). Its path limits use the cited Whitt theorem. The optional mean square displacement conclusion is proved independently by `annealed_meanSquare_of_corrector_approximation`, assuming the common normalised squared error tends to zero and the expected normalised diagonal brackets converge only along the oriented directions, as in the manuscript. At each time, the shifted annealed law is the marginal for the chosen dyadic length. The proof uses the martingale isometry and the exact second moments of the free components. In particular, no convergence of expected cross-covariations is required. The three model-specific mean square displacement asymptotics in Theorem 1.1 remain proved unconditionally.

The status table in the [README](../README.md) records the correspondence with the other manuscript statements. Lean verifies its formal declarations; the correspondence and manuscript prose are not machine-checked. The path space uses the sequential definition of the Skorokhod topology, following Billingsley, *Convergence of Probability Measures*, Theorem 16.1.
