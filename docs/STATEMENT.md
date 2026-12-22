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
| Earlier covariance conclusion | [MixedCovariance.lean](../OrientedLines/Model/MixedCovariance.lean) and [OneDirectionCovariance.lean](../OrientedLines/Model/OneDirectionCovariance.lean) |

The statement of Theorem 1.1 is unchanged from the 21 December revision. [Lemma 6.1](../paper/main.tex#L4175) is now represented by `martingale_approximation_of_summability` in [GenericCorrectorApproximation.lean](../OrientedLines/Model/GenericCorrectorApproximation.lean). Its path limits use the cited Whitt theorem. The optional mean square displacement conclusion is proved independently by `annealed_meanSquare_of_corrector_approximation`, assuming the common normalised squared error tends to zero and the expected normalised diagonal brackets converge only along the oriented directions, as in the manuscript. At each time, the shifted annealed law is the marginal for the chosen dyadic length. The proof uses the martingale isometry and the exact second moments of the free components. In particular, no convergence of expected cross-covariations is required. The three model-specific mean square displacement asymptotics in Theorem 1.1 remain proved unconditionally.

The status table in the [README](../README.md) records the correspondence with the other manuscript statements. Lean verifies its formal declarations; the correspondence and manuscript prose are not machine-checked. The path space uses the sequential definition of the Skorokhod topology, following Billingsley, *Convergence of Probability Measures*, Theorem 16.1.

## Original frozen statement

The author approved the following declaration on 18 December 2026 for an earlier manuscript revision. The last two conclusions concern square integrability and covariance convergence instead of the current mean square displacement formulation. We retain the exact approved statement in [Frozen/InvariancePrinciple.lean](../Frozen/InvariancePrinciple.lean), with its quarantined, authorised proof placeholder; see [FROZEN.md](FROZEN.md).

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

The original independent statement audit of 17 December 2026 recorded `STATEMENT_VERDICT: PASS`, with no blocking defect. This verdict concerned the earlier statement, not the proof or the current manuscript. The [independent report](https://github.com/tuan-minh-nguyen/RWs-in-randomly-oriented-environments/blob/1b91d07b5cbf529656f930c20557ff51d73304ec/Audit/InvariancePrinciple-audit.md) and [frozen-statement audit](https://github.com/tuan-minh-nguyen/RWs-in-randomly-oriented-environments/blob/1b91d07b5cbf529656f930c20557ff51d73304ec/Audit/statement-audit-2026-12-17.md) remain available in repository history.
