# Superdiffusive invariance principles for the 3D Manhattan walk and the Matheron–de Marsily model

[![Lean verification](https://github.com/tuan-minh-nguyen/RWs-in-randomly-oriented-environments/actions/workflows/verification.yml/badge.svg?branch=main)](https://github.com/tuan-minh-nguyen/RWs-in-randomly-oriented-environments/actions/workflows/verification.yml)

Lean formalisation of Theorem 1.1 of the manuscript
*Superdiffusive invariance principles for the 3D Manhattan walk
and the Matheron–de Marsily model* by
[Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/).

[LaTeX](paper/main.tex) · [PDF](paper/main.pdf)

The verification table follows the manuscript in `paper/main.tex`, updated on 22 December 2026.

## Model

Fix $d_{\rm fix}\in\lbrace1,2,3\rbrace$ and let $e_1,e_2,e_3$ be the standard basis of
$\mathbb R^3$. For $i\le d_{\rm fix}$, every line of $\mathbb Z^3$ in direction
$e_i$ carries an independent Rademacher orientation $\omega(x,i)\in\lbrace-1,1\rbrace$,
constant along that line; for $i\gt d_{\rm fix}$ we set $\omega(x,i)=0$. We write
$\mathbb P$ for the product law of these orientations and $\tau_x$ for the
translations, which preserve it.

For a fixed environment $\omega$, let $X$ be the continuous-time
nearest-neighbour Markov chain on $\mathbb Z^3$, started at the origin, with
generator

```math
(L_\omega f)(x)=\frac12\sum_{i=1}^3\big[(1+\omega(x,i))(f(x+e_i)-f(x))+(1-\omega(x,i))(f(x-e_i)-f(x))\big].
```

The total jump rate is three: at each jump the walker picks one of the three
axes uniformly, follows the orientation of the line through its position along
an oriented axis, and moves either way with equal probability along a free one.
Taking $d_{\rm fix}=1$ gives the three-dimensional Matheron–de Marsily model and
$d_{\rm fix}=3$ the randomly oriented Manhattan walk.

We denote the quenched law and expectation by $P_\omega$ and $E_\omega$, and
write $\mathbf P$ and $\mathbf E$ for the annealed ones.

## Theorem 1.1 — Quenched and annealed invariance principles

Let $B=(B_1,B_2,B_3)$ be standard Brownian motion in $\mathbb R^3$. For each
$d_{\rm fix}\in\lbrace1,2,3\rbrace$, for $\mathbb P$-almost every $\omega$, the following
convergences hold under $P_\omega$ as $T\to\infty$, in the space
$D([0,\infty),\mathbb R^3)$ with the Skorokhod $J_1$ topology:

```math
d_{\rm fix}=1:\quad\left(\frac{X_1(Tt)}{\sqrt{T\log T}},\frac{X_2(Tt)}{\sqrt T},\frac{X_3(Tt)}{\sqrt T}\right)_{t\ge0}\Rightarrow\left(\pi^{-1/2}B_1(t),B_2(t),B_3(t)\right)_{t\ge0},
```

```math
d_{\rm fix}=2:\quad\left(\frac{X_1(Tt)}{\sqrt{T(\log T)^{2/3}}},\frac{X_2(Tt)}{\sqrt{T(\log T)^{2/3}}},\frac{X_3(Tt)}{\sqrt T}\right)_{t\ge0}\Rightarrow\left(\left(\tfrac{3}{2\pi}\right)^{1/3}B_1(t),\left(\tfrac{3}{2\pi}\right)^{1/3}B_2(t),B_3(t)\right)_{t\ge0},
```

```math
d_{\rm fix}=3:\quad\left(\frac{X(Tt)}{\sqrt{T(\log T)^{1/2}}}\right)_{t\ge0}\Rightarrow\left(\left(\tfrac{2}{\pi}\right)^{1/4}B(t)\right)_{t\ge0}.
```

The same convergences hold under the annealed law $\mathbf P$. For the annealed mean square displacement, we have

```math
\mathbf E\lvert X(t)\rvert^2\sim
\begin{cases}
\pi^{-1}t\log t & d_{\rm fix}=1,\\
2\left(\frac{3}{2\pi}\right)^{2/3}t(\log t)^{2/3} & d_{\rm fix}=2,\\
3\sqrt{\frac{2}{\pi}}\,t\sqrt{\log t} & d_{\rm fix}=3.
\end{cases}
```

## Verification

We use Lean 4.33.1 with the dependencies pinned in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

The current [Theorem 1.1](OrientedLines/Model/CurrentTheorem.lean) is formalised
from the cited continuous-time martingale functional central limit theorem
for the two- and three-direction path limits. The full one-direction theorem,
all three annealed mean square displacement asymptotics and the earlier
covariance limits are unconditional.

The active library contains no `sorry`, project-defined axioms or `native_decide`.
The retained [frozen statement](Frozen/InvariancePrinciple.lean) corresponds to
an earlier manuscript revision and has one authorised `by sorry` in a separate,
quarantined target. It is not used by the active library; see [the freeze](docs/FROZEN.md).

For the exact theorem and its correspondence with the manuscript, see
[docs/STATEMENT.md](docs/STATEMENT.md). The [proof graph](docs/PROOF-GRAPH.md)
records textual dependencies in the current manuscript, not verification of the proofs.

### Verification status

**Formalised** denotes a verified Lean proof. **Formalised from cited input** denotes a verified proof conditional on the linked external theorem. **Formalised in part** denotes a remaining correspondence or proof obligation. The correspondence between the manuscript and Lean is an agent review, not a machine check of the manuscript prose.

| Manuscript statement | Lean status |
| --- | --- |
| [Theorem 1.1 · Quenched and annealed invariance principles](paper/main.tex#L121) | **Formalised from cited input** for all three models. [Current theorem](OrientedLines/Model/CurrentTheorem.lean) · [Whitt FCLT](OrientedLines/Model/ContinuousTimeWhitt.lean). The one-direction case and all three mean square displacement asymptotics are unconditional. |
| [Section 2.1 · Doubly stochastic random environments](paper/main.tex#L262) | **Formalised**. [General rates](OrientedLines/Model/DoublyStochastic.lean) · [Hypotheses](OrientedLines/Model/StandingHypotheses.lean) · [Stationarity](OrientedLines/Model/EnvironmentChain.lean) · [Ergodicity](OrientedLines/Model/Ergodicity.lean) · [Dirichlet form](OrientedLines/Model/DirichletForm.lean) |
| [Section 2.2 · Discrete gradients and stream matrices](paper/main.tex#L308) | **Formalised**. [Weighted calculus](OrientedLines/Discrete/Box.lean) · [Anchored stream](OrientedLines/Model/AnchoredStream.lean) · [Divergence form](OrientedLines/Discrete/StreamDivergence.lean) |
| [Section 2.3 · Coarse-grained matrices](paper/main.tex#L431) | **Formalised**. [Minimiser](OrientedLines/Discrete/Energy.lean) · [Coarse-grained matrix](OrientedLines/Discrete/CoarseMatrix.lean) · [Euler equations](OrientedLines/Discrete/Euler.lean) · [Duality](OrientedLines/Discrete/Dual.lean) · [Functional J](OrientedLines/Discrete/JStar.lean) |
| [Proposition 2.1 · Subadditivity](paper/main.tex#L611) | **Formalised**. [Subadditivity](OrientedLines/Discrete/GluingIdentity.lean) · [Partitions](OrientedLines/Discrete/Partition.lean) · [Admissible fields](OrientedLines/Discrete/Gluing.lean) |
| [Lemma 2.2 · Invariance of the inverse flux matrix](paper/main.tex#L658) | **Formalised**. [Stream change](OrientedLines/Discrete/StreamGauge.lean) · [Invariance](OrientedLines/Discrete/CellSymmetry.lean) |
| [Section 2.4 · Application to randomly oriented lattices](paper/main.tex#L675) | **Formalised**. [Cutoff stream](OrientedLines/Model/StreamCoefficients.lean) · [Fourier representation](OrientedLines/Model/MultiplierField.lean) · [Generator](OrientedLines/Model/SymmetricPart.lean) · [Covariation](OrientedLines/Model/FreeCovariation.lean) |
| [Proposition 2.3 · Mean coarse-grained matrix](paper/main.tex#L787) | **Formalised**. [Expected matrix](OrientedLines/Discrete/CellSymmetry.lean) · [Normalization](OrientedLines/Model/CutoffSymmetry.lean) · [Free directions](OrientedLines/Discrete/FreeDirection.lean) · [Trial bound](OrientedLines/Discrete/TrialBound.lean) |
| [Section 3.1 · Fourier estimates and moment bounds](paper/main.tex#L874) | **Formalised**. [Normalized moments](OrientedLines/Model/CutoffMoments.lean) · [Dyadic decomposition](OrientedLines/Model/DyadicStream.lean) · [Fourier energy](OrientedLines/Analysis/FourierEnergy.lean) · [Angular integrals](OrientedLines/Analysis/TrigIntegral.lean) |
| [Proposition 3.1 · Comparison of joint moments](paper/main.tex#L1054) | **Formalised**. [Comparison](OrientedLines/Analysis/BoundedResponseComparison.lean) · [Actual line comparison](OrientedLines/Model/LineJointComparison.lean) · [Direct sums](OrientedLines/Analysis/DirectSumResponse.lean) |
| [Lemma 3.2 · Approximation using finitely many orientations](paper/main.tex#L1357) | **Formalised**. [Restriction estimates](OrientedLines/Model/RestrictionStability.lean) · [Finite orientations](OrientedLines/Model/LineRestriction.lean) |
| [Proposition 3.3 · Concentration of averages over rectangles](paper/main.tex#L1413) | **Formalised**. [Independent weights](OrientedLines/Model/RectangleConcentration.lean) · [Dependent weights](OrientedLines/Model/RectangleReplacement.lean) · [Direct sums](OrientedLines/Model/DirectSumMoments.lean) |
| [Linear forms supported on low frequencies](paper/main.tex#L1502) | **Formalised**. [Fourier profiles](OrientedLines/Model/LineProfiles.lean) · [Concentration](OrientedLines/Model/SpatialProfileConcentration.lean) · [Spatial multiplication](OrientedLines/Model/SpatialMultiplication.lean) |
| [Section 4.1 · Estimates at a fixed cutoff](paper/main.tex#L1574) | **Formalised**. [Boundary projection](OrientedLines/Model/StationaryBoundary.lean) · [Stream bounds](OrientedLines/Model/StreamBoundary.lean) · [Free energy](OrientedLines/Model/FreeEnergy.lean) · [Gauge variance](OrientedLines/Model/GaugeVariance.lean) · [Gauge energy](OrientedLines/Model/GaugeEnergy.lean) |
| [Proposition 4.1 · Contraction of the expected adjoint energy](paper/main.tex#L1813) | **Formalised**. [Contraction](OrientedLines/Discrete/Proposition41.lean) · [Anisotropic Poincaré](OrientedLines/Discrete/AnisotropicPoincare.lean) · [Expected energy](OrientedLines/Discrete/ContractionAssembly.lean) |
| [Proposition 4.2 · Comparison of two cutoffs](paper/main.tex#L2116) | **Formalised**. [Short comparison](OrientedLines/Model/ShortComparison.lean) · [Wide comparison](OrientedLines/Model/WideTheorem.lean) |
| [Lemma 4.3 · Bound for the minimizing potential](paper/main.tex#L2197) | **Formalised**. [Potential bounds](OrientedLines/Model/CutoffPotentialBounds.lean) · [Energy moments](OrientedLines/Discrete/TrialMoments.lean) · [Potential moments](OrientedLines/Discrete/PotentialMoments.lean) |
| [Lemma 4.4 · Comparison of the mean energies](paper/main.tex#L2454) | **Formalised**. [Two-sided comparison](OrientedLines/Model/MeanStep.lean) · [Upper bound](OrientedLines/Model/MeanUpper.lean) |
| [Lemma 4.5 · Moment estimates for the coarse-grained matrices](paper/main.tex#L2518) | **Formalised**. [Matrix moments](OrientedLines/Model/MatrixMoments.lean) · [Trial moments](OrientedLines/Model/DyadicTrialMoments.lean) |
| [Lemma 4.6 · Comparison with the reference matrix](paper/main.tex#L2668) | **Formalised**. [Reference comparison](OrientedLines/Model/WideTheorem.lean) · [Trial assembly](OrientedLines/Model/WideTrialAssembly.lean) |
| [Proposition 4.7 · Asymptotics of the effective diffusivity](paper/main.tex#L2928) | **Formalised**. [Rate one](OrientedLines/Model/RateOne.lean) · [Rate asymptotics](OrientedLines/Model/RateAsymptotic.lean) · [Holomorphic continuation](OrientedLines/Discrete/MeanRateSeries.lean) |
| [Lemma 4.8 · Iteration of the contraction estimate](paper/main.tex#L2964) | **Formalised**. [Short iteration](OrientedLines/Model/ShortIteration.lean) · [Choice of scales](OrientedLines/Model/IterationThreshold.lean) |
| [Lemma 4.9 · Iteration at large symmetric jump rates](paper/main.tex#L3020) | **Formalised**. [Large-rate asymptotics](OrientedLines/Model/LargeIterationSum.lean) · [Iteration](OrientedLines/Model/LargeIteration.lean) |
| [Proposition 5.1 · Maximum estimates for the minimizing potentials](paper/main.tex#L3325) | **Formalised**. [Corrector moments](OrientedLines/Model/CorrectorMoments.lean) |
| [Proposition 5.2 · Local energy identities](paper/main.tex#L3635) | **Formalised**. [Local energy identities](OrientedLines/Model/StationaryLocalBounds.lean) · [Approximation](OrientedLines/Model/StationaryRestriction.lean) |
| [Proposition 5.3 · The original generator and quadratic variation](paper/main.tex#L3779) | **Formalised**. [Drift](OrientedLines/Model/ShiftedDrift.lean) · [Transport moments](OrientedLines/Model/DyadicTransportMoments.lean) · [Approximation](OrientedLines/Model/DyadicTransportRestriction.lean) · [Bracket](OrientedLines/Model/ShiftedBracket.lean) · [Fourth moments](OrientedLines/Model/ShiftedBracketMoments.lean) |
| [Section 6.1 · Additive functionals and martingale approximation](paper/main.tex#L3922) | **Formalised in part** (see Lemma 6.1). [Path reversal](OrientedLines/Model/PathReversal.lean) · [Martingale and bracket](OrientedLines/Model/ShiftedCorrectedWalk.lean) · [Current maximum](OrientedLines/Model/ShiftedCurrentMaximum.lean) · [Additive maximal estimates](OrientedLines/Model/ShiftedAdditiveMaximal.lean) · [Finite-line estimates](OrientedLines/Model/FiniteLineMaximal.lean) · [Low-frequency estimate](OrientedLines/Model/LowFrequencyMaximal.lean) |
| [Lemma 6.1 · Martingale approximation](paper/main.tex#L4175) | **Formalised in part**. [Path limits from Whitt](OrientedLines/Model/GenericCorrectorApproximation.lean) · [Whitt FCLT](OrientedLines/Model/ContinuousTimeWhitt.lean). Revised generic mean square displacement criterion remains. |
| [Lemma 6.2 · Time integrals of the local densities](paper/main.tex#L4319) | **Formalised**. [Occupation estimates](OrientedLines/Model/MixedCutoffSchedule.lean) · [Summability](OrientedLines/Analysis/Summability.lean) |
| [Section 6.2 · Quenched invariance principle with two or three oriented directions](paper/main.tex#L4289) | **Formalised from cited input**. [Quenched limit](OrientedLines/Model/MixedPhysicalLimit.lean) · [Annealed limit](OrientedLines/Model/CurrentTheorem.lean) · [Mean square displacement](OrientedLines/Model/MixedMeanSquare.lean) (unconditional) · [Whitt FCLT](OrientedLines/Model/ContinuousTimeWhitt.lean) |
| [Section 6.3 · Quenched invariance principle with one oriented direction](paper/main.tex#L4477) | **Formalised**. [One-direction theorem](OrientedLines/Model/OneDirectionTheorem.lean) · [Mean square displacement](OrientedLines/Model/MeanSquareDisplacement.lean) |

### External inputs

| Input | Lean status |
| --- | --- |
| Whitt, *Proofs of the martingale FCLT*, Probability Surveys **4** (2007), Theorem 2.1(ii) ([manuscript](paper/main.tex#L4202)) | **Cited input** for the continuous-time form used for two and three oriented directions: [ContinuousTimeWhitt.lean](OrientedLines/Model/ContinuousTimeWhitt.lean). The discrete martingale array FCLT used for one oriented direction is [proved](OrientedLines/Whitt/FunctionalCLT.lean). |
| Freedman, *On tail probabilities for martingales*, Ann. Probab. **3** (1975), 100–118 ([manuscript](paper/main.tex#L3986)) | **Formalised**. [BoundedFreedmanExponential.lean](OrientedLines/Martingale/BoundedFreedmanExponential.lean) |

[Standard Brownian motion](OrientedLines/Model/BrownianExistence.lean) in three dimensions is constructed in Lean.

### Reproducing the checks

With the pinned Lean toolchain installed, we run the following commands from the
repository root.

```bash
lake exe cache get
bash scripts/check_all.sh
```

The default build checks the library. We check the frozen statement separately.
The script accepts finite positive heartbeat budgets but rejects unlimited or unrecognised settings. To prohibit all overrides, run `STRICT_HEARTBEATS=1 bash scripts/check_all.sh`.

The badge reports the [GitHub Actions verification](.github/workflows/verification.yml), which rebuilds the active library from a fresh checkout and runs the same script with the pinned toolchain and Mathlib revision. When enabled, the workflow runs on pushes and pull requests to `main` and can be started manually. The workflow is temporarily disabled while verification performance is being improved; the badge does not establish verification of commits made during this pause.

```text
lake build                              the library, with existing linter warnings
lake build Frozen                       the frozen statement, with its one expected warning
                                        check for placeholders and finite heartbeat limits
scripts/check_frozen_statement.py       the frozen bytes, the one allowed body, and the quarantine
scripts/test_frozen_statement_guard.sh  a control and nine mutations, each of which must be caught
scripts/check_definition_drift.py       the definitions the frozen statement reaches, by hash
scripts/build_proof_graph.py            the proof graph against the manuscript
scripts/check_library_root.py           every module reachable from the library root
                                        an axiom scan over the whole library
```

The axiom scan is the gate against an unnoticed `sorry`: it imports the library
in a fresh process and reports every constant whose closure uses an axiom other
than `propext`, `Classical.choice` and `Quot.sound`.

## Repository layout

| | |
| --- | --- |
| `paper/` | the manuscript, `main.tex` and `main.pdf` |
| `OrientedLines/` | the Lean library: the model, the environment process, the discrete calculus, and the Skorokhod, martingale and Brownian layers |
| `Frozen/` | the frozen statement of Theorem 1.1 and its quarantined provider |
| `docs/` | the current and frozen statements, manuscript proof graph, and source provenance |
| `scripts/` | the guards, and `check_all.sh` to run them all |

Parts of the Skorokhod, martingale and Brownian layers are reused from
[RWs-in-square-ice](https://github.com/tuan-minh-nguyen/RWs-in-square-ice);
[docs/REUSE.md](docs/REUSE.md) records what came from there and what was
rewritten.

## Licence

Apache-2.0; see [LICENSE](LICENSE) and
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
