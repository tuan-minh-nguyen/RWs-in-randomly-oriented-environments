# Superdiffusive invariance principles for the three-dimensional Manhattan walk and Matheron–de Marsily model

Lean formalisation of Theorem 1.1 of the manuscript
*Superdiffusive invariance principles for the three-dimensional Manhattan walk
and Matheron–de Marsily model* by
[Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/).

[LaTeX](paper/main.tex) · [PDF](paper/main.pdf)

Manuscript source updated on 21 December 2026 from the author’s revision `main(8).tex`. The verification table follows this source.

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

The **frozen** statement of Theorem 1.1 records the covariance limit in the earlier manuscript. In the current version we state the asymptotics of the annealed mean square displacement. We retain the original declaration in
[`Frozen/InvariancePrinciple.lean`](Frozen/InvariancePrinciple.lean), bound by
[`frozen-manifest.json`](frozen-manifest.json) with state `DRAFT_SORRY`. The
statement and its bytes are unchanged. The declaration for all three regimes
still has the one authorised `by sorry`. The one-direction instance is proved
separately in the library. Nothing in the library may
import it or name its export, so the hole cannot leak into a proof. The
library itself contains no `sorry`, no custom axiom and no `native_decide`:
every one of its constants uses only the three standard axioms of Lean.

For the correspondence with the manuscript see [docs/STATEMENT.md](docs/STATEMENT.md),
for what the freeze binds [docs/FROZEN.md](docs/FROZEN.md), and for the audits
[Audit/](Audit/). The work order comes from the manuscript's own proof
dependency graph, extracted from the source in
[docs/PROOF-GRAPH.md](docs/PROOF-GRAPH.md).

### Verification status

**Formalised** denotes a verified Lean proof; **Formalised in part** denotes a verified part of the result. **Not formalised** means the result itself is not yet proved, even if auxiliary results are verified.

| Manuscript statement | Lean status |
| --- | --- |
| [Theorem 1.1 · Quenched and annealed invariance principles](paper/main.tex#L121) | **Formalised** for one oriented direction. We prove both path limits, covariance convergence and the [mean square displacement asymptotic](OrientedLines/Model/MeanSquareDisplacement.lean). The two- and three-direction cases remain open. [One-direction theorem](OrientedLines/Model/OneDirectionTheorem.lean) · [Statement](Frozen/InvariancePrinciple.lean) · [Statement audit](Audit/statement-audit-2026-12-17.md) |
| [Section 2.1 · Doubly stochastic random environments](paper/main.tex#L241) | **Formalised** for the line environments. We verify the standing hypotheses, stationarity and ergodicity, and prove the general bounded $L^2$ generator, adjoint, Dirichlet form and ellipticity identities. [General rates](OrientedLines/Model/DoublyStochastic.lean) · [Hypotheses](OrientedLines/Model/StandingHypotheses.lean) · [Environment process](OrientedLines/Model/EnvironmentChain.lean) · [Dirichlet form](OrientedLines/Model/DirichletForm.lean) · [Ergodicity](OrientedLines/Model/Ergodicity.lean) · [Adjoint](OrientedLines/Model/AdjointGenerator.lean) · [Mean zero](OrientedLines/Model/WalkMean.lean) |
| [Section 2.2 · Discrete gradients and stream matrices](paper/main.tex#L298) | **Formalised** for the line environments. We prove the weighted discrete calculus and divergence form, with the full anchored stream and stationary cutoff stream. [Full stream](OrientedLines/Model/AnchoredStream.lean) · [StreamCoefficients.lean](OrientedLines/Model/StreamCoefficients.lean) · [Lean](OrientedLines/Discrete/Box.lean) · [Plaquette expansion](OrientedLines/Discrete/DivForm.lean) · [Divergence form](OrientedLines/Discrete/StreamDivergence.lean) |
| [Section 2.3 · Coarse-grained matrices](paper/main.tex#L404) | **Formalised**. We prove the unique minimiser, positive definite coarse-grained matrix, minimizing potentials, Euler equations, adjoint variational identity and duality. [Energy and minimiser](OrientedLines/Discrete/Energy.lean) · [The matrix A(U)](OrientedLines/Discrete/CoarseMatrix.lean) · [Euler equations](OrientedLines/Discrete/Euler.lean) · [The potential of (psi)](OrientedLines/Discrete/Potential.lean) · [Block operator](OrientedLines/Discrete/BlockOperator.lean) · [Duality](OrientedLines/Discrete/Dual.lean) · [The functional J](OrientedLines/Discrete/JStar.lean) |
| [Proposition 2.1 · Subadditivity](paper/main.tex#L561) | **Formalised**. We prove the exact subadditivity identity and admissible gluing on weighted rectangular partitions. [Identity](OrientedLines/Discrete/GluingIdentity.lean) · [Partitions and weights](OrientedLines/Discrete/Partition.lean) · [Gluing the fields](OrientedLines/Discrete/Gluing.lean) |
| [Lemma 2.2 · Invariance of the flux block](paper/main.tex#L600) | **Formalised**. We prove flux-block invariance under antisymmetric perturbations with zero interior divergence on gradients. [Stream change](OrientedLines/Discrete/StreamGauge.lean) · [Interior divergence](OrientedLines/Discrete/CellSymmetry.lean) |
| [Section 2.4 · Application to randomly oriented lattices](paper/main.tex#L617) | **Formalised**. We prove the line law, Fourier representation, cutoff stream, generator identities, and the quenched free-component martingales with their exact predictable covariation. [Free covariation](OrientedLines/Model/FreeCovariation.lean) · [Clock compensation](OrientedLines/Model/ClockCompensator.lean) · [Cutoff stream](OrientedLines/Model/StreamCoefficients.lean) · [Fourier representation](OrientedLines/Model/MultiplierField.lean) · [(envgen)](OrientedLines/Model/SymmetricPart.lean) |
| [Proposition 2.3 · Mean cell matrix for the line environments](paper/main.tex#L715) | **Formalised**. We prove the expected block identity for arbitrary positive Fourier weights, common flux normalization, free-direction identity and gradient-block lower bound. [Cell symmetries](OrientedLines/Discrete/CellSymmetry.lean) · [Cutoff symmetries and normalization](OrientedLines/Model/CutoffSymmetry.lean) · [Free directions](OrientedLines/Discrete/FreeDirection.lean) · [Trial bound](OrientedLines/Discrete/TrialBound.lean) · [(canon)](OrientedLines/Analysis/CanonicalForm.lean) · [(delta)](OrientedLines/Analysis/TraceDefect.lean) |
| [Section 3.1 · Fourier estimates](paper/main.tex#L805) | **Formalised**. Angular integrals, Parseval identity, exact dyadic decomposition, anisotropic variances, bounded independent-variable moments, and both normalized moment estimates, including deterministic restrictions. [Cutoff moments](OrientedLines/Model/CutoffMoments.lean) · [Dyadic decomposition](OrientedLines/Model/DyadicStream.lean) · [Bounded-variable moments](OrientedLines/Analysis/BoundedSeriesMoments.lean) · [Angular integrals](OrientedLines/Analysis/TrigIntegral.lean) · [Lattice Fourier bands](OrientedLines/Analysis/FourierEnergy.lean) · [Actual stream variances](OrientedLines/Model/StreamCoefficients.lean) |
| [Proposition 3.1 · Comparison of joint moments](paper/main.tex#L952) | **Formalised** for square-summable linear streams under (Lb) and covariance cancellation. Both rates, bounded-law Gaussian comparison, direct sums and constant components. [Bounded-law comparison](OrientedLines/Analysis/BoundedResponseComparison.lean) · [Uniform constants](OrientedLines/Analysis/ResponseConstants.lean) · [Direct sums](OrientedLines/Analysis/DirectSumResponse.lean) · [Constant component](OrientedLines/Analysis/ConstantResponse.lean) · [Actual line comparison](OrientedLines/Model/LineJointComparison.lean) |
| [Lemma 3.2 · Approximation using finitely many orientations](paper/main.tex#L1231) | **Formalised**. We prove both restriction bounds for the actual cutoff operator and normalized minimizing fields, and the finite retained-line representation. [Stochastic stability](OrientedLines/Model/RestrictionStability.lean) · [Line restriction](OrientedLines/Model/LineRestriction.lean) · [Cutoff translation](OrientedLines/Analysis/CutoffTranslation.lean) · [Stability](OrientedLines/Discrete/FiniteCellResponse.lean) |
| [Proposition 3.3 · Concentration of averages over rectangles](paper/main.tex#L1281) | **Formalised**. Independent and dependent polynomial weights, real moment orders, direct sums with a constant component, and covariance cancellation on the cells. [Independent weights](OrientedLines/Model/RectangleConcentration.lean) · [Dependent weights](OrientedLines/Model/RectangleReplacement.lean) · [Direct-sum moments](OrientedLines/Model/DirectSumMoments.lean) · [Color classes](OrientedLines/Model/RectangleColors.lean) |
| [Linear forms supported on low frequencies](paper/main.tex#L1362) | **Formalised in part**. We prove the Fourier expansion, covariance cancellation and summation bounds, including the projected correction in Lemma 4.5. The general spatially varying forms remain. [Profiles](OrientedLines/Model/LineProfiles.lean) · [Summation](OrientedLines/Model/ProfileSquare.lean) |
| [Section 4.1 · Boundary estimates and dependence on the Fourier parameter](paper/main.tex#L1419) | **Formalised**. (bdry), (bdry.stream), (free), (gauge), and (gauge2). [Face potential](OrientedLines/Model/StationaryFace.lean) · [Boundary projection](OrientedLines/Model/StationaryBoundary.lean) · [Stream bounds](OrientedLines/Model/StreamBoundary.lean) · [Fourier bands](OrientedLines/Model/StreamBand.lean) · [Dyadic projection](OrientedLines/Model/DyadicProjection.lean) · [Band variances](OrientedLines/Model/StreamBandVariance.lean) · [(free)](OrientedLines/Model/FreeEnergy.lean) · [(bdry)](OrientedLines/Analysis/MinkowskiEnvironment.lean) · [(gauge)](OrientedLines/Model/GaugeVariance.lean) · [(gauge2)](OrientedLines/Model/GaugeEnergy.lean) |
| [Proposition 4.1 · Contraction of the expected adjoint energy](paper/main.tex#L1638) | **Formalised**. [Proposition 4.1](OrientedLines/Discrete/Proposition41.lean) · [Anisotropic Poincaré](OrientedLines/Discrete/AnisotropicPoincare.lean) · [Mean flux and second moment](OrientedLines/Discrete/AdjointMoments.lean) · [Scaled local flux](OrientedLines/Discrete/AdjointLocalScaled.lean) · [Expected contraction](OrientedLines/Discrete/ContractionAssembly.lean). Square-integrable coefficients, both reference matrices and dyadic geometry. |
| [Proposition 4.2 · Comparison of two cutoffs](paper/main.tex#L1930) | **Formalised**. We prove (short) with `M = 198` and (wide) throughout its stated range. [(short)](OrientedLines/Model/ShortComparison.lean) · [(wide)](OrientedLines/Model/WideTheorem.lean) · [Change of normalization](OrientedLines/Model/WideNormalization.lean) |
| [Lemma 4.3 · Bound for the minimizing potential](paper/main.tex#L2010) | **Formalised**. For the actual cutoff stream with the constructed flux normalization, we prove the minimizing-potential estimate in (pot), with the earlier residual and product estimates as auxiliary results. [CutoffSymmetry.lean](OrientedLines/Model/CutoffSymmetry.lean) · [Relaxed minimizer](OrientedLines/Discrete/InteriorRelaxedMinimiser.lean) · [Energy moments](OrientedLines/Discrete/TrialMoments.lean) · [Potential moments](OrientedLines/Discrete/PotentialMoments.lean) · [(pot)](OrientedLines/Model/CutoffPotentialBounds.lean) |
| [Lemma 4.4 · Comparison of the mean energies](paper/main.tex#L2260) | **Formalised** in the regime of Proposition 4.2 (canonical normalization, scale range, `δ_R ≤ 1`). [Two-sided comparison](OrientedLines/Model/MeanStep.lean) · [Upper bound](OrientedLines/Model/MeanUpper.lean) · [Scale estimates](OrientedLines/Analysis/ExplicitMeanScale.lean) |
| [Lemma 4.5 · Moment estimates for the coarse-grained matrices](paper/main.tex#L2319) | **Formalised**. We prove (matmom) for dyadic cutoffs and real moment orders under the canonical normalization and scale assumptions, with length exponent `B = 193`. [Operator norm](OrientedLines/Model/MatrixMoments.lean) · [Polarisation](OrientedLines/Model/MatrixMomentBound.lean) · [Trial estimate](OrientedLines/Model/RectangularTrial.lean) · [Fine and projected energies](OrientedLines/Model/DyadicTrialMoments.lean) |
| [Lemma 4.6 · Comparison with the reference matrix](paper/main.tex#L2466) | **Formalised**. We prove the two-sided operator-norm estimate throughout the stated range. [Lemma 4.6](OrientedLines/Model/WideTheorem.lean) · [Trial pair](OrientedLines/Model/ReferenceTrialPair.lean) · [(wide.oscillation)](OrientedLines/Model/WideOscillation.lean) · [Fine and projected energies](OrientedLines/Model/WideCellEnergy.lean) · [Trial assembly](OrientedLines/Model/WideTrialAssembly.lean) |
| [Proposition 4.7 · Spatial iteration and the original rate](paper/main.tex#L2726) | **Formalised**. We prove both asymptotic constants and the logarithmic decay of the defect at rate one. [Proposition 4.7](OrientedLines/Model/RateOne.lean) · [Real-rate comparison](OrientedLines/Model/RateAsymptotic.lean) · [Holomorphic continuation](OrientedLines/Discrete/MeanRateSeries.lean) · [Quantitative continuation](OrientedLines/Analysis/AnalyticInterval.lean) |
| [Lemma 4.8 · Iteration of the contraction estimate](paper/main.tex#L2763) | **Formalised**. We prove the stopping scale bound, the defect estimate at that scale and the uniform estimate at all intermediate dyadic lengths. [Lemma 4.8](OrientedLines/Model/ShortIteration.lean) · [Induction](OrientedLines/Model/IterationInduction.lean) · [Choice of scales](OrientedLines/Model/IterationThreshold.lean) |
| [Lemma 4.9 · Iteration at large symmetric jump rates](paper/main.tex#L2816) | **Formalised**. We prove both large-rate asymptotic estimates, uniformly on compact intervals of sufficiently large rates. [Lemma 4.9](OrientedLines/Model/LargeIterationSum.lean) · [Initial scale](OrientedLines/Model/IterationInitial.lean) · [Successive scales](OrientedLines/Model/LargeIteration.lean) |
| [Proposition 5.1 · Maximum estimates for the minimizing potentials](paper/main.tex#L3145) | **Formalised**. Both moment estimates for the actual minimizing potentials. [Lean](OrientedLines/Model/CorrectorMoments.lean) |
| [Proposition 5.2 · Local energy identities](paper/main.tex#L3407) | **Formalised**. Both stationary decompositions, exact means, second moments, and finite-line conditional approximation. [Bounds](OrientedLines/Model/StationaryLocalBounds.lean) · [Approximation](OrientedLines/Model/StationaryRestriction.lean) |
| [Proposition 5.3 · The original generator and quadratic variation](paper/main.tex#L3529) | **Formalised**. Corrected generator, transport moments, conditional approximation and quadratic variation. [Drift](OrientedLines/Model/ShiftedDrift.lean) · [Transport moments](OrientedLines/Model/DyadicTransportMoments.lean) · [Approximation](OrientedLines/Model/DyadicTransportRestriction.lean) · [Bracket](OrientedLines/Model/ShiftedBracket.lean) · [Fourth moments](OrientedLines/Model/ShiftedBracketMoments.lean) |
| [Section 6.1 · Additive functionals of the environment process](paper/main.tex#L3662) | **Formalised in part**. We prove the joint finite-horizon reversal law (including holding times), square-integrable current and corrected-walk martingales and their exact predictable quadratic variations, including the shift, the continuous-time estimates (curmax), (curtail) and (maxadd) including the independent uniform shift, and the two-sided Freedman inequality for the original quenched marked walk. The finite-line maximal inequality (finav) is proved for the actual shifted continuous-time walk. For (v8), the low-frequency resolvent and its gradients are identified with Fourier multiplier fields and their moment bounds; the quantitative Fourier integrals and maximal estimate remain open. [Completed path law](OrientedLines/Model/CompletedPathLaw.lean) · [Clock reversal](OrientedLines/Model/ClockReversal.lean) · [Path reversal](OrientedLines/Model/PathReversal.lean) · [Predictable quadratic variations](OrientedLines/Model/StationaryRewardBracket.lean) · [Forward maximum](OrientedLines/Model/RewardMaximal.lean) · [Corrected walk](OrientedLines/Model/CorrectedWalkReward.lean) · [Jump compensation](OrientedLines/Model/WalkRewardMartingale.lean) · [Forward-backward](OrientedLines/Model/CurrentForwardBackward.lean) · [Resolvent](OrientedLines/Model/LaplacianL2.lean) · [Freedman](OrientedLines/Martingale/BoundedFreedmanExponential.lean) · [Running maximum](OrientedLines/Martingale/BoundedFreedmanRunningMaximum.lean) · [(maxadd)](OrientedLines/Model/AdditiveMaximal.lean) · [Continuous-time Freedman](OrientedLines/Model/CappedRewardMaximum.lean) · [(curtail)](OrientedLines/Model/CurrentExponentialMaximum.lean) · [Shifted (curtail)](OrientedLines/Model/ShiftedCurrentMaximum.lean) · [Shifted (curmax)](OrientedLines/Model/ShiftedRewardL2.lean) · [Shifted (maxadd)](OrientedLines/Model/ShiftedAdditiveMaximal.lean) · [Shifted (mart), (martbr)](OrientedLines/Model/ShiftedCorrectedWalk.lean) · [(finav), covariance](OrientedLines/Model/FiniteLineCovariance.lean) · [Symmetric resolvent series](OrientedLines/Model/ShiftedSymmetricTransition.lean) · [Logarithmic sum](OrientedLines/Model/FiniteLineResolventSum.lean) · [Transverse mass](OrientedLines/Model/SymmetricTransverseMass.lean) · [Centered (finav)](OrientedLines/Model/FiniteLineResolvent.lean) · [Shift-only resolvent](OrientedLines/Model/ShiftOnlyResolvent.lean) · [(finav)](OrientedLines/Model/FiniteLineMaximal.lean) · [Low-frequency resolvent](OrientedLines/Model/LowFrequencyResolvent.lean) |
| [Lemma 6.1 · Martingale approximation](paper/main.tex#L3915) | **Formalised in part**. We prove functional martingale limit and approximation results; the revised full quenched and annealed statement remains to be assembled. [Functional CLT](OrientedLines/Whitt/FunctionalCLT.lean) · [Skorokhod approximation](OrientedLines/Path/SkorokhodApproximation.lean) |
| [Lemma 6.2 · Occupation estimates](paper/main.tex#L4034) | **Not formalised**. We prove the summability estimates. The occupation estimates remain. [Summability](OrientedLines/Analysis/Summability.lean) |
| [Section 6.3 · One oriented direction](paper/main.tex#L4172) | **Formalised**. We prove the full one-direction quenched and annealed functional limits and covariance limit at all real time scales. [Lean theorem](OrientedLines/Model/OneDirectionTheorem.lean) |


### One oriented direction: proof stages

[`invariance_principle_one`](OrientedLines/Model/OneDirectionTheorem.lean)
proves the quenched and annealed limits in the half-line Skorokhod $J_1$
space with the manuscript's normalisation, for all real $T$ tending to infinity.
It also proves square integrability and the annealed covariance limit at time
one. In [MeanSquareDisplacement.lean](OrientedLines/Model/MeanSquareDisplacement.lean)
we prove $\mathbf E\lvert X(t)\rvert^2=\pi^{-1}t\log t+O(t)$ and the asymptotic
equivalence in Theorem 1.1.

1. **Fourier estimates.** The cut-off Poisson identity and all three estimates
   in (onevar) are proved, including the gradient energy
   $(2/\pi)\log R+O(1)$. The exact second-moment formula yields
   $\mathbf E X_1(t)^2=(t/\pi)\log t+O(t)$; the free block is $tI_2$
   and the mixed annealed entries are zero.
   [Fourier estimates](OrientedLines/Model/OneDirectionMoments.lean) ·
   [Axial second moment](OrientedLines/Model/AxialSpectralMoment.lean) ·
   [Covariance](OrientedLines/Model/OneDirectionCovariance.lean)
2. **Corrected jump chain.** The original quenched jump chain has an exact
   martingale decomposition. Its actual predictable covariance includes the
   squared discrete drift correction. Heat estimates give concentration of
   the axial and mixed sums without truncating the independent orientations.
   [Decomposition](OrientedLines/Model/OneDirectionSkeletonMartingale.lean) ·
   [Predictable covariance](OrientedLines/Model/OneDirectionVectorQV.lean)
3. **Uniform error bounds.** Along the chosen cutoffs, stationarity at jump
   times removes the corrector increment. A positive transverse heat
   majorant and eighth moments of translated blocks remove the accumulated
   low-frequency drift, uniformly on compact intervals.
   [Corrector removal](OrientedLines/Model/OneDirectionCorrectorMax.lean) ·
   [Low-frequency removal](OrientedLines/Model/OneDirectionResidualMax.lean)
4. **Joint limit and physical time.** The fourth moments imply conditional
   Lindeberg. Joint finite-dimensional convergence and tightness give the
   Brownian limit of the interpolated martingales. The original jump clock
   gives uniform approximation in probability, and the resulting Skorokhod
   limit passes from dyadic times to all real time scales by Brownian
   rescaling. Integration against the environment law gives the annealed
   limit.
   [Joint half-line limit](OrientedLines/Model/OneDirectionHalfLinePolygon.lean) ·
   [Clock approximation](OrientedLines/Model/OneDirectionClockCoupling.lean) ·
   [All time scales](OrientedLines/Model/OneDirectionPhysicalLimit.lean)

For two and three oriented directions, we prove the expected block identity of Proposition 2.3 and Lemmas 4.3–4.5 for the cutoff stream. In Proposition 4.2 we prove the short comparison with the effective coefficient and the defect defined by the expected matrix on each [dyadic cube](OrientedLines/Model/DyadicDefect.lean). We also prove the reference comparison of Lemma 4.6 and the wide comparison in full.

### External inputs

We list the martingale estimates proved in the library and the corresponding citations in the manuscript.

| Input | Reference | Form proved in Lean |
| --- | --- | --- |
| Martingale functional central limit theorem | Whitt, *Proofs of the martingale FCLT*, Probab. Surv. **4** (2007), Theorem 2.1(ii); cited at [main.tex#L236](paper/main.tex#L236) and [#L3937](paper/main.tex#L3937) | For a triangular array of martingale differences with the pointwise variance condition and the Lindeberg condition, the linear interpolations converge in distribution to a Brownian motion; the joint limit follows by the Cramér–Wold step. [Scalar FCLT](OrientedLines/Whitt/FunctionalCLT.lean) · [Joint limit](OrientedLines/Whitt/Joint.lean) · [Tightness](OrientedLines/Whitt/ContinuousTightness.lean) |
| Freedman's inequality | Freedman, cited at [main.tex#L3727](paper/main.tex#L3727) | For a martingale from zero with increments at most $b$ and a predictable nondecreasing dominator $V$ of its conditional variances, $P(\lvert M_n\rvert\ge t, V_n\le v)\le2\exp(-t^2/(2(v+bt/3)))$. [Lean](OrientedLines/Martingale/BoundedFreedmanExponential.lean) |

Standard Brownian motion in $\mathbb R^3$ is also **constructed** in Lean rather
than assumed, so the frozen statement is not vacuous: see
[`nonempty_standardBrownianModel`](OrientedLines/Model/BrownianExistence.lean)
and the Kolmogorov extension and continuity arguments in
[OrientedLines/Brownian/](OrientedLines/Brownian/).

### Reproducing the checks

With the pinned Lean toolchain installed, we run the following commands from the
repository root.

```bash
lake exe cache get
lake build
bash scripts/check_all.sh
```

The default build checks the library. We check the frozen statement separately.
The combined script currently stops at the check for local `maxHeartbeats`
settings in earlier proofs. We run the remaining checks separately.

```text
lake build                              the library, with existing linter warnings
lake build Frozen                       the frozen statement, with its one expected warning
                                        check for placeholders and local heartbeat limits
scripts/check_frozen_statement.py       the frozen bytes, the one allowed body, and the quarantine
scripts/test_frozen_statement_guard.sh  ten mutations of the frozen file, each of which must be caught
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
| `Audit/` | the independent audits of the statement |
| `docs/` | the statement and its correspondence, the plan, the proof graph, the freeze, the reuse record and the build baseline |
| `scripts/` | the guards, and `check_all.sh` to run them all |

Parts of the Skorokhod, martingale and Brownian layers are reused from
[RWs-in-square-ice](https://github.com/tuan-minh-nguyen/RWs-in-square-ice);
[docs/REUSE.md](docs/REUSE.md) records what came from there and what was
rewritten.

## Licence

Apache-2.0; see [LICENSE](LICENSE) and
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
