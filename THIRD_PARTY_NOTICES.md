# Third-party licences and attribution

We collect the original notices and licence texts for the adaptations under
`SquareIce/` below. For the Bethe vectors we retain the
[separate Apache 2.0 licence](BetheAnsatz/LICENSE) with the adapted sources.
See the [six-vertex guide](SixVertex/README.md) for the original repositories.
The root project licence remains [`../LICENSE`](../LICENSE).

The consolidated texts include both distinct Apache licence footers and the
additional Atlas opening ML-use restriction. For each adaptation we record
the upstream repository and revision, source files, local modules, scope of
the adaptation, copyright, licence and original toolchain. We check the
sources with this project's pinned Lean and Mathlib versions.

The sources include Atlas, TauCeti, Lattice-Probability, MarkovProcess,
PottsDiscontinuity and FejerProject. We distinguish the adapted proofs
from the sources consulted for comparison.

## Additional native-source families represented in this directory

The module headers also document project-local re-elaborations or adaptations
associated with `scottnarmstrong/MarkovProcess` commit
`666cda029098a1106914fc9fa7abd1727573284a`; `facebookresearch/atlas-lean`
commit `640a566a380c30f7eaa05a9349e635d32ca710bf`;
`scottnarmstrong/elboim-sly` commit
`3191c5f9c55c0662ee0bc92b8c79ff27f22f7d46`; `roos-j/lean-spherical`
commit `f0dde64dcef87118c1d1dc9253e039da8f3f0482`;
`nitromannitol/Centrally-Excited-Random-Walk` commit
`20b9f57dff29d5f1194ab02ea3f6da3a663b6988`; `PottsContinuity-lean` commit
`f458b1980a1a41ef5d7febc670fd16bdaadb48bf`; and
`nitromannitol/critical-long-range-conductance` commit
`1b03d9726a19c6e6c7bdb09891aecf6858083dee`. Those headers use Apache-2.0
attribution and specifically distinguish native re-elaboration from copied
source/imported compilable source. They must be preserved and assessed on
those exact source scopes, not treated as blanket imported-model hypotheses.
Earlier `SuperdiffusionCLT`, `CoarseGraining` and `openai/math` sources remain
documented in the [source record](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/blob/d42de99b7d9b7a818c4437dadd746578165faafb/results/formalization/UPSTREAM.md).
No source code from those first two projects was imported. The
Carleson and PicksTheorem vendored libraries retain their own separate licence
files outside `SquareIce/`.

## Martingale limit theorems and Brownian motion

All local paths in the tables are relative to `SquareIce/Probability/Whitt/`.
We adapted the indicated proofs and checked them under Lean 4.33.1 and
[Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474).
We compile the Lean sources locally without importing upstream compiled modules.

### Scalar martingale central limit theorem

[Rémy Degenne, Yagouti2026Response](https://github.com/RemyDegenne/Yagouti2026Response/tree/f2dc9ff7e3f13296be80e8cbf9edfef608fe9189),
commit `f2dc9ff7e3f13296be80e8cbf9edfef608fe9189`,
[Lean 4.36.0-rc2](https://github.com/RemyDegenne/Yagouti2026Response/blob/f2dc9ff7e3f13296be80e8cbf9edfef608fe9189/lean-toolchain).
Copyright (c) 2026 Rémy Degenne. All rights reserved.
The [Apache License 2.0](https://github.com/RemyDegenne/Yagouti2026Response/blob/f2dc9ff7e3f13296be80e8cbf9edfef608fe9189/LICENSE)
is reproduced verbatim below in `LICENSE-FEJER_PROJECT` and `LICENSE-POTTS_DISCONTINUITY`.

| Local file | Upstream source | Scope |
| --- | --- | --- |
| `Scalar/MartingaleCLTIngredients.lean` | [MartingaleCLTIngredients.lean, lines 39–503](https://github.com/RemyDegenne/Yagouti2026Response/blob/f2dc9ff7e3f13296be80e8cbf9edfef608fe9189/AlphaRAR/ForLMLExplore/Probability/Martingale/MartingaleCLTIngredients.lean#L39-L503) | Taylor estimates for characteristic functions, conditional expectation bounds and convergence in probability. |
| `Scalar/MartingaleCLT.lean` | [MartingaleCLT.lean, selected proofs through `mart_clt`](https://github.com/RemyDegenne/Yagouti2026Response/blob/f2dc9ff7e3f13296be80e8cbf9edfef608fe9189/AlphaRAR/ForLMLExplore/Probability/Martingale/MartingaleCLT.lean#L72-L1235) | Martingale difference arrays, truncation at a predictable variance bound and the scalar central limit theorem under the conditional Lindeberg condition. |

### Tightness, interpolation and Brownian motion

[Meta, facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean/tree/5faf17acdf1a0302c05c508b386ff2b86804bebd),
commit `5faf17acdf1a0302c05c508b386ff2b86804bebd`,
[Lean 4.36.0](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/lean-toolchain).
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
The [licence](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/LICENSE),
including the opening notice on machine learning and the Apache License 2.0,
is reproduced verbatim below in `LICENSE-ATLAS`. See also the
[upstream attribution notices](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/NOTICE).

| Local file | Upstream source | Scope |
| --- | --- | --- |
| `Brownian/KolmogorovExtension.lean` | [KolmogorovExtension.lean](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/Probability/KolmogorovExtension.lean#L38-L325) | Daniell–Kolmogorov extension of projective families on products of Polish spaces. |
| `Brownian/KolmogorovContinuity.lean` | [KolmogorovContinuity.lean](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/Probability/KolmogorovContinuity.lean#L90-L933) | Dyadic approximation, chaining and the almost sure Hölder estimate on dyadic times. |
| `Brownian/ContinuousModification.lean` | [KolmogorovContinuousModification.lean](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/Probability/KolmogorovContinuousModification.lean#L37-L491) | Construction of a continuous modification on the nonnegative half-line with measurable evaluations. |
| `Brownian/Existence.lean` | [BrownianQuadraticVariation.lean](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/Probability/BrownianQuadraticVariation.lean#L76-L108), [OrnsteinUhlenbeck.lean](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/Probability/OrnsteinUhlenbeck.lean#L273-L278), [BrownianMotionExistence.lean](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/Probability/BrownianMotionExistence.lean#L63-L126) | Fourth Gaussian moment, Brownian finite-dimensional laws on path space and existence of a real Brownian motion. |
| `Aldous.lean` | MartingaleTightness.lean [362–366](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/Probability/Martingale/MartingaleTightness.lean#L362-L366), [416–423](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/Probability/Martingale/MartingaleTightness.lean#L416-L423), [938–1081](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/Probability/Martingale/MartingaleTightness.lean#L938-L1081) | Aldous’s condition from convergence of the predictable quadratic variation, for arbitrary deterministic row lengths tending to infinity. |
| `ContinuousTightness.lean` | [ContinuousTightness.lean](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/Probability/ContinuousTightness.lean#L68-L363) | Compactness and tightness from the modulus of continuity for real paths starting at zero. |
| `Polygon.lean` | [Donsker.lean](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/Probability/Donsker.lean#L55-L140), [MartingaleTightness.lean](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/Probability/Martingale/MartingaleTightness.lean#L113-L711) | Interpolation weights, oscillation times and tightness of the polygonal paths for variable row lengths. |
| `ContinuousLimit.lean` | [ContinuousPathConvergence.lean](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/Probability/ContinuousPathConvergence.lean#L43-L180) | Identification of subsequential limits by finite evaluations, extended to compact metric time sets and complete separable metric state spaces. |
| `FunctionalCLT.lean` | [MartingaleTightness.lean](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/Probability/Martingale/MartingaleTightness.lean#L1195-L1222) | Estimate of the interpolation error at a finite family of times. |

We prove the Cramér–Wold criterion in `Joint.lean`, joint convergence of the
partial sums in `PartialSums.lean` and control of the largest increment under
the conditional Lindeberg condition in `Scalar/SmallSteps.lean`. The earlier
Atlas source for `Lenglart.lean` is recorded separately below.

# Prior source-specific notices


The Poisson-series portion of `Probability/PoissonClock.lean` was adapted by a
swarm member from `LatticeProb/Prob/PoissonClock.lean` in
<https://github.com/nitromannitol/Lattice-Probability>, commit
`0b6994229ccf31047ae7b654ecbec59496594700`, Apache License 2.0, Copyright 2026
Ahmed Bou-Rabee. The upstream file identifies additional earlier provenance in
`manhattan-formalization`. See the source header and the full licence texts below..

`Analysis/Resolvent/DissipativeSkewOperator.lean` and `Analysis/Resolvent/OperatorSemigroup.lean`
are separately reviewed, namespace-adapted ports of the corresponding
`LatticeProb/Analysis/` modules from the same repository and commit. Their
headers record the changes. `Analysis/Resolvent/OperatorBounds.lean` adds a bundled
contraction-generator interface, inverse bounds and the resolvent identity.
The upstream licence and NOTICE-Lattice-Probability are retained verbatim below; build/test
evidence and paper normalization are in [Dissipative operators](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/blob/d42de99b7d9b7a818c4437dadd746578165faafb/results/formalization/DISSIPATIVE_SKEW.md)
and [Operator semigroups](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/blob/d42de99b7d9b7a818c4437dadd746578165faafb/results/formalization/OPERATOR_SEMIGROUP.md).

Those adaptations rename the Poisson API and specialize it to explicit real
power series. The Euclidean lattice/path interface and clock-mixture estimate
are new work for this project. No compiled upstream artifacts are included.


# Additional Wave 77 source-level adaptations

`Probability/ScaledSquareIceFiniteLargeJumps.lean` adapts the finite-large-left-
jump proof from `BrownianMotion/StochasticIntegral/Cadlag.lean` in
<https://github.com/RemyDegenne/brownian-motion>, immutable commit
`8fd8dc52830cdd07cf9cc8eadd533e284425fa6f`, source SHA-256
`7921daf6818fa7506ef0a9eddd7af3eca90a448796ba768e0a5f955b79efb653`.
Copyright 2025 Rémy Degenne, Apache License 2.0. The proof was independently
re-elaborated for the project's distinct `CadlagInterval` witnesses on Lean
4.33.1. Only this argument was ported; unrelated brownian-motion files with
unfinished proofs were not imported or relied upon.

`Probability/NormalizedContinuousRealObservationMaximal.lean` natively
re-elaborates discrete maximal-L2 mechanisms from TauCeti PR35836 at immutable
head `66e2293210855c0689c971f78fe4637a9a34eca3`, particularly
`Probability/Martingale/MaximalInequality/L2.lean` (source SHA-256
`4aed13592f15dc88e34fe7ed6a1630f45645c4ca188bff8eddb3fdc9fed9724a`),
`ContinuousL2.lean` and the norm-submartingale helpers. Copyright 2026 The Tau
Ceti contributors, Apache License 2.0. The public PR was recorded closed and
unmerged; these are source-level ports, not a claim about its base branch or
upstream proofs of square-ice theorems. All square-ice filtrations, moment
estimates and path/right-continuity evidential steps are native root arguments.
No foreign compiled artifacts or toolchain dependencies were added.

# Additional Wave 78 source-level adaptation

The arrival-time arguments in `Probability/Martingale/CorrectedArrivalJumpDictionary.lean`
were developed after consulting `LevyStochCalc/Poisson/JumpTimes.lean` from
<https://github.com/cgarryZA/LevyStochCalc>, immutable commit
`59d2f3a8da3b6bb807e595b26721177099622dc3`, source SHA-256
`9d24dfeaafaa38933c5271462af30abcfeb5c6588bbdc888a0e1ed39c9087466`.
Copyright Christian Garry, Apache License 2.0, upstream toolchain 4.32.0.
No upstream compiled artifact,
stopping conclusion or spatial-future independence theorem was imported.

The same repository's cadlag-jump, finite-jump-sum and modified-martingale
bodies, and `chenle02/LeanLevy/Processes/Cadlag.lean` at commit
`7e73fd9b23ad52956ec2756a815889a783131ce4` (MIT, LeanLevy Contributors,
Lean 4.32.0), were inspection-only for this wave. No code was copied from the
MIT file and no uniform-limit or filtration-right-continuity premise was
inferred from it. The seven other new modules and the late corrected-
right-continuity artifact use the native root and pinned Mathlib arguments
described in their source comments.

# Wave 79 inspection boundaries (no new adapted text)

The new accepted native modules cite no imported foreign code. The coordinator
read `Atlas` `MathlibExt/Probability/Martingale/FunctionalCLT.lean` at
`686c8b885d3a9b48fd60a85e14ed4d1e22a9cc5e` (Meta, Apache-2.0 with its additional
initial restriction retained in the review tree) and TauCeti's continuous-volume
`Analysis/Fourier/MihlinHormander.lean` and `Analysis/Distribution/Sobolev.lean`
at `99132078e53b2537807e50bd1835ab67c46ed3e4` (The Tau Ceti contributors,
Apache-2.0). Their source bodies and toolchains remain separate. No Atlas/TauCeti
declaration was integrated to prove the missing J1 Borel identification, discrete
Mikhlin multiplier or augmented transference theorem, and no foreign artifact
was used. Exact hashes and native/inspection distinctions are in
the [source comparison](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/blob/d42de99b7d9b7a818c4437dadd746578165faafb/results/formalization/QIP_PUBLIC_SOURCES.md).

# Wave 82 discrete-Lenglart source-level adaptation

`Probability/Whitt/Lenglart.lean` adapts the [stopped-increment estimate and
its supporting lemmas](https://github.com/facebookresearch/atlas-lean/blob/47c3de095f794cbbc4a749c1cacedb091bee7fe2/MathlibExt/Probability/Martingale/MartingaleTightness.lean#L717-L931)
from `facebookresearch/atlas-lean`, commit
`47c3de095f794cbbc4a749c1cacedb091bee7fe2`,
[Lean 4.36.0](https://github.com/facebookresearch/atlas-lean/blob/47c3de095f794cbbc4a749c1cacedb091bee7fe2/lean-toolchain).
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
The [upstream licence](https://github.com/facebookresearch/atlas-lean/blob/47c3de095f794cbbc4a749c1cacedb091bee7fe2/LICENSE)
is reproduced verbatim below in `LICENSE-ATLAS`, including the opening notice
on machine learning. We adapted the conditional expectation identity, the
isometry for predictable indicators, the truncation argument and the discrete
Lenglart inequality for two ordered bounded stopping times. We checked these
proofs with Lean 4.33.1 and the project’s pinned Mathlib.

# Further Wave 82 source-level adaptations

`SixVertex/Winding/WindingDictionary.lean` carefully reuses the row-count, base-row
restriction and restricted partition definitions from
`PottsDiscontinuity/SixVertex/Defs.lean` in
<https://github.com/zijie123123/PottsDiscontinuity-lean>, immutable commit
`435fb57856860eda7a65c8fec9e5fb29eff2b46b`, upstream Lean 4.35.0-rc3,
Apache 2.0. `THIRD_PARTY_NOTICES.md` is the verbatim upstream licence.
The source all-NeZero configuration/ice/winding equivalence and cardinality
proofs are re-elaborated natively; no external transfer, trace or conditional
sign theorem is used. Vertical half-filling is kept distinct from the native
balanced constraint. The complete source-level adaptation record is the m8
package under the private `smwvqqtfn` review tree.

`Analysis/FejerCircle.lean` is a byte-for-byte native source co-elaboration of
`FejerProject/Fejer.lean` from <https://github.com/Cimino10/FejerProject>,
immutable commit `339e782c23aa9e831d11036d601e945fed5e18f8`, upstream Lean
4.34.0-rc2. Copyright (c) 2026 Nicholas Cimino. All rights reserved; it is
carried in the source header, with the verbatim Apache 2.0 licence in
`THIRD_PARTY_NOTICES.md`. No source bytes or foreign compiled artifacts are
imported. This file is built natively under root Lean 4.33.1 and Mathlib.
`Analysis/RegularFejerRawApproximation.lean` supplies the square-ice periodic
kernel/tail application and keeps the smoothness and dimension restrictions
explicit.

# Wave 83 dyadic-stopping source-level adaptation

`Probability/CorrectedNaturalDyadicCeiling.lean` adapts the finite-NNReal dyadic
ceiling/floor arithmetic, grid-step bounds, antitonicity, convergence and
stopping-time preservation from `MarkovProcess/Path/StoppingTimeDyadicCeiling.lean`
in <https://github.com/scottnarmstrong/MarkovProcess>, immutable commit
`2486404169c10c774164626503aba4ed7c1f0da5`, upstream Lean 4.35.0 and Apache
2.0. Copyright (c) 2026 Scott Armstrong. All rights reserved, retained in the
source header and `THIRD_PARTY_NOTICES.md`. The source syntax/namespace was
adapted to the root Lean 4.33.1 environment; the finite WithTop conversion,
common T+1 bound and actual corrected-natural constructor are new here.
No foreign compiled artifact or restart/class-DL/tightness conclusion is used.

# Wave 84 bounded-stopping source-level adaptations

`Probability/CorrectedNaturalArbitraryStoppedFourth.lean` adapts the private
from-above stopped-value convergence lemma of
`TauCeti/Probability/Process/StoppingApproximation.lean`, public PR32193 at
`94ac3a4f16f080d638dee2403b3e347e22939c61`, Lean 4.36.0-rc2 and Apache 2.0,
specialized to `ℝ≥0`. Its actual càdlàg, moment, UI and arbitrary-bounded-time
instantiations are new native SquareIce code.

The independently reviewed late file
`Probability/ContinuousCorrectedNaturalArbitraryOptionalSampling.lean`
re-elaborates the conditional-expectation UI, capped right-grid stopping,
set-integral optional sampling and ordered tower arguments of
`TauCeti/Probability/Martingale/ContinuousStopping.lean`, public PR36784 at
`85cb88f567651e41d29f2ac3100d1b3d7ed92b58`, Lean 4.36.0-rc2 and Apache 2.0.
The countable-fibre strong-progressivity construction and literal corrected
natural-path applications are new here. Its deterministic-pair client in
`Probability/ArbitraryOptionalSamplingClient.lean` is kept explicitly.

The PR metadata records closed and unmerged status under those titles; the
public PR refs were nevertheless resolved to the exact commit objects above.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved, retained in
the module headers. The full Apache 2.0 licence is retained at `THIRD_PARTY_NOTICES.md`.
No foreign `.olean`, unverified PR claim, or dependency replacement is used.
The optional results remain bounded; neither class DL nor a normalized bracket
is inherited.


# Wave 95 weighted-fold source-level adaptation

`Analysis/CellJoinedReflectedFold.lean` adapts the two-dimensional reflection,
fibre-cardinality and nonnegative folded-sum mechanisms from
`PercolationClusterHomogenization/Proofs/Cluster/SobolevFold.lean` in
<https://github.com/nitromannitol/Percolation-Cluster-Homogenization>, immutable
revision `14d0d209af3261da9a24da0e3f41426c69237885`, Apache License 2.0,
upstream toolchain Lean 4.32.0. The complete relevant source and licence were
re-read at that revision. The weighted SquareIce rectangle, its endpoint
half-weights, coordinate/vertex weight comparison and the resulting factor
$36=9\cdot4$ are native re-elaborations under Lean 4.33.1 and the pinned
Mathlib, not foreign compiled artifacts or an imported general Sobolev/Moser
theorem. The abandoned weighted-energy extension is not included in this
source family or advertised as proved.

## google-deepmind/formal-papers — finite-coordinate clopen

- Repository: <https://github.com/google-deepmind/formal-papers>.
- Exact upstream commit: `91adefe6461210c45db016e24d90cbff62062886`.
- Source: `PaperLib/Probability/StatisticalMechanics/GibbsExistence.lean`,
  lines 73–81, declaration
  `ProbabilityTheory.isClopen_finset_pi_of_discrete`.
- Adapted into `Probability/Estimates/ExternalFiniteCoordinateClopen.lean` with the
  declaration statement and proof verbatim; only the standalone namespace,
  section and reduced current-Mathlib import were reconstructed.
  `ExternalFiniteCoordinateClopenClient.lean` is a new local weak-limit
  client, not an upstream theorem.
- Upstream toolchain: Lean 4.36.0, Mathlib
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The adaptation was compiled
  under this project's Lean 4.33.1 and pinned Mathlib; no upstream OLEans
  or `PaperLib` declarations were imported, so no upstream private-axiom or
  `megatheorem` dependency enters this fragment.
- License: Apache-2.0; the full upstream license text (SHA-256
  `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`)
  is preserved by the consolidated Apache-license records in this file. The
  original source fragment contains no separate copyright notice, and the
  upstream repository has no top-level NOTICE file. The upstream license
  was independently compared byte-for-byte against `git show HEAD:LICENSE`.

# Licence texts consolidated

## LICENSE-APACHE

The former separate file is recorded below without changing its licence text.

```text
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```

## LICENSE-ATLAS

The former separate file is recorded below without changing its licence text.

```text
Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```

## LICENSE-FEJER_PROJECT

The former separate file is recorded below without changing its licence text.

```text
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```

## LICENSE-MARKOVPROCESS

The former separate file is recorded below without changing its licence text.

```text
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 Scott Armstrong

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```

## LICENSE-POTTS_DISCONTINUITY

The former separate file is recorded below without changing its licence text.

```text
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```

## LICENSE-TA_CETI

The former separate file is recorded below without changing its licence text.

```text
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```

## NOTICE-Lattice-Probability

The former separate file is recorded below without changing its licence text.

```text
Lattice-Probability
Copyright 2026 Ahmed Bou-Rabee

This product includes software developed at Anthropic, PBC.

The following files are adapted from
https://github.com/anthropics/formal-math, percolation subdirectory,
commit 795efb86, Copyright 2026 Anthropic, PBC, and are used under the
Apache License, Version 2.0 (see LICENSE):

  LatticeProb/Prob/Harris.lean
      adapted from percolation/Percolation/Literature/HarrisInequality.lean

  LatticeProb/Prob/ZeroOne.lean
      adapted from percolation/Percolation/Literature/ZeroOneLaw.lean
      (the abstract and product sections only)

  LatticeProb/Prob/HarrisVariants.lean
      adapted from percolation/Percolation/Literature/LocallyMonotoneFKG.lean
      (the product section only)

The changes made to those files are: the namespace was changed from
`Percolation.Literature` to `LatticeProb`, the percolation-specific sections and
their imports were removed, and the module documentation was rewritten to
describe the general statements alone.  The mathematical statements and their
proofs are unchanged.

The files under LatticeProb/Lattice/Planar/ are adapted from
https://github.com/nitromannitol/rotor-23,
commit 703754d6dd0c4ae190d08b89f4507bd14b847d4e, copyright 2026
Ahmed Bou-Rabee and Yuval Peres, under the Apache License, Version 2.0
(see LICENSE). They preserve the lattice geometry and contour proofs,
with reduced imports, a new namespace and ASCII declaration spellings.
The retained exploration and cyclic-order definitions support the S/W
contour argument. No percolation library dependency is included.

The following files are adapted from
https://github.com/nitromannitol/Parking-Sharpness,
Copyright 2026 Ahmed Bou-Rabee, under the Apache License, Version 2.0
(see LICENSE):

  LatticeProb/WhiteNoise.lean
  LatticeProb/ContinuumHeatKernel.lean
  LatticeProb/ContinuumNoiseField.lean
  LatticeProb/ContinuumStoppingBounds.lean
  LatticeProb/ContinuumStoppingValue.lean
  LatticeProb/ContinuumQuarterBrownian.lean
  LatticeProb/DoobMaximal.lean
  LatticeProb/KolmogorovChentsov.lean
  LatticeProb/WeightedJensen.lean
  LatticeProb/Lyapunov.lean
  LatticeProb/MomentNorm.lean
  LatticeProb/WeakLimit.lean
  LatticeProb/ExtendedMapping.lean
  LatticeProb/BoxClamp.lean
  LatticeProb/HeatKernelHolder.lean
  LatticeProb/ZHolder.lean

The first fourteen files come from commit
c368b8884476f5588b64e6be14c80be25327b6ac; HeatKernelHolder and ZHolder come
from commit 27c7f7c21f2f93923054357cf740c1db521093d5. Their declarations
use subject namespaces under LatticeProb, and their imports and documentation
are adapted to this library. ZHolder takes the heat kernel and its explicit
formula as parameters.

The modules under LatticeProb/Graph/CopiedGraph/ adapt copied-graph definitions
and elementary walk, tree and forest proofs from Ahmed Bou-Rabee's
https://github.com/nitromannitol/finite-avalanche,
commit 6696f7cde7e1676c0f34095f2378dc8a39f1dbc1.
They retain original edge-copy IDs, use the LatticeProb namespace and
universe-polymorphic carriers, and add tree-cut counting, path divergence and
Poisson-potential proofs. LatticeProb/Graph/CopiedGraph/EXTRACTION.json records
the original file hashes and declaration adaptations. No dependency on that
repository is included.

Files not named in this notice are original to this repository unless their header names another source.

LatticeProb/Graph/CopiedGraph/RootedForestCounting.lean adapts the finite
conditional-sum decomposition in Mathlib.Data.Fintype.BigOperators
(Fintype.prod_dite) to additive sums. Mathlib is Apache-2.0 licensed; the
source revision is 81a5d257c8e410db227a6665ed08f64fea08e997. This proof keeps
Mathlib's copyright attribution in its source. The remaining new all-minors,
incidence, root-matching and Cauchy–Binet proofs are original to this library.

Disk alternation and polygonal separation

LatticeProb/Topology/PolygonalChain.lean, PolygonalParityGeometry.lean and
PolygonalParity.lean adapt code by Álvaro Begué from
https://github.com/alonamaloh/schoenflies-lean,
commit 05a43d29cde026618777db3d4e4316204ccca237, under Apache-2.0.
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Original copyright and attribution are retained in the source headers.
The license is retained in licenses/Schoenflies-Apache-2.0.txt.
The other new disk-alternation and polygonal-chain proofs are original to this
library. Exact adaptation hashes and prior proof-review commitments are
recorded in LatticeProb/PORT-PROVENANCE.json.

Terminal pairing and complementary-minor proofs

The new terminal-order, copied-forest transport, determinant-coefficient,
zero-sum bordering and complementary-minor proofs are original to this library.
VertexTransport adapts the repository-local ReflTransGen.lift witness
construction from GroundedTreeNormalization.lean, original SHA256
820d1ba602326c41442c2ba46ae0faed4ece6addcdb00810c068a2840c36d1d2.
The nonground subtype equivalences follow the repository-local constructions
in GroundedTreeNormalization.lean and TerminalGreenInverse.lean. The signed
complement-order proof uses the existing root-column expansion API.
Exact source hashes and prior proof-review commitments are recorded in
LatticeProb/PORT-PROVENANCE.json. These additions retain the library's supplied
Apache-2.0 license; this notice does not create an additional license grant.

Generic finite stacks, loop erasure and local plane topology

The twelve finite-stack, loop-erasure and independent-cell modules listed in
LatticeProb/WILSON-PLANE-PROVENANCE.json are extracted from Scott Armstrong's
finite-avalanches formalization. The original loop-erasure attribution is
retained in its source header. The six local-plane topology modules have the
same source project. Exact source-byte hashes and independent source-port review
commitments are recorded in that file; no source commit is asserted to contain
previously uncommitted mathematical files. Copying and adaptation were
explicitly authorized by the source author. The source checkout supplied no
separate LICENSE; this notice asserts no additional historical license grant.
The destination library's existing LICENSE is unchanged. No new third-party
source payload or package dependency is introduced.
```
