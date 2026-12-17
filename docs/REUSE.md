# Reuse of the square-ice formalisation

Source: `RWs-in-square-ice` at the state of the archive of 14 December 2026
(Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; 1,914 Lean
files, 618,094 lines, of which 1,862 files under `SquareIce/`). This project pins the same
toolchain and the same Mathlib revision, so that files can be moved without
change of dependencies. The square-ice files are not Lean modules; every ported
file is converted with `scripts/port_from_square_ice.py` and then compiled.

The counts below come from the import graph of the archive (17 December 2026).

## What does not carry over

About 300,000 lines construct and estimate the square-ice environment: the
six-vertex weights, the torus limit, components and height cutoffs, and the
inputs from Ray–Spinka, DKKLM and DCKMO (`SixVertex`, `BetheAnsatz`,
`TorusLimit`, `Components`, `RaySpinka`, `DKKLM`, `DCKMO`, `Environment`). The
line environment is a product of fair orientations, and none of this is needed.

## Independent of the model: 138 files, 40,780 lines

These modules import no module from the directories above and no top-level
model file. They can be ported first.

| Square-ice modules | Files | Lines | Use in this project |
| --- | ---: | ---: | --- |
| `Probability/Whitt` (scalar martingale CLT, Aldous, Lenglart, polygons, planar FCLT, Brownian existence) | 31 | 7,961 | Martingale FCLT (Whitt, Theorem 2.1(ii)) for Section 6. The scalar part and the Brownian existence are independent of the dimension. The planar part has to be rewritten for three coordinates with two different normalisations. |
| `Probability/Poisson`, `PoissonClock` | 9 | 2,650 | Exponential clock: counts, restart, reversal at a fixed time. Written for rate two; here the rate is three. |
| `Probability/Martingale` (Freedman) | 2 | 1,201 | The exponential inequality in `(curtail)`. |
| `Probability/Estimates` (Rademacher sums, separated boxes) | 7 | 1,474 | `(signmom)` and the colouring argument of Proposition 3.2. |
| `Probability/Trajectories` (`CadlagClock`) | 2 | 437 | Ported: `OrientedLines/Path/JumpClock.lean`. |
| `Analysis/FiniteCell` (cell duality, perturbation, complex continuation, two-constants theorem on the slit domain) | 28 | 10,944 | Section 2.3 and Lemma 4.11. The cells are planar rectangles; the variational part has to be restated for boxes in `ℤ³` with three plaquette orientations. The complex continuation and the two-constants theorem are independent of the dimension. |
| `Analysis/JoinedCell` (Caccioppoli, Sobolev, Moser iteration) | 14 | 3,412 | Proposition 5.1 (maximum estimate). Planar graph; to be generalised. |
| `Analysis/Heat` (heat kernel on `ℤ`, Bessel functions) | 10 | 2,746 | The bound `sup_n p_t(n) ≤ C(1+t)^{-1/2}` in `(finav)`. |
| `Analysis/Normalization` (scale growth and iteration) | 4 | 897 | Lemma 4.10 (iteration at large rates). |
| `Analysis/Contraction` (partitions, restriction, dual comparison) | 5 | 1,209 | Proposition 4.1. |
| `Analysis/Resolvent`, `SpectralEstimates`, `Multipliers` (part), `Occupation` (part), others | 26 | 7,849 | Resolvent bounds `(maxadd)`, dyadic summation, maxima over finite sets. |

## Dependent on the planar walk: 620 files, 194,093 lines

These modules import `SquareIce.Probability.FullPlaneWalk`. Their statements
mention the planar lattice, the arrows of the ice configuration and the total
rate two. The arguments are those of Sections 5 and 6 of this manuscript, and
the files are the model for the corresponding proofs here, which have to be
written again for the line environment.

| Square-ice modules | Lines | Counterpart in this manuscript |
| --- | ---: | --- |
| `Probability/Walk`, `Stopping`, `Reversal`, `Current`, `Bracket`, `JumpMoments`, `Occupation`, `Martingale` | ≈ 43,000 | Section 6.1: environment process, Dynkin martingales `(mart)`, `(martbr)`, forward and backward martingales `(fb)`, `(curmax)`, `(curtail)`, `(maxadd)`. |
| `Probability/J1`, `Analysis/InvariancePrinciple`, `Analysis/Martingale` | ≈ 10,600 | Measurability of paths, removal of the corrector, passage from `T_n = 2^n` to all `T`, the limit in `D([0,∞))`. |
| `Analysis/Occupation`, `Analysis/Drift`, `Probability/Corrector` | ≈ 17,900 | Proposition 5.2, Proposition 5.3, Lemma 6.1, Lemma 6.2. |
| `Analysis/Contraction`, `Analysis/Comparison`, `Analysis/Normalization` | ≈ 30,800 | Proposition 4.1, Section 4.3, Section 4.4. The comparison in the manuscript uses Fourier cutoffs of the line variables instead of radius cutoffs of the height. |
| `InfiniteVolume` | 39,464 | Stationary law, phase extension, stream operators. |

## Ported so far

| File here | From | Change |
| --- | --- | --- |
| `OrientedLines/Path/JumpClock.lean` | `Probability/Trajectories/CadlagClock.lean` | Module header and namespace. |
| `OrientedLines/Path/Skorokhod.lean` | `Analysis/InvariancePrinciple/HalfLine.lean`, `InfinitePath.lean` | Paths in an arbitrary space instead of the plane; càdlàg property stated on `[0,∞)`. |
| `OrientedLines/Model/JumpChain.lean`, `JumpChainKernel.lean` | `Probability/FullPlaneWalk.lean`, `Probability/Walk/FiniteJoint.lean` | Lattice `ℤ³`, rates of the line environment, total rate three; positions by sums of moves. |
| `OrientedLines/Model/Walk.lean` | `Probability/Walk/IndependentClockSkeleton.lean` | Rate three; annealed law as `ℙ ⊗ P_ω`. |
| `OrientedLines/Model/Brownian.lean`, `BrownianExistence.lean` | `Probability/QuenchedJ1Statement.lean`, `Probability/Whitt/PlanarBrownian.lean` | Three axes; three independent copies. |
| `OrientedLines/Brownian/*.lean` (4 files) | `Probability/Whitt/Brownian/*.lean` | Module header, namespace, explicit imports. Adapted from `facebookresearch/atlas-lean`; see `THIRD_PARTY_NOTICES.md`. |
| `OrientedLines/Whitt/*.lean`, `Whitt/Scalar/*.lean` (20 files) | `Probability/Whitt/` without `Planar/`, `PlanarBrownian.lean` and `Scalar/Path.lean` | Module header, namespace, explicit imports; one helper lemma made public. Scalar martingale CLT (`mart_clt`), tightness of polygons, functional CLT for martingale difference arrays (`tendstoInDistribution_brownian`). |
| `OrientedLines/Martingale/BoundedFreedman*.lean` (2 files) | `Probability/Martingale/BoundedFreedman*.lean` | Module header, namespace, one import. |

The module system does not re-export the imports of a non-`public` import. Six
ported files needed additional explicit Mathlib imports for this reason. No proof
was changed.

## Licences

The square-ice sources adapt code from other projects (Atlas, the martingale
CLT of Degenne, and others listed in `SquareIce/THIRD_PARTY_NOTICES.md`). A
ported file keeps its header, and the notices file is copied to the root of
this repository. This repository has no `LICENSE` file yet.
