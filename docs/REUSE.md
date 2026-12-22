# Source provenance

Parts of the library were adapted from [RWs-in-square-ice](https://github.com/tuan-minh-nguyen/RWs-in-square-ice), using the archive of 14 December 2026 (Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`). The projects use the same toolchain and dependency revision. The [porting script](../scripts/port_from_square_ice.py) converts upstream files into Lean modules with explicit imports and preserves their licence headers.

## Adapted files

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

## Licences

The upstream sources also adapt code from other projects, including Atlas and Degenne's martingale central limit theorem. We retain the original licence headers and consolidated [third-party notices](../THIRD_PARTY_NOTICES.md). See the repository [licence](../LICENSE).
