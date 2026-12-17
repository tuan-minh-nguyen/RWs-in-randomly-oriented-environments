# Build performance

Measured on 18 December 2026, on two cores, with Mathlib already built.

## Where the time goes

A clean rebuild of the project's own 58 modules takes **109 s wall** (about
200 s of CPU across the modules). Nothing in the library is pathological: the
slowest module is 11 s and the median is under 3 s.

Re-measured on 17 December 2026 after the discrete-calculus and variational
layers were added: a clean rebuild of the 71 modules in a fresh clone takes
**104 s wall** on the same two cores, so the thirteen new modules of
`OrientedLines/{Discrete, Analysis}` cost no measurable time; the table below
still describes where the time goes.

| module | s |
| --- | --- |
| `Martingale.BoundedFreedmanExponential` | 11.0 |
| `Whitt.Polygon` | 9.7 |
| `Brownian.KolmogorovContinuity` | 9.3 |
| `Whitt.Scalar.MartingaleCLT` | 9.0 |
| `Model.LaplacianL2` | 8.5 |
| `Whitt.Scalar.MartingaleCLTIngredients` | 7.6 |
| `Whitt.Aldous` | 6.6 |
| `Model.WalkMean` | 5.2 |
| `Model.Ergodicity` | 5.2 |
| `Model.DirichletForm` | 5.1 |

Of each module's time, **1.1 to 1.3 s is loading its imports** — the floor for
any file in a Mathlib project, and a large share of the cheaper modules.

Profiling the four heaviest modules written for this paper
(`-Dprofiler=true`) shows no declaration that dominates its file. The slowest
single tactic anywhere in them is one `exact` in `Model.WalkMean` at 1.45 s;
everything else is under 350 ms.

## Imports

232 import lines: 99 inside the library, 133 into Mathlib.

Every import of the 31 modules written for this paper was tested by removing it
and re-elaborating the file. **None is removable.** The imports are already
minimal, so there is no cheap win from narrowing them. The ported modules
(`Whitt/`, `Martingale/`, `Brownian/`, `Path/JumpClock.lean`) are left as they
came, so that re-porting from `RWs-in-square-ice` stays a mechanical diff.

## What this means

No optimisation was applied, because measurement found nothing worth changing.
This page is a baseline: if a later change makes the build materially slower,
the comparison is here.

## Reproducing

```
mv .lake/build /tmp/build-aside          # project artefacts only; Mathlib's live in .lake/packages
time lake build                          # wall time
lake env lean -Dprofiler=true OrientedLines/Model/LaplacianL2.lean   # one module in detail
```

The per-module times are the `Built … (N s)` lines of the build log.
