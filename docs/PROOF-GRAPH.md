# The proof graph of the manuscript

Read off `paper/main.tex` by `scripts/build_proof_graph.py`, not written by hand.
Nodes are the manuscript's labelled results and displays; an edge `A -> B` means the
proof of `A` cites `B`, or the paragraph establishing display `A` cites `B`. The root is Theorem 1.1 of the current manuscript.

## What it says

* 21 numbered results, 215 labelled displays, 637 edges, 5 distinct works cited inside proofs.
* Textual dependency closure of Theorem 1.1: 230 nodes, of which 21 are numbered results.
* Unresolved references: 0.
* Edges are textual references from proofs and the paragraphs containing displays outside proofs. They are not a proof certification. 395 further references are made in running text, outside any proof and outside any statement; only those linked to a display paragraph enter the graph.
* Textual cycles among numbered results (these require manual inspection): lem:walk.approx -> main -> lem:walk.approx; main -> occupation -> main.
* Numbered results outside the closure of Theorem 1.1: 0

## The numbered results

| id | kind | section | lines | proof | cites results/displays | external |
| --- | --- | --- | --- | --- | --- | --- |
| `main` | theorem | The model and the main result | 121-166 | 4346-4475, 4479-4578 | 35 | 0 |
| `gluing` | proposition | Coarse-grained matrices | 611-618 | 620-650 | 3 | 0 |
| `lem:flux.block.invariance` | lemma | Coarse-grained matrices | 658-660 | 662-673 | 1 | 0 |
| `line` | proposition | Application to randomly oriented lattices | 787-795 | 797-855 | 7 | 0 |
| `joint` | proposition | Comparison of joint moments | 1054-1070 | 1072-1286 | 13 | 1 |
| `lem:line.restriction` | lemma | Concentration of averages over rectangles | 1357-1367 | 1369-1401 | 8 | 0 |
| `concen` | proposition | Concentration of averages over rectangles | 1413-1425 | 1427-1500 | 6 | 0 |
| `contract` | proposition | Contraction of the expected adjoint energy | 1813-1823 | 1825-2094 | 32 | 0 |
| `steps` | proposition | Comparison of the effective diffusivities at two cutoffs | 2116-2136 | 2602-2657, 2888-2922 | 23 | 0 |
| `potbounds` | lemma | Comparison of the effective diffusivities at two cutoffs | 2197-2203 | 2205-2255 | 9 | 0 |
| `meancomp` | lemma | Comparison of the effective diffusivities at two cutoffs | 2454-2460 | 2462-2516 | 13 | 0 |
| `matbounds` | lemma | Comparison of the effective diffusivities at two cutoffs | 2518-2526 | 2528-2577 | 15 | 0 |
| `widecomp` | lemma | Comparison of the effective diffusivities at two cutoffs | 2668-2674 | 2676-2886 | 35 | 0 |
| `spatial` | proposition | Asymptotics of the effective diffusivity | 2928-2939 | 3145-3274 | 16 | 1 |
| `lem:short.iteration` | lemma | Asymptotics of the effective diffusivity | 2964-2978 | 2980-3018 | 8 | 0 |
| `large` | lemma | Asymptotics of the effective diffusivity | 3020-3029 | 3031-3141 | 23 | 0 |
| `maximum` | proposition | Bounds on the potentials and their gradients | 3325-3338 | 3367-3480 | 15 | 1 |
| `local` | proposition | Decomposition of the local energy densities | 3635-3647 | 3649-3708 | 17 | 0 |
| `orig` | proposition | Drift and predictable quadratic variation | 3779-3792 | 3794-3913 | 30 | 0 |
| `lem:walk.approx` | lemma | Additive functionals and martingale approximation | 4175-4187 | 4189-4259 | 9 | 2 |
| `occupation` | lemma | Quenched invariance principle with two or three oriented directions | 4319-4326 | 4328-4344 | 6 | 0 |

## What Theorem 1.1 rests on

The numbered results in its transitive closure, in the order they appear:

* `main` (theorem, The model and the main result, lines 121-166)
* `gluing` (proposition, Coarse-grained matrices, lines 611-618)
* `lem:flux.block.invariance` (lemma, Coarse-grained matrices, lines 658-660)
* `line` (proposition, Application to randomly oriented lattices, lines 787-795)
* `joint` (proposition, Comparison of joint moments, lines 1054-1070)
* `lem:line.restriction` (lemma, Concentration of averages over rectangles, lines 1357-1367)
* `concen` (proposition, Concentration of averages over rectangles, lines 1413-1425)
* `contract` (proposition, Contraction of the expected adjoint energy, lines 1813-1823)
* `steps` (proposition, Comparison of the effective diffusivities at two cutoffs, lines 2116-2136)
* `potbounds` (lemma, Comparison of the effective diffusivities at two cutoffs, lines 2197-2203)
* `meancomp` (lemma, Comparison of the effective diffusivities at two cutoffs, lines 2454-2460)
* `matbounds` (lemma, Comparison of the effective diffusivities at two cutoffs, lines 2518-2526)
* `widecomp` (lemma, Comparison of the effective diffusivities at two cutoffs, lines 2668-2674)
* `spatial` (proposition, Asymptotics of the effective diffusivity, lines 2928-2939)
* `lem:short.iteration` (lemma, Asymptotics of the effective diffusivity, lines 2964-2978)
* `large` (lemma, Asymptotics of the effective diffusivity, lines 3020-3029)
* `maximum` (proposition, Bounds on the potentials and their gradients, lines 3325-3338)
* `local` (proposition, Decomposition of the local energy densities, lines 3635-3647)
* `orig` (proposition, Drift and predictable quadratic variation, lines 3779-3792)
* `lem:walk.approx` (lemma, Additive functionals and martingale approximation, lines 4175-4187)
* `occupation` (lemma, Quenched invariance principle with two or three oriented directions, lines 4319-4326)

## Where a formalisation can start

The numbered results that no other numbered result is needed for. Each still rests
on labelled displays and on works cited in its proof. This is a textual guide, not a proof audit.

* `gluing` (proposition, Coarse-grained matrices, lines 611-618)
* `joint` (proposition, Comparison of joint moments, lines 1054-1070)
* `lem:flux.block.invariance` (lemma, Coarse-grained matrices, lines 658-660)

Then, in textual dependency order. Groups of more than one result contain textual cycles.

| result | needs |
| --- | --- |
| `line` | `lem:flux.block.invariance` |
| `contract` | `gluing`, `joint` |
| `lem:line.restriction` | `line` |
| `potbounds` | `joint`, `line` |
| `meancomp` | `gluing`, `joint`, `line` |
| `maximum` | `joint`, `line` |
| `concen` | `joint`, `lem:line.restriction`, `line` |
| `widecomp` | `joint`, `line`, `meancomp` |
| `local` | `lem:line.restriction`, `line`, `maximum` |
| `matbounds` | `concen`, `joint`, `line`, `potbounds` |
| `orig` | `joint`, `lem:line.restriction`, `line`, `local`, `maximum` |
| `steps` | `contract`, `lem:flux.block.invariance`, `line`, `matbounds`, `meancomp`, `widecomp` |
| `lem:short.iteration` | `line`, `steps` |
| `large` | `lem:short.iteration`, `line`, `steps` |
| `spatial` | `large`, `lem:flux.block.invariance`, `line`, `steps` |
| `lem:walk.approx`, `main`, `occupation` (joint induction) | `line`, `local`, `maximum`, `orig`, `spatial` |

## Notes for the author

Nothing here is an error; they are observations the extraction makes cheaply.

* Labels defined but never referenced (9): `cross`, `potbounds`, `refmat`, `sec:additive`, `sec:joint`, `sec:maximum`, `sec:moments`, `sec:stream`, `sec:two.three`.
  A result among them is still used if one of its displays is cited.
* Results cited in running text rather than inside a proof: `concen`, `contract`, `gluing`, `joint`, `lem:flux.block.invariance`, `lem:line.restriction`, `lem:walk.approx`, `line`, `local`, `main`, `maximum`, `orig`, `spatial`, `steps`.

## Edges

| from | to |
| --- | --- |
| `main` | `bracket`, `brsum`, `canon`, `cmom`, `covlim`, `curmax`, `curtail`, `delta`, `envgen`, `eq:annealed.approx`, `eq:free.bound`, `eq:jumps.fourth`, `eq:one.bracket`, `eq:symmetric.translations`, `eq:time.cutoff`, `equation`, `errsum`, `jumps`, `lem:walk.approx`, `localid`, `mart`, `martbr`, `maxadd`, `maxmom`, `occup`, `occupation`, `onespmax`, `onevar`, `qdef`, `rpoint`, `scales`, `signmom`, `spmax`, `summav`, `v8` |
| `gluing` | `energy`, `eq:stream.partition`, `strict` |
| `lem:flux.block.invariance` | `energy` |
| `line` | `Jdef`, `Jid`, `energy`, `eq:flux.variational`, `lem:flux.block.invariance`, `rep`, `weights` |
| `joint` | `Lb`, `energy`, `eq:cell.quadratic`, `eq:energy.products`, `eq:joint.cancellation`, `eq:joint.forms`, `eq:joint.interpolation`, `eq:joint.remainder`, `ibp`, `perturb`, `replace`, `signmom`, `stream` |
| `lem:line.restriction` | `eq:fourier.coefficient.tail`, `eq:line.max`, `eq:stream.local.bound`, `eq:stream.restriction`, `fourier`, `range`, `rough`, `stable` |
| `concen` | `eq:joint.forms`, `joint`, `range`, `rough`, `signmom`, `stable` |
| `contract` | `Jdef`, `Jid`, `anpoin`, `decay`, `dual`, `eq:adjoint.energy.comparison`, `eq:adjoint.restriction`, `eq:adjoint.second.moment`, `eq:cell.mean.response`, `eq:cell.variance`, `eq:contract.cell`, `eq:cutoff.edge.mean`, `eq:cutoff.energy`, `eq:cutoff.norm`, `eq:cutoff.pairing`, `eq:cutoff.variance`, `eq:face.means`, `eq:scaled.potentials`, `eq:stream.local.bound`, `eq:stream.partition`, `fluxder`, `fluxmean`, `freevar`, `gluing`, `localflux`, `loccont`, `product`, `psi`, `sec:coarse`, `stream`, `strict`, `weights` |
| `steps` | `Jid`, `contract`, `decay`, `energy`, `eq:cutoffs.fine.mean`, `eq:cutoffs.mean.dual`, `eq:cutoffs.trace`, `eq:line.max`, `eq:reference.band`, `eq:short.matrix`, `eq:short.normalization`, `eq:short.trace`, `eq:wide.final.matrix`, `matbounds`, `matlower`, `matmom`, `meanstep`, `renorm`, `sec:contraction`, `short`, `st`, `wide`, `widecomp` |
| `potbounds` | `eq:cutoffs.fine.mean`, `eq:scaled.potentials`, `euler`, `pot`, `range`, `relaxen`, `rep`, `rough`, `signmom` |
| `meancomp` | `eq:cell.quadratic`, `eq:constant.pairings`, `eq:cutoffs.replacement`, `eq:trial.fine.mean`, `meanstep`, `oscerr`, `profiles`, `proj`, `projerr`, `stream`, `strict`, `trial`, `weights` |
| `matbounds` | `concen`, `eq:cutoffs.fine.mean`, `eq:cutoffs.projection`, `eq:moment.fine`, `eq:moment.projection`, `eq:rectangle.concentration`, `eq:scaled.potentials`, `matlower`, `matmom`, `oscerr`, `pot`, `profiles`, `sec:rectangles`, `signmom`, `trial` |
| `widecomp` | `bdry`, `cutosc`, `energy`, `eq:bdry.plaquette`, `eq:bdry.product`, `eq:coarse.increments`, `eq:cutoffs.fine.mean`, `eq:cutoffs.mean.dual`, `eq:local.data`, `eq:normalized.stream`, `eq:osc.general`, `eq:ref.gradient.cut`, `eq:reference.band`, `eq:reference.boundary`, `eq:reference.integral`, `eq:stationary.gradient`, `eq:trial.fine.mean`, `eq:wide.local.data`, `eq:wide.oscillation`, `eq:wide.variance`, `matlower`, `meancomp`, `product`, `projerr`, `referr`, `refpair`, `refvar`, `rep`, `sec:boundary`, `sec:fourier.estimates`, `signmom`, `stream`, `trial`, `weights`, `widemean` |
| `spatial` | `asym`, `canon`, `delta`, `energy`, `eq:iteration.coercivity`, `eq:iteration.extension`, `eq:iteration.one`, `eq:iteration.parameters`, `eq:iteration.real`, `eq:stream.change.root`, `fourier`, `free`, `large`, `largeasym`, `line`, `ratecomp` |
| `lem:short.iteration` | `eq:iteration.f`, `eq:iteration.induction`, `eq:iteration.parameters`, `eq:iteration.short`, `eq:iteration.start`, `range`, `short`, `steps` |
| `large` | `canon`, `delta`, `energy`, `eq:iteration.f`, `eq:iteration.increments`, `eq:iteration.initial`, `eq:iteration.interval`, `eq:iteration.next`, `eq:iteration.parameters`, `eq:iteration.power`, `eq:iteration.range`, `eq:iteration.short`, `eq:iteration.start`, `eq:iteration.wide`, `eq:stream.local.bound`, `fourier`, `iterate`, `largeasym`, `lem:short.iteration`, `line`, `range`, `varband`, `wide` |
| `maximum` | `adjoint`, `eq:corrector.max`, `eq:corrector.moser`, `eq:corrector.powers`, `eq:corrector.rough`, `eq:corrector.sobolev`, `eq:scaled.potentials`, `eq:stream.neighbor`, `euler`, `grad4`, `joined`, `maxmom`, `rep`, `signmom`, `stream` |
| `local` | `bulkdef`, `canon`, `energy`, `eq:corrector.data`, `eq:corrector.rough`, `eq:local.approx`, `eq:local.conditional`, `eq:local.cross`, `eq:local.current.bound`, `eq:local.extension`, `eq:local.moments`, `eq:local.restriction`, `eq:local.trace`, `eq:stream.local.bound`, `localid`, `locgen`, `maxmom` |
| `orig` | `bracket`, `cellpot`, `cmom`, `cutgen`, `energy`, `eq:corrector.data`, `eq:corrector.rough`, `eq:corrector.sobolev`, `eq:fourier.coefficient.tail`, `eq:joint.forms`, `eq:line.max`, `eq:local.approx`, `eq:local.conditional`, `eq:local.extension`, `eq:local.moments`, `eq:local.phase`, `eq:local.restriction`, `eq:local.trace`, `eq:scaled.potentials`, `gdens`, `grad4`, `joint`, `lem:line.restriction`, `maxmom`, `pairpoint`, `psi`, `qdef`, `range`, `sec:rectangles`, `signmom` |
| `lem:walk.approx` | `brsum`, `eq:annealed.approx`, `eq:walk.normalization`, `errsum`, `exitbound`, `mart`, `martbr`, `sec:lines`, `spmax` |
| `occupation` | `curmax`, `eq:local.approx`, `finav`, `localid`, `scales`, `summav` |
