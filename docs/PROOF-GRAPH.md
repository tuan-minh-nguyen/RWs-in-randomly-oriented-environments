# The proof graph of the manuscript

Read off `paper/main.tex` by `scripts/build_proof_graph.py`, not written by hand.
Nodes are the manuscript's labelled results and displays; an edge `A -> B` means the
proof of `A` cites `B`, or the paragraph establishing display `A` cites `B`. The root is Theorem 1.1, the frozen statement.

## What it says

* 21 numbered results, 214 labelled displays, 596 edges, 5 distinct works cited inside proofs.
* Textual dependency closure of Theorem 1.1: 230 nodes, of which 21 are numbered results.
* Unresolved references: 0.
* Edges are textual references from proofs and the paragraphs containing displays outside proofs. They are not a proof certification. 325 further references are made in running text, outside any proof and outside any statement; only those linked to a display paragraph enter the graph.
* Textual cycles among numbered results (these require manual inspection): lem:walk.approx -> main -> lem:walk.approx; main -> occupation -> main.
* Numbered results outside the closure of Theorem 1.1: 0

## The numbered results

| id | kind | section | lines | proof | cites results/displays | external |
| --- | --- | --- | --- | --- | --- | --- |
| `main` | theorem | The model and the main result | 96-134 | 3996-4110, 4114-4209 | 36 | 0 |
| `gluing` | proposition | Coarse-grained matrices | 505-512 | 514-540 | 2 | 0 |
| `lem:flux.block.invariance` | lemma | Coarse-grained matrices | 544-546 | 548-559 | 1 | 0 |
| `line` | proposition | Application to the line environments | 658-667 | 669-731 | 9 | 0 |
| `joint` | proposition | Joint moment comparison | 894-910 | 912-1112 | 13 | 1 |
| `lem:line.restriction` | lemma | Concentration on rectangles | 1173-1183 | 1185-1216 | 7 | 0 |
| `concen` | proposition | Concentration on rectangles | 1223-1230 | 1232-1302 | 5 | 0 |
| `contract` | proposition | Contraction of the expected adjoint energy | 1579-1589 | 1591-1849 | 31 | 0 |
| `steps` | proposition | Comparison of two cutoffs | 1871-1891 | 2342-2397, 2627-2661 | 23 | 0 |
| `potbounds` | lemma | Comparison of two cutoffs | 1951-1957 | 1959-2007 | 9 | 0 |
| `meancomp` | lemma | Comparison of two cutoffs | 2201-2207 | 2209-2258 | 13 | 0 |
| `matbounds` | lemma | Comparison of two cutoffs | 2260-2268 | 2270-2319 | 14 | 0 |
| `widecomp` | lemma | Comparison of two cutoffs | 2407-2413 | 2415-2625 | 34 | 0 |
| `spatial` | proposition | Spatial iteration and the original rate | 2667-2679 | 2891-3046 | 14 | 1 |
| `lem:short.iteration` | lemma | Spatial iteration and the original rate | 2704-2718 | 2720-2755 | 8 | 0 |
| `large` | lemma | Spatial iteration and the original rate | 2757-2766 | 2768-2889 | 22 | 0 |
| `maximum` | proposition | Maximum estimates | 3086-3099 | 3118-3216 | 14 | 1 |
| `local` | proposition | Local energy identities | 3348-3360 | 3362-3409 | 18 | 0 |
| `orig` | proposition | The original generator and quadratic variation | 3470-3483 | 3485-3598 | 29 | 0 |
| `lem:walk.approx` | lemma | Additive functionals of the environment process | 3855-3863 | 3865-3919 | 8 | 2 |
| `occupation` | lemma | Quenched convergence for two and three oriented directions | 3974-3981 | 3983-3994 | 6 | 0 |

## What Theorem 1.1 rests on

The numbered results in its transitive closure, in the order they appear:

* `main` (theorem, The model and the main result, lines 96-134)
* `gluing` (proposition, Coarse-grained matrices, lines 505-512)
* `lem:flux.block.invariance` (lemma, Coarse-grained matrices, lines 544-546)
* `line` (proposition, Application to the line environments, lines 658-667)
* `joint` (proposition, Joint moment comparison, lines 894-910)
* `lem:line.restriction` (lemma, Concentration on rectangles, lines 1173-1183)
* `concen` (proposition, Concentration on rectangles, lines 1223-1230)
* `contract` (proposition, Contraction of the expected adjoint energy, lines 1579-1589)
* `steps` (proposition, Comparison of two cutoffs, lines 1871-1891)
* `potbounds` (lemma, Comparison of two cutoffs, lines 1951-1957)
* `meancomp` (lemma, Comparison of two cutoffs, lines 2201-2207)
* `matbounds` (lemma, Comparison of two cutoffs, lines 2260-2268)
* `widecomp` (lemma, Comparison of two cutoffs, lines 2407-2413)
* `spatial` (proposition, Spatial iteration and the original rate, lines 2667-2679)
* `lem:short.iteration` (lemma, Spatial iteration and the original rate, lines 2704-2718)
* `large` (lemma, Spatial iteration and the original rate, lines 2757-2766)
* `maximum` (proposition, Maximum estimates, lines 3086-3099)
* `local` (proposition, Local energy identities, lines 3348-3360)
* `orig` (proposition, The original generator and quadratic variation, lines 3470-3483)
* `lem:walk.approx` (lemma, Additive functionals of the environment process, lines 3855-3863)
* `occupation` (lemma, Quenched convergence for two and three oriented directions, lines 3974-3981)

## Where a formalisation can start

The numbered results that no other numbered result is needed for. Each still rests
on labelled displays and on works cited in its proof. This is a textual guide, not a proof audit.

* `gluing` (proposition, Coarse-grained matrices, lines 505-512)
* `lem:flux.block.invariance` (lemma, Coarse-grained matrices, lines 544-546)

Then, in textual dependency order. Groups of more than one result contain textual cycles.

| result | needs |
| --- | --- |
| `line` | `lem:flux.block.invariance` |
| `joint` | `line` |
| `lem:line.restriction` | `line` |
| `concen` | `joint`, `lem:line.restriction`, `line` |
| `contract` | `gluing`, `joint` |
| `potbounds` | `joint`, `line` |
| `meancomp` | `gluing`, `joint`, `line` |
| `maximum` | `joint`, `line` |
| `matbounds` | `concen`, `joint`, `line`, `potbounds` |
| `widecomp` | `joint`, `line`, `meancomp` |
| `local` | `lem:line.restriction`, `line`, `maximum` |
| `steps` | `contract`, `lem:flux.block.invariance`, `line`, `matbounds`, `meancomp`, `widecomp` |
| `orig` | `joint`, `lem:line.restriction`, `line`, `local`, `maximum` |
| `lem:short.iteration` | `line`, `steps` |
| `large` | `lem:short.iteration`, `line`, `steps` |
| `spatial` | `large`, `lem:flux.block.invariance`, `line` |
| `lem:walk.approx`, `main`, `occupation` (joint induction) | `line`, `local`, `maximum`, `orig`, `spatial` |

## Notes for the author

Nothing here is an error; they are observations the extraction makes cheaply.

* Labels defined but never referenced (14): `eq:bdry.diff`, `free`, `potbounds`, `qtrans`, `sec:additive`, `sec:correctors`, `sec:invariance`, `sec:iteration`, `sec:joint`, `sec:maximum`, `sec:moments`, `sec:one.direction`, `sec:two.three`, `sec:variational`.
  A result among them is still used if one of its displays is cited.
* Results cited in running text rather than inside a proof: `concen`, `contract`, `gluing`, `joint`, `lem:flux.block.invariance`, `lem:line.restriction`, `line`, `local`, `main`, `maximum`, `orig`, `spatial`, `steps`.

## Edges

| from | to |
| --- | --- |
| `main` | `bracket`, `brsum`, `canon`, `cmom`, `covlim`, `cross`, `curmax`, `curtail`, `delta`, `envgen`, `eq:annealed.approx`, `eq:free.bound`, `eq:jumps.fourth`, `eq:one.bracket`, `eq:symmetric.translations`, `eq:time.cutoff`, `equation`, `errsum`, `jumps`, `lem:walk.approx`, `localid`, `mart`, `martbr`, `maxadd`, `maxmom`, `occup`, `occupation`, `onespmax`, `onevar`, `qdef`, `rpoint`, `scales`, `signmom`, `spmax`, `summav`, `v8` |
| `gluing` | `energy`, `eq:stream.partition` |
| `lem:flux.block.invariance` | `energy` |
| `line` | `Jdef`, `Jid`, `energy`, `eq:flux.variational`, `fourier`, `lem:flux.block.invariance`, `rep`, `stream`, `weights` |
| `joint` | `Lb`, `energy`, `eq:cell.quadratic`, `eq:energy.products`, `eq:joint.cancellation`, `eq:joint.forms`, `eq:joint.interpolation`, `eq:joint.remainder`, `ibp`, `perturb`, `replace`, `signmom`, `stream` |
| `lem:line.restriction` | `eq:fourier.coefficient.tail`, `eq:line.max`, `eq:stream.local.bound`, `eq:stream.restriction`, `fourier`, `rough`, `stable` |
| `concen` | `joint`, `range`, `rough`, `signmom`, `stable` |
| `contract` | `Jdef`, `Jid`, `anpoin`, `decay`, `dual`, `eq:adjoint.energy.comparison`, `eq:adjoint.restriction`, `eq:adjoint.second.moment`, `eq:cell.mean.response`, `eq:cell.variance`, `eq:contract.cell`, `eq:cutoff.edge.mean`, `eq:cutoff.energy`, `eq:cutoff.norm`, `eq:cutoff.pairing`, `eq:cutoff.variance`, `eq:face.means`, `eq:scaled.potentials`, `eq:stream.local.bound`, `eq:stream.partition`, `fluxder`, `fluxmean`, `freevar`, `gluing`, `localflux`, `loccont`, `product`, `psi`, `stream`, `strict`, `weights` |
| `steps` | `Jid`, `contract`, `decay`, `eq:cutoffs.fine.mean`, `eq:cutoffs.mean.dual`, `eq:cutoffs.trace`, `eq:line.max`, `eq:reference.band`, `eq:short.matrix`, `eq:short.normalization`, `eq:short.trace`, `eq:wide.final.matrix`, `matbounds`, `matlower`, `matmom`, `meanstep`, `refmat`, `renorm`, `sec:contraction`, `short`, `st`, `wide`, `widecomp` |
| `potbounds` | `eq:cutoffs.fine.mean`, `eq:scaled.potentials`, `euler`, `pot`, `range`, `relaxen`, `rep`, `rough`, `signmom` |
| `meancomp` | `eq:cell.quadratic`, `eq:constant.pairings`, `eq:cutoffs.fine.mean`, `eq:cutoffs.replacement`, `eq:trial.fine.mean`, `meanstep`, `oscerr`, `profiles`, `proj`, `projerr`, `stream`, `strict`, `trial` |
| `matbounds` | `concen`, `eq:cutoffs.projection`, `eq:moment.fine`, `eq:moment.projection`, `eq:rectangle.concentration`, `eq:scaled.potentials`, `matlower`, `matmom`, `oscerr`, `pot`, `profiles`, `sec:rectangles`, `signmom`, `trial` |
| `widecomp` | `bdry`, `cutosc`, `energy`, `eq:bdry.plaquette`, `eq:bdry.product`, `eq:coarse.increments`, `eq:cutoffs.fine.mean`, `eq:cutoffs.mean.dual`, `eq:local.data`, `eq:normalized.stream`, `eq:osc.general`, `eq:ref.gradient.cut`, `eq:reference.band`, `eq:reference.boundary`, `eq:reference.integral`, `eq:stationary.gradient`, `eq:trial.fine.mean`, `eq:wide.local.data`, `eq:wide.oscillation`, `eq:wide.variance`, `matlower`, `meancomp`, `product`, `projerr`, `referr`, `refpair`, `refvar`, `rep`, `sec:boundary`, `signmom`, `stream`, `trial`, `weights`, `widemean` |
| `spatial` | `asym`, `canon`, `delta`, `energy`, `eq:iteration.coercivity`, `eq:iteration.extension`, `eq:iteration.one`, `eq:iteration.real`, `eq:stream.change.root`, `fourier`, `large`, `largeasym`, `line`, `ratecomp` |
| `lem:short.iteration` | `eq:iteration.f`, `eq:iteration.induction`, `eq:iteration.parameters`, `eq:iteration.short`, `eq:iteration.start`, `range`, `short`, `steps` |
| `large` | `canon`, `delta`, `energy`, `eq:iteration.f`, `eq:iteration.increments`, `eq:iteration.initial`, `eq:iteration.interval`, `eq:iteration.next`, `eq:iteration.parameters`, `eq:iteration.power`, `eq:iteration.range`, `eq:iteration.short`, `eq:iteration.start`, `eq:iteration.wide`, `eq:stream.local.bound`, `fourier`, `iterate`, `largeasym`, `lem:short.iteration`, `range`, `varband`, `wide` |
| `maximum` | `eq:corrector.max`, `eq:corrector.moser`, `eq:corrector.powers`, `eq:corrector.rough`, `eq:corrector.sobolev`, `eq:scaled.potentials`, `eq:stream.neighbor`, `euler`, `grad4`, `joined`, `maxmom`, `rep`, `signmom`, `stream` |
| `local` | `bulkdef`, `canon`, `energy`, `eq:corrector.data`, `eq:corrector.rough`, `eq:local.approx`, `eq:local.conditional`, `eq:local.cross`, `eq:local.current.bound`, `eq:local.extension`, `eq:local.moments`, `eq:local.restriction`, `eq:local.trace`, `eq:stream.local.bound`, `gdens`, `localid`, `locgen`, `maxmom` |
| `orig` | `bracket`, `cellpot`, `cmom`, `cutgen`, `energy`, `eq:corrector.data`, `eq:corrector.rough`, `eq:corrector.sobolev`, `eq:fourier.coefficient.tail`, `eq:joint.forms`, `eq:line.max`, `eq:local.approx`, `eq:local.conditional`, `eq:local.extension`, `eq:local.moments`, `eq:local.phase`, `eq:local.restriction`, `eq:local.trace`, `gdens`, `grad4`, `joint`, `maxmom`, `pairpoint`, `profiles`, `psi`, `qdef`, `range`, `sec:rectangles`, `signmom` |
| `lem:walk.approx` | `brsum`, `eq:annealed.approx`, `eq:walk.normalization`, `errsum`, `exitbound`, `mart`, `martbr`, `spmax` |
| `occupation` | `curmax`, `eq:local.approx`, `finav`, `localid`, `scales`, `summav` |
