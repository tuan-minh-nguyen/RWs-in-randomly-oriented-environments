# The proof graph of the manuscript

Read off `paper/main.tex` by `scripts/build_proof_graph.py`, not written by hand.
Nodes are the manuscript's labelled results and displays; an edge `A -> B` means the
proof of `A` cites `B`, or the paragraph establishing display `A` cites `B`. The root is Theorem 1.1 of the current manuscript.

## What it says

* 21 numbered results, 214 labelled displays, 603 edges, 5 distinct works cited inside proofs.
* Textual dependency closure of Theorem 1.1: 231 nodes, of which 21 are numbered results.
* Unresolved references: 0.
* Edges are textual references from proofs and the paragraphs containing displays outside proofs. They are not a proof certification. 347 further references are made in running text, outside any proof and outside any statement; only those linked to a display paragraph enter the graph.
* Textual cycles among numbered results (these require manual inspection): lem:walk.approx -> main -> lem:walk.approx; main -> occupation -> main.
* Numbered results outside the closure of Theorem 1.1: 0

## The numbered results

| id | kind | section | lines | proof | cites results/displays | external |
| --- | --- | --- | --- | --- | --- | --- |
| `main` | theorem | The model and the main result | 121-166 | 4056-4170, 4174-4269 | 36 | 0 |
| `gluing` | proposition | Coarse-grained matrices | 561-568 | 570-596 | 2 | 0 |
| `lem:flux.block.invariance` | lemma | Coarse-grained matrices | 600-602 | 604-615 | 1 | 0 |
| `line` | proposition | Application to randomly oriented lattices | 715-724 | 726-788 | 9 | 0 |
| `joint` | proposition | Comparison of joint moments | 952-968 | 970-1170 | 13 | 1 |
| `lem:line.restriction` | lemma | Concentration of averages over rectangles | 1231-1241 | 1243-1274 | 7 | 0 |
| `concen` | proposition | Concentration of averages over rectangles | 1281-1288 | 1290-1360 | 5 | 0 |
| `contract` | proposition | Contraction of the expected adjoint energy | 1638-1648 | 1650-1908 | 31 | 0 |
| `steps` | proposition | Comparison of the effective diffusivities at two cutoffs | 1930-1950 | 2401-2456, 2686-2720 | 23 | 0 |
| `potbounds` | lemma | Comparison of the effective diffusivities at two cutoffs | 2010-2016 | 2018-2066 | 9 | 0 |
| `meancomp` | lemma | Comparison of the effective diffusivities at two cutoffs | 2260-2266 | 2268-2317 | 13 | 0 |
| `matbounds` | lemma | Comparison of the effective diffusivities at two cutoffs | 2319-2327 | 2329-2378 | 14 | 0 |
| `widecomp` | lemma | Comparison of the effective diffusivities at two cutoffs | 2466-2472 | 2474-2684 | 34 | 0 |
| `spatial` | proposition | Iteration of the estimates and passage to \texorpdfstring{$\nu=1$ | 2726-2738 | 2950-3105 | 15 | 1 |
| `lem:short.iteration` | lemma | Iteration of the estimates and passage to \texorpdfstring{$\nu=1$ | 2763-2777 | 2779-2814 | 8 | 0 |
| `large` | lemma | Iteration of the estimates and passage to \texorpdfstring{$\nu=1$ | 2816-2825 | 2827-2948 | 22 | 0 |
| `maximum` | proposition | Bounds on the potentials and their gradients | 3145-3158 | 3177-3275 | 14 | 1 |
| `local` | proposition | Local energy identities | 3407-3419 | 3421-3468 | 18 | 0 |
| `orig` | proposition | Drift and predictable quadratic variation | 3529-3542 | 3544-3657 | 29 | 0 |
| `lem:walk.approx` | lemma | Additive functionals of the environment process | 3915-3923 | 3925-3979 | 8 | 2 |
| `occupation` | lemma | Quenched convergence for two and three oriented directions | 4034-4041 | 4043-4054 | 6 | 0 |

## What Theorem 1.1 rests on

The numbered results in its transitive closure, in the order they appear:

* `main` (theorem, The model and the main result, lines 121-166)
* `gluing` (proposition, Coarse-grained matrices, lines 561-568)
* `lem:flux.block.invariance` (lemma, Coarse-grained matrices, lines 600-602)
* `line` (proposition, Application to randomly oriented lattices, lines 715-724)
* `joint` (proposition, Comparison of joint moments, lines 952-968)
* `lem:line.restriction` (lemma, Concentration of averages over rectangles, lines 1231-1241)
* `concen` (proposition, Concentration of averages over rectangles, lines 1281-1288)
* `contract` (proposition, Contraction of the expected adjoint energy, lines 1638-1648)
* `steps` (proposition, Comparison of the effective diffusivities at two cutoffs, lines 1930-1950)
* `potbounds` (lemma, Comparison of the effective diffusivities at two cutoffs, lines 2010-2016)
* `meancomp` (lemma, Comparison of the effective diffusivities at two cutoffs, lines 2260-2266)
* `matbounds` (lemma, Comparison of the effective diffusivities at two cutoffs, lines 2319-2327)
* `widecomp` (lemma, Comparison of the effective diffusivities at two cutoffs, lines 2466-2472)
* `spatial` (proposition, Iteration of the estimates and passage to \texorpdfstring{$\nu=1$, lines 2726-2738)
* `lem:short.iteration` (lemma, Iteration of the estimates and passage to \texorpdfstring{$\nu=1$, lines 2763-2777)
* `large` (lemma, Iteration of the estimates and passage to \texorpdfstring{$\nu=1$, lines 2816-2825)
* `maximum` (proposition, Bounds on the potentials and their gradients, lines 3145-3158)
* `local` (proposition, Local energy identities, lines 3407-3419)
* `orig` (proposition, Drift and predictable quadratic variation, lines 3529-3542)
* `lem:walk.approx` (lemma, Additive functionals of the environment process, lines 3915-3923)
* `occupation` (lemma, Quenched convergence for two and three oriented directions, lines 4034-4041)

## Where a formalisation can start

The numbered results that no other numbered result is needed for. Each still rests
on labelled displays and on works cited in its proof. This is a textual guide, not a proof audit.

* `gluing` (proposition, Coarse-grained matrices, lines 561-568)
* `lem:flux.block.invariance` (lemma, Coarse-grained matrices, lines 600-602)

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

* Labels defined but never referenced (8): `eq:bdry.diff`, `free`, `potbounds`, `sec:additive`, `sec:joint`, `sec:maximum`, `sec:moments`, `sec:two.three`.
  A result among them is still used if one of its displays is cited.
* Results cited in running text rather than inside a proof: `concen`, `contract`, `gluing`, `joint`, `lem:flux.block.invariance`, `lem:line.restriction`, `lem:walk.approx`, `line`, `local`, `main`, `maximum`, `orig`, `spatial`, `steps`.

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
| `spatial` | `asym`, `auxrates`, `canon`, `delta`, `energy`, `eq:iteration.coercivity`, `eq:iteration.extension`, `eq:iteration.one`, `eq:iteration.real`, `eq:stream.change.root`, `fourier`, `large`, `largeasym`, `line`, `ratecomp` |
| `lem:short.iteration` | `eq:iteration.f`, `eq:iteration.induction`, `eq:iteration.parameters`, `eq:iteration.short`, `eq:iteration.start`, `range`, `short`, `steps` |
| `large` | `canon`, `delta`, `energy`, `eq:iteration.f`, `eq:iteration.increments`, `eq:iteration.initial`, `eq:iteration.interval`, `eq:iteration.next`, `eq:iteration.parameters`, `eq:iteration.power`, `eq:iteration.range`, `eq:iteration.short`, `eq:iteration.start`, `eq:iteration.wide`, `eq:stream.local.bound`, `fourier`, `iterate`, `largeasym`, `lem:short.iteration`, `range`, `varband`, `wide` |
| `maximum` | `eq:corrector.max`, `eq:corrector.moser`, `eq:corrector.powers`, `eq:corrector.rough`, `eq:corrector.sobolev`, `eq:scaled.potentials`, `eq:stream.neighbor`, `euler`, `grad4`, `joined`, `maxmom`, `rep`, `signmom`, `stream` |
| `local` | `bulkdef`, `canon`, `energy`, `eq:corrector.data`, `eq:corrector.rough`, `eq:local.approx`, `eq:local.conditional`, `eq:local.cross`, `eq:local.current.bound`, `eq:local.extension`, `eq:local.moments`, `eq:local.restriction`, `eq:local.trace`, `eq:stream.local.bound`, `gdens`, `localid`, `locgen`, `maxmom` |
| `orig` | `bracket`, `cellpot`, `cmom`, `cutgen`, `energy`, `eq:corrector.data`, `eq:corrector.rough`, `eq:corrector.sobolev`, `eq:fourier.coefficient.tail`, `eq:joint.forms`, `eq:line.max`, `eq:local.approx`, `eq:local.conditional`, `eq:local.extension`, `eq:local.moments`, `eq:local.phase`, `eq:local.restriction`, `eq:local.trace`, `gdens`, `grad4`, `joint`, `maxmom`, `pairpoint`, `profiles`, `psi`, `qdef`, `range`, `sec:rectangles`, `signmom` |
| `lem:walk.approx` | `brsum`, `eq:annealed.approx`, `eq:walk.normalization`, `errsum`, `exitbound`, `mart`, `martbr`, `spmax` |
| `occupation` | `curmax`, `eq:local.approx`, `finav`, `localid`, `scales`, `summav` |
