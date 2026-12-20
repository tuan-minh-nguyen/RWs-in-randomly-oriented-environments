# The proof graph of the manuscript

Read off `paper/main.tex` by `scripts/build_proof_graph.py`, not written by hand.
Nodes are the manuscript's labelled results and displays; an edge `A -> B` means the
proof of `A` cites `B`. The root is Theorem 1.1, the frozen statement.

## What it says

* 23 numbered results, 178 labelled displays, 299 edges, 5 distinct works cited inside proofs.
* Everything Theorem 1.1 rests on, transitively: 170 nodes, of which 23 are numbered results.
* Unresolved references: 0.
* Edges come from proof environments only. 188 further references are made in running text, outside any proof and outside any statement; they are not edges here.
* Cycles among the numbered results, which the manuscript proves by a joint induction rather than one after the other: ratescomp -> spatial -> ratescomp; shortcomp -> steps -> shortcomp.
* Numbered results outside the closure of Theorem 1.1: 0

## The numbered results

| id | kind | section | lines | proof | cites results/displays | external |
| --- | --- | --- | --- | --- | --- | --- |
| `main` | theorem | The model and the main result | 96-134 | 3195-3243, 3246-3304 | 26 | 2 |
| `gluing` | proposition | Coarse-grained matrices | 503-510 | 512-538 | 2 | 0 |
| `lem:flux.block.invariance` | lemma | Coarse-grained matrices | 542-544 | 546-557 | 1 | 0 |
| `line` | proposition | Application to the line environments | 656-665 | 667-729 | 9 | 0 |
| `joint` | proposition | Joint moment comparison | 892-908 | 910-1110 | 13 | 1 |
| `lem:line.restriction` | lemma | Concentration on rectangles | 1171-1181 | 1183-1214 | 7 | 0 |
| `concen` | proposition | Concentration on rectangles | 1221-1228 | 1230-1300 | 5 | 0 |
| `contract` | proposition | Contraction of the expected adjoint energy | 1578-1588 | 1590-1848 | 31 | 0 |
| `steps` | proposition | Comparison of two cutoffs | 1870-1888 | 2490-2515 | 14 | 0 |
| `potbounds` | lemma | Comparison of two cutoffs | 1890-1897 | 1899-1964 | 16 | 0 |
| `meancomp` | lemma | Comparison of two cutoffs | 1973-1986 | 1988-2116 | 28 | 0 |
| `matbounds` | lemma | Comparison of two cutoffs | 2118-2128 | 2130-2159 | 13 | 0 |
| `shortcomp` | lemma | Comparison of two cutoffs | 2161-2163 | 2165-2226 | 18 | 0 |
| `reference` | lemma | Comparison of two cutoffs | 2228-2250 | 2252-2348 | 14 | 0 |
| `widecomp` | lemma | Comparison of two cutoffs | 2350-2363 | 2365-2488 | 41 | 0 |
| `spatial` | proposition | Spatial iteration and the original rate | 2517-2526 | 2662-2664 | 2 | 0 |
| `large` | lemma | Spatial iteration and the original rate | 2527-2534 | 2535-2597 | 6 | 0 |
| `ratescomp` | lemma | Spatial iteration and the original rate | 2599-2601 | 2602-2660 | 3 | 1 |
| `maximum` | proposition | Maximum estimates | 2683-2692 | 2693-2778 | 7 | 1 |
| `local` | proposition | Local energy identities | 2816-2824 | 2825-2897 | 11 | 0 |
| `orig` | proposition | The original generator and quadratic variation | 2920-2929 | 2930-2989 | 11 | 0 |
| `occupation` | lemma | Quenched convergence for two and three oriented directions | 3102-3111 | 3112-3141 | 12 | 0 |
| `quadratic` | lemma | Quenched convergence for two and three oriented directions | 3143-3160 | 3161-3193 | 9 | 0 |

## What Theorem 1.1 rests on

The numbered results in its transitive closure, in the order they appear:

* `main` (theorem, The model and the main result, lines 96-134)
* `gluing` (proposition, Coarse-grained matrices, lines 503-510)
* `lem:flux.block.invariance` (lemma, Coarse-grained matrices, lines 542-544)
* `line` (proposition, Application to the line environments, lines 656-665)
* `joint` (proposition, Joint moment comparison, lines 892-908)
* `lem:line.restriction` (lemma, Concentration on rectangles, lines 1171-1181)
* `concen` (proposition, Concentration on rectangles, lines 1221-1228)
* `contract` (proposition, Contraction of the expected adjoint energy, lines 1578-1588)
* `steps` (proposition, Comparison of two cutoffs, lines 1870-1888)
* `potbounds` (lemma, Comparison of two cutoffs, lines 1890-1897)
* `meancomp` (lemma, Comparison of two cutoffs, lines 1973-1986)
* `matbounds` (lemma, Comparison of two cutoffs, lines 2118-2128)
* `shortcomp` (lemma, Comparison of two cutoffs, lines 2161-2163)
* `reference` (lemma, Comparison of two cutoffs, lines 2228-2250)
* `widecomp` (lemma, Comparison of two cutoffs, lines 2350-2363)
* `spatial` (proposition, Spatial iteration and the original rate, lines 2517-2526)
* `large` (lemma, Spatial iteration and the original rate, lines 2527-2534)
* `ratescomp` (lemma, Spatial iteration and the original rate, lines 2599-2601)
* `maximum` (proposition, Maximum estimates, lines 2683-2692)
* `local` (proposition, Local energy identities, lines 2816-2824)
* `orig` (proposition, The original generator and quadratic variation, lines 2920-2929)
* `occupation` (lemma, Quenched convergence for two and three oriented directions, lines 3102-3111)
* `quadratic` (lemma, Quenched convergence for two and three oriented directions, lines 3143-3160)

## Where a formalisation can start

The numbered results that no other numbered result is needed for. Each still rests
on labelled displays and on the works cited in its proof, but on nothing else in
the paper, so each can be proved first and in any order.

* `gluing` (proposition, Coarse-grained matrices, lines 503-510)
* `joint` (proposition, Joint moment comparison, lines 892-908)
* `lem:flux.block.invariance` (lemma, Coarse-grained matrices, lines 542-544)
* `lem:line.restriction` (lemma, Concentration on rectangles, lines 1171-1181)
* `reference` (lemma, Comparison of two cutoffs, lines 2228-2250)

Then, in dependency order. A row with more than one result is a group the
manuscript proves by a joint induction, so it cannot be split.

| result | needs |
| --- | --- |
| `line` | `lem:flux.block.invariance` |
| `concen` | `joint`, `lem:line.restriction` |
| `contract` | `gluing` |
| `potbounds` | `line` |
| `meancomp` | `gluing`, `joint`, `line`, `potbounds` |
| `matbounds` | `concen`, `line`, `potbounds` |
| `widecomp` | `potbounds`, `reference` |
| `shortcomp`, `steps` (joint induction) | `contract`, `line`, `matbounds`, `meancomp`, `reference`, `widecomp` |
| `large` | `steps` |
| `ratescomp`, `spatial` (joint induction) | `large` |
| `maximum` | `spatial` |
| `local` | `concen`, `lem:line.restriction`, `line`, `maximum` |
| `orig` | `concen`, `joint`, `lem:line.restriction`, `maximum`, `potbounds` |
| `occupation` | `local`, `maximum`, `orig` |
| `quadratic` | `local`, `maximum`, `occupation`, `orig` |
| `main` | `concen`, `local`, `maximum`, `occupation`, `orig`, `quadratic`, `spatial` |

## Notes for the author

Nothing here is an error; they are observations the extraction makes cheaply.

* Labels defined but never referenced (11): `covlim`, `cutgen`, `dbulk`, `qtrans`, `scales`, `sec:effective`, `sec:joint`, `sec:moments`, `sec:rectangles`, `sec:variational`, `widecomp`.
  A result among them is still used if one of its displays is cited.
* Results cited in running text rather than inside a proof: `concen`, `contract`, `gluing`, `joint`, `lem:flux.block.invariance`, `lem:line.restriction`, `line`, `local`, `main`, `orig`, `spatial`, `steps`.

## Edges

| from | to |
| --- | --- |
| `main` | `asym`, `bracket`, `brsum`, `cmom`, `concen`, `cross`, `curmax`, `equation`, `errsum`, `exitbound`, `finav`, `jumps`, `limits`, `localid`, `mart`, `martbr`, `maxadd`, `maxmom`, `occupation`, `onespmax`, `onevar`, `quadratic`, `signmom`, `spmax`, `summav`, `v8` |
| `gluing` | `energy`, `eq:stream.partition` |
| `lem:flux.block.invariance` | `energy` |
| `line` | `Jdef`, `Jid`, `energy`, `eq:flux.variational`, `fourier`, `lem:flux.block.invariance`, `rep`, `stream`, `weights` |
| `joint` | `Lb`, `energy`, `eq:cell.quadratic`, `eq:energy.products`, `eq:joint.cancellation`, `eq:joint.forms`, `eq:joint.interpolation`, `eq:joint.remainder`, `ibp`, `perturb`, `replace`, `signmom`, `stream` |
| `lem:line.restriction` | `eq:fourier.coefficient.tail`, `eq:line.max`, `eq:stream.local.bound`, `eq:stream.restriction`, `fourier`, `rough`, `stable` |
| `concen` | `joint`, `range`, `rough`, `signmom`, `stable` |
| `contract` | `Jdef`, `Jid`, `anpoin`, `decay`, `dual`, `eq:adjoint.energy.comparison`, `eq:adjoint.restriction`, `eq:adjoint.second.moment`, `eq:cell.mean.response`, `eq:cell.variance`, `eq:contract.cell`, `eq:cutoff.edge.mean`, `eq:cutoff.energy`, `eq:cutoff.norm`, `eq:cutoff.pairing`, `eq:cutoff.variance`, `eq:face.means`, `eq:scaled.potentials`, `eq:stream.local.bound`, `eq:stream.partition`, `fluxder`, `fluxmean`, `freevar`, `gluing`, `localflux`, `loccont`, `product`, `psi`, `stream`, `strict`, `weights` |
| `steps` | `delta`, `eq:cutoffs.mean.dual`, `eq:wide.final.matrix`, `gauge2`, `line`, `matlower`, `meanstep`, `refmat`, `short`, `shortcomp`, `st`, `wide`, `wideiso`, `widemean` |
| `potbounds` | `adjoint`, `canon`, `delta`, `energy`, `eq:cutoffs.fine.mean`, `eq:pot.energy.sum`, `euler`, `freevar`, `pairen`, `pot`, `psi`, `range`, `relaxen`, `rep`, `rough`, `signmom` |
| `meancomp` | `Jid`, `canon`, `correct`, `energy`, `eq:cutoffs.projection`, `eq:cutoffs.replacement`, `eq:trial.fine.mean`, `gaussquad`, `gluing`, `initJ`, `joint`, `meanstep`, `oscerr`, `pot`, `potprod`, `profiles`, `proj`, `projerr`, `psi`, `range`, `rep`, `replace`, `rough`, `signmom`, `stream`, `strict`, `trial`, `varband` |
| `matbounds` | `canon`, `concen`, `dual`, `eq:cutoffs.projection`, `eq:moment.fine`, `eq:moment.projection`, `eq:oscerr.moments`, `matlower`, `matmom`, `pot`, `profiles`, `signmom`, `trial` |
| `shortcomp` | `Jid`, `contract`, `decay`, `dual`, `eq:cutoffs.fine.mean`, `eq:short.trace`, `free`, `gauge2`, `initJ`, `line`, `matbounds`, `matlower`, `matmom`, `meanstep`, `renorm`, `rough`, `short`, `st` |
| `reference` | `bdry`, `eq:bdry.product`, `eq:ref.gradient.cut`, `eq:reference.band`, `eq:reference.integral`, `fourier`, `product`, `referr`, `refpair`, `refvar`, `rep`, `signmom`, `stream`, `varband` |
| `widecomp` | `correct`, `cutosc`, `eq:bdry.diff`, `eq:bdry.plaquette`, `eq:bdry.product`, `eq:coarse.increments`, `eq:cutoffs.fine.mean`, `eq:cutoffs.mean.dual`, `eq:cutoffs.projection`, `eq:cutoffs.replacement`, `eq:ref.gradient.cut`, `eq:reference.band`, `eq:reference.boundary`, `eq:stream.local.bound`, `eq:wide.fine.energy`, `eq:wide.local.action`, `eq:wide.local.data`, `eq:wide.oscillation`, `eq:wide.projection`, `eq:wide.stencil`, `eq:wide.variance`, `gaussquad`, `matlower`, `pot`, `prodosc`, `product`, `profiles`, `range`, `reference`, `referr`, `refmat`, `refpair`, `refvar`, `signmom`, `st`, `stream`, `trial`, `varband`, `weights`, `wideiso`, `widemean` |
| `spatial` | `large`, `ratescomp` |
| `large` | `gauge2`, `iterate`, `range`, `short`, `steps`, `wide` |
| `ratescomp` | `asym`, `gauge2`, `ratecomp` |
| `maximum` | `asym`, `grad4`, `joined`, `maxmom`, `rep`, `signmom`, `varband` |
| `local` | `bulkdef`, `canon`, `comm`, `concen`, `locgen`, `maximum`, `maxmom`, `pairen`, `product`, `rough`, `stable` |
| `orig` | `cellpot`, `cmom`, `concen`, `grad4`, `joint`, `pairen`, `pairpoint`, `potbounds`, `profiles`, `qdef`, `stable` |
| `occupation` | `cmom`, `curmax`, `curtail`, `equation`, `errsum`, `finav`, `grad4`, `localid`, `occup`, `rpoint`, `summav`, `v8` |
| `quadratic` | `bracket`, `curmax`, `grad4`, `jumps`, `localid`, `mart`, `occup`, `qdef`, `summav` |
