# The proof graph of the manuscript

Read off `paper/main.tex` by `scripts/build_proof_graph.py`, not written by hand.
Nodes are the manuscript's labelled results and displays; an edge `A -> B` means the
proof of `A` cites `B`. The root is Theorem 1.1, the frozen statement.

## What it says

* 21 numbered results, 120 labelled displays, 200 edges, 7 distinct works cited inside proofs.
* Everything Theorem 1.1 rests on, transitively: 112 nodes, of which 21 are numbered results.
* Unresolved references: 0.
* Edges come from proof environments only. 101 further references are made in running text, outside any proof and outside any statement; they are not edges here.
* Cycles among the numbered results, which the manuscript proves by a joint induction rather than one after the other: ratescomp -> spatial -> ratescomp; shortcomp -> steps -> shortcomp.
* Numbered results outside the closure of Theorem 1.1: 0

## The numbered results

| id | kind | section | lines | proof | cites results/displays | external |
| --- | --- | --- | --- | --- | --- | --- |
| `main` | theorem | The model and the main result | 95-133 | 2031-2079, 2082-2140 | 26 | 2 |
| `gluing` | proposition | Coarse-grained matrices | 410-416 | 418-458 | 3 | 0 |
| `line` | proposition | Application to the line environments | 521-527 | 529-569 | 6 | 0 |
| `joint` | proposition | Joint moment comparison | 627-633 | 634-721 | 6 | 1 |
| `concen` | proposition | Concentration on rectangles | 737-743 | 744-786 | 4 | 0 |
| `contract` | proposition | A deterministic energy estimate | 841-855 | 856-956 | 12 | 2 |
| `steps` | proposition | Comparison of two cutoffs | 966-977 | 1339-1352 | 9 | 0 |
| `potbounds` | lemma | Comparison of two cutoffs | 980-989 | 990-1021 | 8 | 0 |
| `meancomp` | lemma | Comparison of two cutoffs | 1023-1033 | 1034-1108 | 16 | 0 |
| `matbounds` | lemma | Comparison of two cutoffs | 1110-1116 | 1117-1132 | 11 | 0 |
| `shortcomp` | lemma | Comparison of two cutoffs | 1134-1136 | 1137-1169 | 12 | 0 |
| `reference` | lemma | Comparison of two cutoffs | 1171-1189 | 1190-1243 | 8 | 0 |
| `widecomp` | lemma | Comparison of two cutoffs | 1245-1254 | 1255-1337 | 18 | 0 |
| `spatial` | proposition | Spatial iteration and the original rate | 1355-1364 | 1500-1502 | 2 | 0 |
| `large` | lemma | Spatial iteration and the original rate | 1365-1372 | 1373-1435 | 6 | 0 |
| `ratescomp` | lemma | Spatial iteration and the original rate | 1437-1439 | 1440-1498 | 3 | 1 |
| `maximum` | proposition | Maximum estimates | 1519-1528 | 1529-1614 | 7 | 1 |
| `local` | proposition | Local energy identities | 1652-1660 | 1661-1733 | 11 | 0 |
| `orig` | proposition | The original generator and quadratic variation | 1756-1765 | 1766-1825 | 11 | 0 |
| `occupation` | lemma | Quenched convergence for two and three oriented directions | 1938-1947 | 1948-1977 | 12 | 0 |
| `quadratic` | lemma | Quenched convergence for two and three oriented directions | 1979-1996 | 1997-2029 | 9 | 0 |

## What Theorem 1.1 rests on

The numbered results in its transitive closure, in the order they appear:

* `main` (theorem, The model and the main result, lines 95-133)
* `gluing` (proposition, Coarse-grained matrices, lines 410-416)
* `line` (proposition, Application to the line environments, lines 521-527)
* `joint` (proposition, Joint moment comparison, lines 627-633)
* `concen` (proposition, Concentration on rectangles, lines 737-743)
* `contract` (proposition, A deterministic energy estimate, lines 841-855)
* `steps` (proposition, Comparison of two cutoffs, lines 966-977)
* `potbounds` (lemma, Comparison of two cutoffs, lines 980-989)
* `meancomp` (lemma, Comparison of two cutoffs, lines 1023-1033)
* `matbounds` (lemma, Comparison of two cutoffs, lines 1110-1116)
* `shortcomp` (lemma, Comparison of two cutoffs, lines 1134-1136)
* `reference` (lemma, Comparison of two cutoffs, lines 1171-1189)
* `widecomp` (lemma, Comparison of two cutoffs, lines 1245-1254)
* `spatial` (proposition, Spatial iteration and the original rate, lines 1355-1364)
* `large` (lemma, Spatial iteration and the original rate, lines 1365-1372)
* `ratescomp` (lemma, Spatial iteration and the original rate, lines 1437-1439)
* `maximum` (proposition, Maximum estimates, lines 1519-1528)
* `local` (proposition, Local energy identities, lines 1652-1660)
* `orig` (proposition, The original generator and quadratic variation, lines 1756-1765)
* `occupation` (lemma, Quenched convergence for two and three oriented directions, lines 1938-1947)
* `quadratic` (lemma, Quenched convergence for two and three oriented directions, lines 1979-1996)

## Where a formalisation can start

The numbered results that no other numbered result is needed for. Each still rests
on labelled displays and on the works cited in its proof, but on nothing else in
the paper, so each can be proved first and in any order.

* `gluing` (proposition, Coarse-grained matrices, lines 410-416)
* `joint` (proposition, Joint moment comparison, lines 627-633)
* `potbounds` (lemma, Comparison of two cutoffs, lines 980-989)
* `reference` (lemma, Comparison of two cutoffs, lines 1171-1189)

Then, in dependency order. A row with more than one result is a group the
manuscript proves by a joint induction, so it cannot be split.

| result | needs |
| --- | --- |
| `line` | `gluing` |
| `concen` | `joint` |
| `contract` | `gluing` |
| `meancomp` | `gluing`, `joint`, `potbounds` |
| `widecomp` | `joint`, `potbounds`, `reference` |
| `matbounds` | `concen`, `contract`, `joint`, `potbounds` |
| `shortcomp`, `steps` (joint induction) | `concen`, `contract`, `matbounds`, `meancomp`, `widecomp` |
| `large` | `steps` |
| `ratescomp`, `spatial` (joint induction) | `large` |
| `maximum` | `spatial` |
| `local` | `concen`, `line`, `maximum` |
| `orig` | `concen`, `joint`, `maximum`, `potbounds` |
| `occupation` | `local`, `maximum`, `orig` |
| `quadratic` | `local`, `maximum`, `occupation`, `orig` |
| `main` | `concen`, `local`, `maximum`, `occupation`, `orig`, `quadratic`, `spatial` |

## Notes for the author

Nothing here is an error; they are observations the extraction makes cheaply.

* Labels defined but never referenced (12): `annlaw`, `covlim`, `curl`, `cutgen`, `cutosc`, `dbulk`, `delta`, `gauge`, `gen`, `matbounds`, `qtrans`, `scales`.
  A result among them is still used if one of its displays is cited; `matbounds` is cited that way, never by its own number.
* Results cited in running text rather than inside a proof: `contract`, `gluing`, `joint`, `line`, `local`, `main`, `orig`, `spatial`, `steps`.

## Edges

| from | to |
| --- | --- |
| `main` | `asym`, `bracket`, `brsum`, `cmom`, `concen`, `cross`, `curmax`, `equation`, `errsum`, `exitbound`, `finav`, `jumps`, `limits`, `localid`, `mart`, `martbr`, `maxadd`, `maxmom`, `occupation`, `onespmax`, `onevar`, `quadratic`, `signmom`, `spmax`, `summav`, `v8` |
| `gluing` | `energy`, `stream`, `strict` |
| `line` | `canon`, `dual`, `energy`, `fourier`, `gluing`, `rep` |
| `joint` | `Lb`, `ibp`, `perturb`, `replace`, `rough`, `signmom` |
| `concen` | `range`, `replace`, `rough`, `signmom` |
| `contract` | `Jid`, `anpoin`, `decay`, `fluxder`, `fluxmean`, `freevar`, `gluing`, `localflux`, `loccont`, `product`, `strict`, `weights` |
| `steps` | `gauge2`, `meanstep`, `short`, `shortcomp`, `st`, `wide`, `widecomp`, `wideiso`, `widemean` |
| `potbounds` | `energy`, `pairen`, `pot`, `potprod`, `psi`, `relaxen`, `rough`, `signmom` |
| `meancomp` | `Jid`, `correct`, `gluing`, `initJ`, `joint`, `meanstep`, `oscerr`, `pot`, `potprod`, `profiles`, `proj`, `projerr`, `rough`, `stream`, `trial`, `varband` |
| `matbounds` | `concen`, `contract`, `dual`, `joint`, `matlower`, `matmom`, `oscerr`, `pot`, `profiles`, `signmom`, `trial` |
| `shortcomp` | `concen`, `contract`, `decay`, `fourier`, `free`, `gauge2`, `initJ`, `matmom`, `meanstep`, `renorm`, `rough`, `short` |
| `reference` | `bdry`, `referr`, `refmat`, `refpair`, `refvar`, `rep`, `signmom`, `varband` |
| `widecomp` | `correct`, `dual`, `gaussquad`, `joint`, `matlower`, `pot`, `prodosc`, `profiles`, `range`, `reference`, `referr`, `refpair`, `refvar`, `signmom`, `trial`, `varband`, `wideiso`, `widemean` |
| `spatial` | `large`, `ratescomp` |
| `large` | `gauge2`, `iterate`, `range`, `short`, `steps`, `wide` |
| `ratescomp` | `asym`, `gauge2`, `ratecomp` |
| `maximum` | `asym`, `grad4`, `joined`, `maxmom`, `rep`, `signmom`, `varband` |
| `local` | `bulkdef`, `canon`, `comm`, `concen`, `locgen`, `maximum`, `maxmom`, `pairen`, `product`, `rough`, `stable` |
| `orig` | `cellpot`, `cmom`, `concen`, `grad4`, `joint`, `pairen`, `pairpoint`, `potbounds`, `profiles`, `qdef`, `stable` |
| `occupation` | `cmom`, `curmax`, `curtail`, `equation`, `errsum`, `finav`, `grad4`, `localid`, `occup`, `rpoint`, `summav`, `v8` |
| `quadratic` | `bracket`, `curmax`, `grad4`, `jumps`, `localid`, `mart`, `occup`, `qdef`, `summav` |
