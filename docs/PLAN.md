# Plan of the formalisation of Theorem 1.1

Source: `paper/main.tex` at commit `3f0ec70` (59 pages). Statement numbers and
line ranges refer to this file. Status of 19 December 2026. This is the original plan; for the revised manuscript at commit `e2e41e0` (20 December 2026) and current verification status, see the [README](../README.md). In that revision the earlier Proposition 2.2 is Proposition 2.3, the earlier Proposition 3.2 is Proposition 3.3, and the flux-block invariance and line restriction are separated into Lemmas 2.2 and 3.2.

```text
DRAFT_ANCHORS: 1 (Frozen/InvariancePrinciple.lean, theorem-1.1-invariance-principle)
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED_THIS_TURN: 0
```

Nothing below counts as proved until its Lean theorem is checked without
`sorry` and audited. The sizes are estimates from the corresponding parts of the
square-ice formalisation (`docs/REUSE.md`), not measurements.

## Order of work

1. **Statement** (done). The definitions with which Theorem 1.1 is stated and
   the exact Lean statement: `docs/STATEMENT.md`.
2. **Freeze** (done). The statement is the single public declaration of
   `Frozen/InvariancePrinciple.lean` with the proof body `by sorry`, registered
   in `frozen-manifest.json`, and the dependency graph of the proof is built
   against it (`docs/PROOF-GRAPH.md`). Audits: `Audit/`.
3. **One oriented axis** (Section 6.3, lines 2081–2140). This case does not use
   Sections 2–5. It needs the probability layer and the path-space layer below
   and a Fourier computation on the transverse plane.
4. **Two and three oriented axes.** Sections 2–5, then Section 6.2.

## Layers and nodes

| Layer | Manuscript | Content | Reuse | Estimate (lines) |
| --- | --- | --- | --- | ---: |
| S | §1.1, Theorem 1.1 (53–133) | Environment, walk, laws, Skorokhod space, Brownian limit, statement | ported and compiled | 3,400 (done) |
| A | §2.1 (182–222), §6.1 (1831–1929) | Environment process and its generator; invariance and ergodicity of `ℙ`; Dynkin martingales `(mart)`, `(martbr)`; forward and backward martingales `(fb)`; `(curmax)`, `(curtail)`, `(maxadd)`, `(finav)`, `(v8)` | `Probability/{Walk, Poisson, Stopping, Reversal, Current, Bracket, Martingale}`, `Analysis/Heat` | 45,000 |
| B | Whitt, Theorem 2.1(ii); §6.2 Steps 1–3 (2031–2062) | Measurability of the path maps; martingale FCLT for three coordinates with two normalisations; removal of the corrector `(spmax)`, `(exitbound)`; passage from `T_n = 2^n` to all `T` | `Probability/{Whitt, J1}`, `Analysis/{Martingale, InvariancePrinciple}` | 20,000 |
| C | §6.3 (2081–2140) | Fourier corrector `u_R = H⁻¹(I - P_R)φ₁`, `(onevar)`, locality of `q_R`, `(onespmax)`, covariance | new, with A and B | 12,000 |
| D | §2.2–2.3 (225–458), Proposition 2.1 | Cells in `ℤ³`, weights `(weights)`, stream operators `(stream)`, `𝐀(U)`, `𝐀_*(U)`, duality `(freevar)`, `(dual)`, `J*` `(Jid)`, subadditivity `(strict)` | `Analysis/FiniteCell` (planar) | 20,000 |
| E | §2.4 (461–581), Proposition 2.2; §3.1 (588–613) | Fourier multipliers of the line variables `(fourier)`, `(rep)`, `(cutgen)`; symmetries `(canon)`; `(varband)`, `(signmom)`, `(rough)` | `Probability/Estimates/Rademacher` | 15,000 |
| F | §3.2–3.3 (615–786), Propositions 3.1, 3.2 | Joint moment comparison `(replace)`; concentration on rectangles | new | 18,000 |
| G | §4.1–4.2 (792–956), Proposition 4.1 | Boundary estimates `(bdry)`, `(gauge2)`; contraction `(decay)` | `Analysis/Contraction` | 14,000 |
| H | §4.3 (958–1352), Proposition 4.2, Lemmas 4.3–4.8 | Comparison of two cutoffs: `(pot)`, `(meanstep)`, `(matmom)`, `(short)`, `(refmat)`, `(widemean)`, `(wide)` | `Analysis/Comparison` (method) | 30,000 |
| I | §4.4 (1354–1502), Proposition 4.9, Lemmas 4.10, 4.11 | Iteration at large rates `(largeasym)`; holomorphy in the rate and the two-constants theorem; `(asym)` | `Analysis/Normalization`, `Analysis/FiniteCell` (continuation) | 9,000 |
| J | §5 (1504–1825), Propositions 5.1–5.3 | Maximum estimate `(maxmom)`; local energy identities `(localid)`; original generator `(equation)`, `(bracket)`, `(cmom)` | `Analysis/{JoinedCell, Occupation, Drift}` | 22,000 |
| K | §6.2 (1931–2079), Lemmas 6.1, 6.2 | Occupation estimates `(summav)`, `(errsum)`; quadratic variation `(brsum)`, `(jumps)`; proof for two and three oriented axes; covariance | `Analysis/Occupation`, `Analysis/Martingale` | 12,000 |

## Layer D, as it stands

Layer D is the part under way. Proved, compiled and free of `sorry`:

* the discrete calculus of §2.2 on a rectangular cell — the weights
  `(weights)`, the weighted adjoint `(adjoint)`, the product rule `(product)`,
  the face averages `(faceavg)` and the stream operator `(stream)`, which is
  constructed rather than assumed to exist and is determined by its identity
  (`OrientedLines/Discrete/{Box, Stream}.lean`);
* the subspaces `L²_pot,0(U)` and `L²_sol,0(U)`, their characterisation by the
  adjoint, their mean-zero property and their orthogonality
  (`OrientedLines/Discrete/Subspaces.lean`);
* the variational problem `(energy)`: it has exactly one minimiser, which
  depends linearly on the datum; the coarse-grained matrix as a symmetric
  positive definite bilinear form whose quadratic form is the infimum
  (`OrientedLines/Discrete/{Energy, Coarse}.lean`);
* the Euler equations `(psi)` and `(euler)`, with the divergence form on the
  interior, and the identification of the residual `σ⁻¹(γ - κF)` with the
  gradient of a potential of mean zero, which rests on
  `L²_sol,0(U)^⊥ = {∇f}` and on `L²_pot,0(U)^⊥ = {F : ∇^*F = 0 in U°}`
  (`OrientedLines/Discrete/{Euler, Potential}.lean`);
* aligned rectangular partitions, the additivity of the weights of a vertex,
  an edge and a plaquette over the cells containing it, and the additivity of
  the pairings (`OrientedLines/Discrete/Partition.lean`);
* **Proposition 2.1**: the gluing identity `(strict)` and the subadditivity
  `A(U) ≤ ∑_Q (|Q|/|U|)A(Q)` (`OrientedLines/Discrete/GluingIdentity.lean`).

Still open in layer D: the blocks of `A(U)` and the matrix identities
`A^{-1} = S A S`, the dual variational formula `(freevar)` and `(dual)`, the
matrix comparison `(matlower)`, and `J^*` with `(Jdef)` and `(Jid)`.

Already available for layers A and B (compiled, no `sorry`):

* ported from the square-ice project with their proofs unchanged: the scalar
  martingale central limit theorem and the functional central limit theorem for
  martingale difference arrays (`OrientedLines/Whitt`, 5,200 lines) and
  Freedman's inequality (`OrientedLines/Martingale`, 1,200 lines);
* proved here for the line environments: the law `ℙ` is invariant under the
  lattice translations (`measurePreserving_translate`, line 473); the generator
  of the environment seen from the walker and the identity `(envgen)`
  (`envGenerator_eq`, line 482); `ℙ` is invariant for the environment process,
  that is `𝔼[𝒢 f] = 0` for bounded measurable `f` (`(dirform)`, line 485); the
  Dirichlet form of the environment process, `∫ f · 𝒢f = -½ ∑ᵢ ∫ (τ_{eᵢ}f - f)²`
  (`integral_mul_envGenerator`), and with it the dissipativity of the generator
  (`integral_mul_envGenerator_nonpos`); the covariance of the drifts
  (`integral_drift_mul_drift`, line 487).

The third part of the conclusion of Theorem 1.1, square integrability of the
rescaled position at time one under the annealed law, is proved
(`memLp_two_scaledPath_statement`, layer A): more than `n` jumps by time `t`
forces the first `n + 1` holding times to be at most `t`, so the number of
jumps by time `t` has a geometric tail and a finite second moment, and the walk
moves by one unit per jump.

Layer B has the measurability of the walk at a fixed time
(`measurable_continuousPath`, `measurable_scaledPath_eval`) and the pathwise
bound of each coordinate by the number of jumps (`abs_continuousPath_le`). It
still needs the measurability of the whole path as a point of the Skorokhod
space, which rests on the identification of the Borel sigma-algebra of the
`J₁` topology with the sigma-algebra generated by the evaluations.

Ergodicity of the translation action (lines 473–480) is proved
(`measure_eq_zero_or_one_of_translationInvariant`): the law of the environment
is a product of independent fair coins, every finite set of lines is moved off
itself by some translation, and cylinders over disjoint sets of lines are
independent, so an invariant event `A` satisfies `ℙ(A) = ℙ(A)²`. The zero-one
law is proved first for an arbitrary product law under a family of index
permutations (`measure_eq_zero_or_one_of_shiftInvariant`). It is then extended
to almost-invariant events and almost-invariant functions
(`measure_eq_zero_or_one_of_ae_translationInvariant`,
`exists_ae_eq_const_of_ae_translationInvariant`): invariance under the three
unit translations propagates to the whole lattice
(`ae_eq_comp_translate_of_generators`), and the union of the translates of an
almost-invariant event is exactly invariant and almost equal to it.

Ergodicity of the environment process follows
(`ae_eq_const_of_integral_mul_envGenerator_eq_zero`): a bounded measurable `f`
with `∫ f · 𝒢f = 0` has vanishing discrete gradients by the Dirichlet form
identity, hence is almost everywhere constant.

Stationarity of the environment seen from the walker is proved
(`integral_envSeen`): `𝐄[g(τ_{X_k} ω)] = 𝐄_ℙ[g]` for every bounded measurable
`g` and every number `k` of jumps. The one-step transfer operator `T` of the
environment chain is `g + 𝒢g / 3` (`sum_choice_translate`), so `ℙ` is invariant
for `T` (`integral_transfer`); the quenched expectation after `k` jumps is
`T^k g` (`quenched_walk`), by induction through the Markov property of the jump
chain at the first move (`skeletonLaw_map_zero`) and at every later move
(`skeleton_step`).

The Markov property of the environment chain is recorded in test-function form
in `Model/MarkovProperty.lean`, which needs no conditional expectations:
`𝐄[Φ(ω, C|≤k) · u(τ_{X_{k+2}}ω)] = 𝐄[Φ(ω, C|≤k) · (Tu)(τ_{X_{k+1}}ω)]` for every
bounded measurable test function `Φ` of the environment and the first `k+1`
moves. This is the discrete-time Dynkin identity: the compensated sums
`u(η_k) − u(η_0) − ⅓ ∑_{j<k} (𝒢u)(η_j)` are martingales. The continuous-time
Dynkin formula, which the audit of the statement records as an obligation, still
needs the clock.

The standing hypotheses of Section 2.1 are verified for the line environments
(`Model/StandingHypotheses.lean`): the doubly stochastic condition `(ds)`, the
decomposition `(sv)` of the jump rates into their symmetric and antisymmetric
parts with `s_k = 1/2` and `v_{(i,±)} = ±φ_i/2`, the uniform ellipticity and
centring `(ell)` with `s_* = 1/2`, and the flow relations `(flow)`. Together
with `measurePreserving_translate`, the ergodicity of the translation action and
`integral_drift`, the line environments are an instance of the framework the
rest of the manuscript is built on. The adjoint `G*` of the generator and the
duality `⟨f, Gg⟩ = ⟨G*f, g⟩` of the display `(Ggen)` are proved in
`Model/AdjointGenerator.lean`: changing variables by `τ_{-k}` in the terms
containing `τ_k g` uses the invariance of `ℙ`, and the remaining terms cancel by
the doubly stochastic condition. The ergodicity of the environment process is
also recorded in the form the manuscript uses,
`𝒢f = 0 ⟹ f` constant (`ae_eq_const_of_envGenerator_eq_zero`). The difference
operators `∇_i`, `∇_i^*` of Section 2.2 and their adjointness on `L²(ℙ)` are in
`Model/DiscreteGradient.lean`, which restates `(envgen)` and the Dirichlet form
in that notation.

The operator `H` on `L²(ℙ)` and its resolvent are built in
`Model/LaplacianL2.lean`, which is what `(maxadd)` of Section 6.1 needs: the
translations are linear isometries of `L²(ℙ)` and `τ_x`, `τ_{-x}` are adjoint;
`H` is assembled from them as a continuous linear operator, agrees almost
everywhere with the pointwise Laplacian, is self-adjoint, and satisfies
`⟨f, Hf⟩ = ½ ∑_i ‖∇_i f‖²`; and for every `λ > 0` the operator `λ + H` is a
continuous linear equivalence of `L²(ℙ)` with `‖(λ + H)^{-1}‖ ≤ λ^{-1}`. The
algebraic content of the resolvent estimate of `(maxadd)` is there too: with
`h = (λ + H)^{-1} f`, the identity `⟨f, h⟩ = λ‖h‖² + ⟨h, Hh⟩` gives
`‖h‖² ≤ λ^{-1}⟨f, h⟩`, `⟨h, Hh⟩ ≤ ⟨f, h⟩` and `⟨f, h⟩ ≤ λ^{-1}‖f‖²`. What
`(maxadd)` still needs is `(curmax)`, hence the forward and backward martingale
decomposition `(fb)` of layer A.

The walk has mean zero under the annealed law (`integral_annealed_walkState`,
layer A): conditionally on the past, the mean displacement of a move from `x`
is `φ(x) / 3` (`sum_choice_spatialJump`); the drift at the position of the walk
is the drift at the origin of the environment seen from the walker, which is
distributed as `ℙ`; and the drift at the origin has mean zero under `ℙ`
(`integral_drift`). This is the centring recorded as an obligation by the audit
of Theorem 1.1, for the walk observed at its jump times. It is carried to the
continuous time scale by `integral_annealed_continuousPath`: under the quenched
law the holding times are independent of the sequence of moves, the number of
jumps by time `t` has a finite first moment, and the quenched mean of the
position after `n` jumps is bounded by `n`, so Fubini exchanges the environment
with the clock and the environment average vanishes for each fixed number of
jumps. The obligation is discharged.

Layer A still needs: Dynkin's formula for the corrected coordinates `(mart)` and their brackets
`(martbr)`; the forward and backward martingale decomposition `(fb)` and the
estimates `(curmax)`, `(curtail)`, `(maxadd)`, `(finav)`, `(v8)`.

Three obligations recorded by the audit of the statement belong to these
layers: the walk is the Markov chain with generator `(rates)` (Dynkin's
formula, layer A; the discrete-time form is proved in
`Model/MarkovProperty.lean`, what remains is the passage to continuous time); the topology of `SkorokhodSpace` is metrisable and its Borel
sigma-algebra is generated by the evaluations (layer B). The third, that the
annealed mean of `X(T)` is zero, is proved
(`integral_annealed_continuousPath`).

Dependencies: C needs A and B. K needs A, B, I and J. I needs H and D. H needs
D, E, F and G. J needs D, E and I. The case of one oriented axis (S, A, B, C)
is about 80,000 lines; the two other cases add about 140,000.

## Resources

The workspace used so far has two cores and 7 GB of memory. It compiles the
present library (49 files, 11,265 lines) from a clean state in 1 minute
47 seconds and is sufficient for the statement, the graph
and single proof packets. It is not sufficient for the whole proof in
reasonable time. The corresponding parts of the square-ice formalisation
(`Analysis`, `Probability` and `InfiniteVolume`) have about 274,000 lines. The proof
layers need several provers working in parallel on a larger machine, with the
shared build and landing pipeline described in the orchestrator instructions.

## Decisions taken, to be confirmed by the author

- The project uses the Lean module system (`module`, `public import`,
  `@[expose] public section`). Mathlib at the pinned revision is modular; the
  square-ice project is not, and ported files are converted.
- Library name `OrientedLines`; package `rws_in_randomly_oriented_environments`.
- Toolchain and Mathlib revision equal to those of the square-ice project.


## Section 2.2, the discrete calculus

`OrientedLines/Discrete/Box.lean` is the setting of Section 2.2, with nothing of
the random environment in it: rectangular cells of `ℤ^d`, the weights that halve
on each face, the normalised inner products on vertex functions and edge fields,
the discrete gradient and the weighted adjoint of `(adjoint)`, the product rule
`(product)`, the plaquette averages `(faceavg)` and the bilinear form of the
stream operator `(stream)`. The two facts the rest of Section 2 rests on are
proved: `⟨∇f, F⟩_U = ⟨f, ∇^*F⟩_U`, and the skew-symmetry of the stream form.

It also has the two facts Section 2.3 opens with: the solenoidal fields of a
cell are exactly those the weighted adjoint annihilates,
`L²_{sol,0}(U) = {g : ∇^*g = 0 on U}`, and a zero-boundary potential has
mean-zero gradient, `⟨∇u⟩_U = 0`, proved by reindexing each direction's edges
by the lines of the cell and telescoping along them.

It is the first piece of the definitional layer that Propositions `gluing` and
`contract` need before they can even be stated.

## The proof graph

`docs/PROOF-GRAPH.md` is the manuscript's own dependency graph, read off
`paper/main.tex` by `scripts/build_proof_graph.py` rather than written by hand:
21 numbered results, 120 labelled displays, 200 edges taken from the proof
environments, and 7 distinct works cited inside proofs. Every numbered result
lies in the transitive closure of Theorem 1.1, and every reference resolves.

It is the map the layers below are planned against. The next step for the
formalisation is to cut that closure into packets with owned files and stated
dependencies, each provable against the frozen statement without touching it.

## Layer E, as it stands

Layer E is the Fourier layer of §2.4. Proved, compiled and free of `sorry`:

* the line variables are an orthonormal family in `L²(ℙ)`, so a square-summable
  family of coefficients defines a random field, by an isometry from `ℓ²` whose
  inner products are the covariances the manuscript computes
  (`OrientedLines/Model/LineVariables.lean`);
* the characters of the torus `(ℝ/Tℤ)^ι` are orthonormal in `L²` for the Haar
  probability measure, the Fourier coefficients of a square-integrable
  multiplier are square summable by Bessel's inequality, and multiplying a
  multiplier by a character shifts its coefficients
  (`OrientedLines/Analysis/TorusFourier.lean`);
* the transverse plane of an axis is the lattice dual to its torus, so a
  multiplier has a field; translating the environment multiplies the multiplier
  by the character of the translation, whence `∇_i U_{i,j} = 0` and the
  divergence of a column of `κ_{R,ij} = 2(U_{j,i} - U_{i,j})`
  (`OrientedLines/Model/MultiplierField.lean`);
* the multipliers of `(fourier)` on any measurable set where the symbol of the
  homogenised Laplacian is bounded below, the identity
  `∑_j (e^{-iθ_j} - 1) U_j = -1_S` they satisfy, and the fact that any compact
  set avoiding the origin — the complement of a ball in particular — is such a
  set (`OrientedLines/Analysis/CutoffMultiplier.lean`).

Together these give both identities of `(rep)` in the manuscript's own notation,
with `φ_i` the field of the constant multiplier and `v_i` that of the ball.

Still open in Layer E: the representation `(cutgen)`, which needs the stream
coefficients as a random plaquette field on cells, and Proposition 2.2.

## Layer F, as it stands

Layer F collects the deterministic estimates of Sections 2.2 and 4 that the
cell machinery already supports. Proved, compiled and free of `sorry`:

* the plaquette expansion preceding `(divform)`: on two gradients the cross term
  of the stream form is the difference of the corner products of the manuscript
  (`OrientedLines/Discrete/DivForm.lean`);
* the variational core of Lemma 4.3: the pairing `⟨T Z, S T Z'⟩` loses its
  stream terms by skew-symmetry, is `p · q` for admissible pairs with
  complementary data, and gives `𝓔(Z) + 𝓔(W) ≥ 2 p · q` together with the exact
  identity `(pairen)` for the gap (`OrientedLines/Discrete/PairBound.lean`);
* the case `B = I` of `(matlower)`, from `(dual)` and the Cauchy–Schwarz
  inequality for the coarse-grained form (`OrientedLines/Discrete/Dual.lean`).

## Layer G, as it stands

Layer G is the interface between the cell machinery and the probability space,
which Sections 2.4 and 3 need in order to take expectations. Proved, compiled
and free of `sorry`:

* the coarse-grained quadratic form of a cell is measurable in the plaquette
  coefficients: the coefficients enter the stream operator through an explicit
  finite sum, and the infimum over the admissible pairs is attained along a
  countable dense family, because the energy is a quadratic polynomial in the
  coordinates of a basis of the variations;
* the constant trial bounds it above, so it is integrable whenever the
  coefficients are square integrable — the manuscript's verification that the
  expectations of Proposition 2.2 are finite — and the pure flux trial gives
  `q · σ_*⁻¹(U) q ≤ ν⁻¹ |q|²`;
* the expected matrix `𝐄 𝐀(U)` is a symmetric positive semidefinite bilinear
  form on the data (`OrientedLines/Discrete/Measurability.lean`);
* the mechanism of the symmetry arguments: a linear bijection of edge pairs
  that matches the admissible pairs and preserves the energies identifies the
  coarse-grained forms. Reversing the stream and the flux datum together leaves
  the form unchanged, so the expected mixed blocks vanish when the law of the
  environment is preserved by a reversal of the stream;
* a critical admissible pair is the minimiser, which gives the pure flux block
  exactly in a free direction (`OrientedLines/Discrete/Symmetry.lean`).

Still open in Layer G: the measurability of the dual form `A_*(U)`, which the
same countable-dense argument should give through `(freevar)`; the reflection
and permutation symmetries of the lattice and of the line environments; and the
bound `𝐛_R ≥ σ_hom`, which needs Jensen for matrix inversion.

## Layer H, as it stands

Layer H closes the expectation side of Proposition 2.2 and opens Section 3.
Proved, compiled and free of `sorry`:

* the Legendre transform writes the value of a positive definite form at the
  representative of a functional as a supremum of affine-quadratic functions,
  attained at the representative; for the coarse-grained form this is `A(U)⁻¹`,
  so the dual form is measurable in the plaquette coefficients by the same
  countable-dense argument as the form itself, and integrable because it is
  dominated by it;
* taking expectations in `(dual)` gives `𝐄 S 𝐀(U)⁻¹ S ≤ 𝐄 𝐀(U)`;
* Jensen's inequality for matrix inversion, `(𝐄 𝐀)⁻¹ ≤ 𝐄 𝐀⁻¹`, because a
  supremum of expectations is at most the expectation of the supremum — the
  operator convexity the manuscript appeals to is not needed, and is not in
  Mathlib;
* the two together give the expected matrix the duality property
  `𝐄 𝐀 ≥ S (𝐄 𝐀)⁻¹ S`, and testing it at the single datum `c⁻¹ S P` turns an
  upper bound `𝐄 𝐀 ≤ c I` into the lower bound `𝐄 𝐀 ≥ c⁻¹ I`, the case of
  `(matlower)` the manuscript applies
  (`OrientedLines/Discrete/Measurability.lean`);
* the line variables are independent, the environment being a product measure
  over the lines, so a finite line sum is sub-Gaussian with the sum of the
  squared coefficients, by Hoeffding's lemma, and satisfies the Gaussian tail
  bound (`OrientedLines/Model/SubGaussian.lean`).

Since then the symmetries themselves have been proved: reflection in an axis
and permutation of the axes preserve the law of the line environments, with
their action on the drift (`OrientedLines/Model/Reflection.lean`,
`OrientedLines/Model/LineSymmetry.lean`); the exponential bound passes to
square-summable arrays by Fatou, and the moment bounds of `(signmom)` follow
(`OrientedLines/Model/SubGaussian.lean`,
`OrientedLines/Analysis/SubgaussianMoments.lean`); and the transfer mechanism
of Layer G now has its conclusion, the shape `(canon)`
(`OrientedLines/Analysis/CanonicalForm.lean`), together with the nonnegativity
of the defect `δ_R` of `(delta)` that Proposition 2.2 closes with
(`OrientedLines/Analysis/TraceDefect.lean`).

Still open in Layer H: the transfer of those symmetries through `κ_R`, which is
the one step of Proposition 2.2 that is about the model rather than about forms
or matrices; see the next section for Sections 4 to 6.

## Sections 4 to 6, as they stand

The three later sections are not formalised as wholes. What is proved of them
are the steps that carry no estimate, or that are self-contained analysis;
each is compiled and free of `sorry`. The status table of `README.md` says
which result each belongs to.

Of Section 2.2 and Section 2.4, which Sections 4 and 5 rest on:

* the coefficient collection behind `(divform)` on the full lattice, the proof
  that the operator of the plaquette sum *is* the manuscript's `(stream)`, the
  representation `(cutgen)` and the first identity of `(rep)`
  (`OrientedLines/Discrete/StreamDivergence.lean`);
* summation by parts, and the display `(proj)` of Lemma 4.4: the stream of a
  gradient pairs with another gradient leaving only the drift (the same file);
* the constant trial bound of Proposition 2.2 and its pure-flux case
  (`OrientedLines/Discrete/TrialBound.lean`).

Of Section 4:

* the spectrum of Step 1 of Proposition 4.1: the half-shifted cosine satisfies
  the Neumann condition at both ends with no condition on the frequency, the
  discrete Laplacian multiplies it by `4 sin²(π n / 2N)`, and the product over
  the coordinates is an eigenfunction of the weighted Laplacian
  (`OrientedLines/Analysis/NeumannCosine.lean`);
* the closing steps of Lemma 4.5: polarisation on the coordinate data and
  their pairwise sums bounds every entry, and hence the form
  (`OrientedLines/Analysis/Polarisation.lean`); and the case `B = I` of
  `(matlower)`, which turns `M ≤ (1+ε)I` into `‖M - I‖ ≤ ε`
  (`OrientedLines/Analysis/MatrixLower.lean`);
* the change of normalisation `(renorm)` of Lemma 4.6, in both forms, the
  expansion of `(1+b)⁻¹`, and the sum of the two transverse integrals of
  Lemma 4.7 (`OrientedLines/Analysis/Renormalisation.lean`).
* the integral computations of Lemma 4.7 in full: the elementary integral
  `∫₀^{2π} dt/(a cos²t + b sin²t) = 2π/√(ab)` by way of the Poisson integral
  formula and a doubling of the angle, and both transverse integrals by
  differentiation under the integral sign
  (`OrientedLines/Analysis/TrigIntegral.lean`);
* the two elementary steps of Lemma 4.10 and the power integral that closes
  its Step 3 (`OrientedLines/Analysis/Iteration.lean`), the dyadic sums that
  Sections 4.1 and 4.3 use (`OrientedLines/Analysis/DyadicSums.lean`), the
  comparison of rates `(ratecomp)` (`OrientedLines/Analysis/RateComparison.lean`)
  and the closing contraction (`OrientedLines/Analysis/Contraction.lean`);
* the deterministic half of `(prodosc)`
  (`OrientedLines/Analysis/ProductOscillation.lean`), and Cauchy–Schwarz for
  the Bochner integral (`OrientedLines/Analysis/IntegralCauchySchwarz.lean`),
  with Jensen for a time integral in the same file;
* both steps of `(potprod)` from `(pot)`
  (`OrientedLines/Analysis/PotentialProduct.lean`);
* the second half of `(bdry)` from the first, by Minkowski over the bands
  (`OrientedLines/Analysis/MinkowskiEnvironment.lean`);
* the splitting of a weighted pairing into mean and centred parts, the
  weighted Cauchy–Schwarz and the division that close Step 1 of
  Proposition 4.1 (`OrientedLines/Discrete/MeanSplit.lean`);
* the inverse of a shear and the nilpotency of `L_b` behind `(Lb)` and
  `(perturb)` (`OrientedLines/Analysis/ShearStability.lean`).
* the algebra of Step 1 of Proposition 3.1: the perturbing operator `D`, the identity
  `⟨Y,D''Y⟩ = 2‖L_bY‖²`, the bound on `D(s)Y` and the resolvent identity
  (`OrientedLines/Analysis/PerturbationCalculus.lean`);
* the trial expansion `(trial)`, the oscillation of a character behind `(oscerr)`, and
  Young's inequality, the step before `(matbounds)`
  (`OrientedLines/Analysis/Oscillation.lean`);
* the Taylor coefficients of `(profiles)` (`OrientedLines/Analysis/Profiles.lean`);
* the reference matrix `(refmat)`: its flux block is the exact reciprocal of its gradient
  block, and its trace defect `d·b²/(1+b)` is the first error term of `(referr)` in each
  case (`OrientedLines/Analysis/ReferenceMatrix.lean`);
* the two multipliers of `(gauge)` and the squaring step of `(gauge2)`
  (`OrientedLines/Analysis/GaugeChange.lean`);
* of Lemma 4.11: the right half-plane is preserved by inversion, with the two comparisons
  the coercivity and boundedness of the complex rate form reduce to
  (`OrientedLines/Analysis/ComplexRate.lean`);
* of Lemma 4.10: the absorption of a lower power, the two-sided bound `(iterate)` gives for
  `s̄^{3/2}`, and the limit `(asym)` that follows along a sequence whose `log R` tends to
  infinity (`OrientedLines/Analysis/Iteration.lean`).

Of Section 5:

* the discrete Sobolev inequality that Step 3 of Proposition 5.1 feeds to the
  Moser iteration, in both forms: the Gagliardo–Nirenberg form on a box of
  `ℤ³`, from the three-dimensional Loomis–Whitney inequality and the line
  bound, and the `L⁶` form `∑|f|⁶ ≤ 4096 ∏ᵢ ∑|∇ᵢf|²` that follows by applying
  it to `f⁴` (`OrientedLines/Analysis/LoomisWhitney.lean`);
* the two identities behind the derivative of a quadratic minimum, which is how
  the same step reaches the response quantities
  (`OrientedLines/Analysis/QuadraticPerturbation.lean`);
* of Proposition 5.3: the transport identity its proof verifies by collecting
  the endpoints of each edge
  (`OrientedLines/Discrete/TransportPairing.lean`), and the maximum principle
  and the positive definiteness of the symmetric Dirichlet form that its first
  paragraph uses (`OrientedLines/Discrete/MaximumPrinciple.lean`).
* the curl identity behind `(comm)`, that the second differences of a function
  commute, with the two shapes of bound the face sum is then read off by
  Cauchy–Schwarz (`OrientedLines/Discrete/Commutator.lean`);
* the deterministic half of `(grad4)`
  (`OrientedLines/Analysis/FourthPower.lean`).
* the Gagliardo–Nirenberg inequality without boundary conditions: the Loomis–Whitney step
  needs only three nonnegative line bounds, and the line bound that replaces vanishing
  endpoints by the mean plus the variation supplies them
  (`OrientedLines/Analysis/LoomisWhitney.lean`);
* the split of `(qdef)` into the vertex function of `|F|²` and a divergence, and the drift
  of `(envgen)` written as a divergence, which is `(cross)` and the second current of
  `(equation)` (`OrientedLines/Discrete/BracketSplit.lean`).

Of Section 6:

* the three summability checks of Lemma 6.1
  (`OrientedLines/Analysis/Summability.lean`);
* the quadratic and cross variations of a discrete martingale, with the
  polarisation `(cross)` uses
  (`OrientedLines/Martingale/QuadraticVariation.lean`);
* the drift identity behind the forward-backward decomposition `(fb)`
  (`OrientedLines/Model/ForwardBackward.lean`);
* of Section 6.3: the transverse symbol of `(onevar)`, its two-sided
  comparison with `|ξ|²` on the torus, the quartic cost of replacing it by
  `|ξ|²/2`, the radial integral that produces `log R`, and the arithmetic
  giving the constant `2/π` (`OrientedLines/Analysis/TransverseSymbol.lean`).
* the resolvent splitting of `(maxadd)`, with the Dirichlet-form identity that names its
  second term (`OrientedLines/Analysis/ResolventSplit.lean`);
* the symmetric part of the generator, `G + G* = -2νH` of `(envgen)` at `ν = 1`, and the
  split `(linesv)` of the rates (`OrientedLines/Model/SymmetricPart.lean`).
* the union bound of `(spmax)` and `(onespmax)`, the two-sided tail it is applied to,
  Chebyshev at a fixed moment, and the step `(exitbound)` takes
  (`OrientedLines/Analysis/UnionBound.lean`);
* the step from `(asym)` to `(covlim)`, with the two constants of `Σ` it produces, and the
  second relation of `(scales)` (`OrientedLines/Analysis/Covariance.lean`).

Still open in these sections: every statement that carries an estimate, which
is to say Propositions 4.1, 4.2, 4.9, 5.1 to 5.3, Lemmas 4.3 to 4.8, 4.10,
4.11, 6.1 and 6.2 as stated; the transfer of the symmetries through `κ_R` in
Proposition 2.2; and the interpolation of Proposition 3.1 and the concentration
statement of Proposition 3.2.
