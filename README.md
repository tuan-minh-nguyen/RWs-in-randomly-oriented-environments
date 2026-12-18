# Superdiffusive invariance principles for the three-dimensional Manhattan walk and Matheron–de Marsily model

Lean formalisation of Theorem 1.1 of the manuscript
*Superdiffusive invariance principles for the three-dimensional Manhattan walk
and Matheron–de Marsily model* by
[Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/).

[LaTeX](paper/main.tex) · [PDF](paper/main.pdf)

## Model

Fix $d_{\rm fix}\in\{1,2,3\}$ and let $e_1,e_2,e_3$ be the standard basis of
$\mathbb R^3$. For $i\le d_{\rm fix}$, every line of $\mathbb Z^3$ in direction
$e_i$ carries an independent Rademacher orientation $\omega(x,i)\in\{-1,1\}$,
constant along that line; for $i>d_{\rm fix}$ we set $\omega(x,i)=0$. We write
$\mathbb P$ for the product law of these orientations and $\tau_x$ for the
translations, which preserve it.

For a fixed environment $\omega$, let $X$ be the continuous-time
nearest-neighbour Markov chain on $\mathbb Z^3$, started at the origin, with
generator

```math
(L_\omega f)(x)=\frac12\sum_{i=1}^3\big[(1+\omega(x,i))(f(x+e_i)-f(x))+(1-\omega(x,i))(f(x-e_i)-f(x))\big].
```

The total jump rate is three: at each jump the walker picks one of the three
axes uniformly, follows the orientation of the line through its position along
an oriented axis, and moves either way with equal probability along a free one.
Taking $d_{\rm fix}=1$ gives the three-dimensional Matheron–de Marsily model and
$d_{\rm fix}=3$ the randomly oriented Manhattan walk.

We denote the quenched law and expectation by $P_\omega$ and $E_\omega$, and
write $\mathbf P$ and $\mathbf E$ for the annealed ones.

## Theorem 1.1 — Quenched and annealed invariance principles

Let $B=(B_1,B_2,B_3)$ be standard Brownian motion in $\mathbb R^3$. For each
$d_{\rm fix}\in\{1,2,3\}$, for $\mathbb P$-almost every $\omega$, the following
convergences hold under $P_\omega$ as $T\to\infty$, in the space
$D([0,\infty),\mathbb R^3)$ with the Skorokhod $J_1$ topology:

```math
d_{\rm fix}=1:\quad\left(\frac{X_1(Tt)}{\sqrt{T\log T}},\frac{X_2(Tt)}{\sqrt T},\frac{X_3(Tt)}{\sqrt T}\right)_{t\ge0}\Rightarrow\left(\pi^{-1/2}B_1(t),B_2(t),B_3(t)\right)_{t\ge0},
```

```math
d_{\rm fix}=2:\quad\left(\frac{X_1(Tt)}{\sqrt{T(\log T)^{2/3}}},\frac{X_2(Tt)}{\sqrt{T(\log T)^{2/3}}},\frac{X_3(Tt)}{\sqrt T}\right)_{t\ge0}\Rightarrow\left(\left(\tfrac{3}{2\pi}\right)^{1/3}B_1(t),\left(\tfrac{3}{2\pi}\right)^{1/3}B_2(t),B_3(t)\right)_{t\ge0},
```

```math
d_{\rm fix}=3:\quad\left(\frac{X(Tt)}{\sqrt{T(\log T)^{1/2}}}\right)_{t\ge0}\Rightarrow\left(\left(\tfrac{2}{\pi}\right)^{1/4}B(t)\right)_{t\ge0}.
```

The same convergences hold under the annealed law $\mathbf P$. Moreover, in each
case, the annealed covariance matrix of the rescaled position at time one
converges to the covariance matrix of the corresponding Brownian limit.

## Verification

We use Lean 4.33.1 with the dependencies pinned in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

The statement of Theorem 1.1 is written in Lean, audited against the manuscript
and **frozen**: it is the single public declaration of
[`Frozen/InvariancePrinciple.lean`](Frozen/InvariancePrinciple.lean), bound by
[`frozen-manifest.json`](frozen-manifest.json) with state `DRAFT_SORRY`. The
statement is final and its bytes are hashed in the manifest; the proof does not
exist, and the body is the one authorised `by sorry`. Nothing in the library may
import it or name its export, so the hole cannot leak into a proof. The
library itself contains no `sorry`, no custom axiom and no `native_decide`:
every one of its constants uses only the three standard axioms of Lean.

For the correspondence with the manuscript see [docs/STATEMENT.md](docs/STATEMENT.md),
for what the freeze binds [docs/FROZEN.md](docs/FROZEN.md), and for the audits
[Audit/](Audit/). The work order comes from the manuscript's own proof
dependency graph, extracted from the source in
[docs/PROOF-GRAPH.md](docs/PROOF-GRAPH.md).

### Verification status

We write **Formalised** for a Lean proof under the stated mathematical
hypotheses, **Formalised in part** when some of the displays of a subsection are
proved and others are not, **Frozen, unproved** for the audited and frozen
statement of Theorem 1.1, and **Not formalised** when no Lean statement exists
yet. Supporting material is named where it exists; naming it is not a claim that
the result follows from it.

| Manuscript statement | Lean status |
| --- | --- |
| [Theorem 1.1 · Quenched and annealed invariance principles](paper/main.tex#L95) | **Frozen, unproved.** The statement is audited against the manuscript, approved by the author and frozen with the one authorised `by sorry`. [Statement](Frozen/InvariancePrinciple.lean) · [Correspondence](docs/STATEMENT.md) · [Source audit](Audit/InvariancePrinciple-audit.md) · [Statement audit](Audit/statement-audit-2026-12-17.md) |
| [Section 2.1 · Doubly stochastic random environments](paper/main.tex#L182) | **Formalised** for the line environments of the introduction. We verify the standing hypotheses — double stochasticity `(ds)`, the decomposition `(sv)`, ellipticity and centering `(ell)` and the divergence-free flow `(flow)` — and prove that the environment seen from the walker is stationary and ergodic, that its generator `(Ggen)` has the Dirichlet form `(dirform)` and the stated adjoint, and that the walk has mean zero at every time. [Hypotheses](OrientedLines/Model/StandingHypotheses.lean) · [Environment process](OrientedLines/Model/EnvironmentChain.lean) · [Dirichlet form](OrientedLines/Model/DirichletForm.lean) · [Ergodicity](OrientedLines/Model/Ergodicity.lean) · [Adjoint](OrientedLines/Model/AdjointGenerator.lean) · [Mean zero](OrientedLines/Model/WalkMean.lean) |
| [Section 2.2 · Discrete gradients and stream matrices](paper/main.tex#L225) | **Formalised in part.** On a rectangular cell we prove the weights `(weights)`, the duality $\langle\nabla f,F\rangle_U=\langle f,\nabla^*F\rangle_U$ `(adjoint)`, the product rule `(product)`, the face averages `(faceavg)` and the skew-symmetry of the stream form `(stream)`, together with the interior vertices, the solenoidal fields of a cell and the mean-zero gradient of a zero-boundary potential. Of the identification `(divform)` of the generator we prove its plaquette expansion: on two gradients the cross term of the stream form is the difference of the corner products of the manuscript, for arbitrary vertex functions and plaquette coefficients. The coefficient identity `(curl)`, the collection of the coefficients of `u(x)h(x±e_i)` and `(divform)` itself are not formalised. [Lean](OrientedLines/Discrete/Box.lean) · [Plaquette expansion](OrientedLines/Discrete/DivForm.lean) |
| [Section 2.3 · Coarse-grained matrices](paper/main.tex#L312) | **Formalised in part.** We prove that the variational problem `(energy)` has exactly one minimiser, that it depends linearly on the datum, and that the energy of an admissible pair exceeds the minimum by the energy of the difference. The coarse-grained matrix `A(U)` is built as the matrix of that bilinear form, indexed by `Fin d ⊕ Fin d`, with `P · A(U) P` the infimum in `(energy)`; we prove it symmetric and positive definite, the means `⟨∇u⟩_U = 0` and `⟨γ⟩_U = q` of the manuscript being what forces the datum to vanish. We prove `(psi)` and `(euler)`, including the divergence form in `U°` and the identification of the residual `σ⁻¹(γ - κF)` with the gradient of a potential of mean zero, which comes from `L²_sol,0(U)^⊥ = {∇f}` on the edge fields of the cell. We also prove that the manuscript's block operator sends the minimising pair to `(σF + κR, R)`, that this is orthogonal to the variations, that its means give the coarse-grained form — the first step of `(freevar)` — and the identity `⟨F, γ - κF⟩_U = p·q` with the last equality of `(Jid)`. We prove the dual variational formula `(freevar)`, with `A_*(U) = S A(U)⁻¹ S` built from the inverse of the coarse-grained form, and the comparison `(dual)`, `A_*(U) ≤ A(U)`. We prove `(Jid)`: the corrector `v* = ψ - p·x - u` lies in `A^*(U)`, it maximises the functional of `(Jdef)`, and its value there is `½P·A(U)P - p·q`. The blocks `𝐛(U)`, `σ_*⁻¹(U)` and the mixed block are defined with the decomposition of the form into them, and the two diagonal blocks are positive definite. The Legendre transform writes the inverse `A(U)⁻¹` as a supremum of affine-quadratic functions of a datum, so it too is measurable in the plaquette coefficients. Of the matrix comparison `(matlower)` we prove the case `B = I` that the manuscript applies: if `A(U) ≤ c I` then `A(U) ≥ c⁻¹ I`, from `(dual)` and the Cauchy–Schwarz inequality for `A(U)`. The general case is proved too. Since `‖B⁻¹‖` is the reciprocal of the smallest eigenvalue of `B`, we record the manuscript's hypothesis as a lower bound `B ≥ lam·I` and the error as `ε/lam²`, which is the same statement and needs no operator norm. The three ingredients are the Legendre lower bound `2⟨v,w⟩ − A w w ≤ v·A⁻¹v`, the order-reversing property of inversion, by the Legendre transform, and the perturbation bound `v·(A+εI)⁻¹v ≥ v·A⁻¹v − (ε/lam²)‖v‖²`, which is the Legendre lower bound at the representative of `v` for `A`. Conjugation by `S` is never formed: the value of `S X S` at `v` is that of `X` at `S v`. Symmetry of `B` turns out not to be needed and is not assumed. [Energy and minimiser](OrientedLines/Discrete/Energy.lean) · [Coarse-grained form](OrientedLines/Discrete/Coarse.lean) · [The matrix `A(U)`](OrientedLines/Discrete/CoarseMatrix.lean) · [Euler equations](OrientedLines/Discrete/Euler.lean) · [The potential of `(psi)`](OrientedLines/Discrete/Potential.lean) · [Block operator](OrientedLines/Discrete/BlockOperator.lean) · [Corrector](OrientedLines/Discrete/Corrector.lean) · [Duality](OrientedLines/Discrete/Dual.lean) · [`J^*`](OrientedLines/Discrete/JStar.lean) · [Quadratic minimisation](OrientedLines/Analysis/QuadraticMin.lean) · [`(matlower)`](OrientedLines/Analysis/MatrixLower.lean)|
| [Proposition 2.1 · Gluing over an aligned rectangular partition](paper/main.tex#L410) | **Formalised.** We prove the identity `(strict)` and the subadditivity `A(U) ≤ ∑_Q (\|Q\| / \|U\|) A(Q)` that follows from it, for the minimising pairs of the cells and of the partitioned cell. The final assertion is proved too: at a pure flux datum the first field of an admissible pair lies in `L²_pot,0(U)`, so a stream operator differing by one that carries that space into `L²_sol,0(U)` — which is what `∇*ℓ_U∇f = 0` says — shears the flux by an automorphism of the admissible pairs that leaves `γ − κ_U F`, and hence the energy, unchanged, so the block `σ_*^{-1}(U)` is the same. Antisymmetry of `ℓ_U` plays no part in the argument and is not assumed. [Gauge](OrientedLines/Discrete/StreamGauge.lean) · [Identity](OrientedLines/Discrete/GluingIdentity.lean) · [Partitions and weights](OrientedLines/Discrete/Partition.lean) · [Gluing the fields](OrientedLines/Discrete/Gluing.lean) |
| [Section 2.4 · Application to the line environments](paper/main.tex#L461) | **Formalised in part.** The line variables are proved to be an orthonormal family in `L²(ℙ)` — bounded, mean zero, square one, and independent across distinct lines — so a square-summable family of coefficients defines a random field by an isometry, and the covariance of two such fields is the inner product of their coefficients, which is how the manuscript computes them. On the other side of the expansion, the characters of the transverse torus are proved orthonormal in `L²` and the Fourier coefficients of a square-integrable multiplier are proved square summable by Bessel's inequality, so every square-integrable multiplier has a field, whose variance is at most the square of its `L²` norm. Translating the environment is proved to multiply the multiplier by the character of the translation, so a discrete derivative of a field is the field of the multiplier times `e^{iθ_j} - 1`; in particular `∇_i U_{i,j} = 0`, the second identity of `(rep)`. The multipliers `U_{i,j}` of `(fourier)` are constructed on any measurable set where the symbol `∑_{ℓ≠i} σ_ℓℓ \|1 - e^{iθ_ℓ}\|²` is bounded below, and the first identity of `(rep)`, `∑_{j≠i} ∇*_j U_{i,j} = -(φ_i - v_i)`, is proved for them. Any compact set avoiding the origin is such a set, since the symbol is continuous and vanishes only at the origin, and the cut-off of the manuscript — the complement of a ball around the origin — is one of them. The representation `(cutgen)` is not formalised. [Line variables](OrientedLines/Model/LineVariables.lean) · [Torus characters](OrientedLines/Analysis/TorusFourier.lean) · [Multiplier fields](OrientedLines/Model/MultiplierField.lean) · [Cut-off multipliers](OrientedLines/Analysis/CutoffMultiplier.lean) · [Covariance of the drifts](OrientedLines/Model/DriftCovariance.lean) |
| [Proposition 2.2 · Coarse-grained matrices of the line environments](paper/main.tex#L521) | **Not formalised.** The line environments it is stated for, and the orthonormal family its fields are built from, are formalised above. Its first step is formalised: the coarse-grained quadratic form of a cell is measurable in the plaquette coefficients, the constant trial bounds it above, and it is integrable as soon as the coefficients are square integrable, which is the manuscript's verification that the expectations are finite. The expected matrix `𝐄 𝐀(U)` is then defined, and proved symmetric, bilinear and positive semidefinite. The symmetry arguments of the proof are formalised through their common mechanism — a linear bijection of edge pairs matching the admissible pairs and preserving the energies identifies the coarse-grained forms — and the last step is carried out: if the law of the environment is preserved by a map reversing the stream, the expected mixed blocks vanish. The model half of the symmetry arguments is proved. Reflection in an axis acts on the environment by permuting the lines of each oriented axis, through the involution it induces on the transverse plane, and reversing the orientations of the lines that run along the reflected axis; being the composition of a reindexing and an axis flip, each of which preserves `ℙ`, it preserves `ℙ`, and it acts on the drift field as the reflection of the lattice. Permuting the axes preserves `ℙ` too, and acts on the drift field as the permutation of the lattice; that one is proved through a reading of `ℙ` worth naming on its own — the orientations being independent and fair, one for each line, `ℙ` is the fair product measure over the lines, so every permutation of the lines and every reversal of a chosen set of them preserves it, which covers all the symmetries the proposition uses. Reversing every line orientation is an involution of the environment that preserves `ℙ` — the fair law on one orientation is invariant under negation and the orientations are independent — and negates every line variable and the drift field; so a function the reversal negates has expectation zero, which is how the manuscript concludes. The free-direction computation is formalised deterministically: a critical admissible pair is the minimiser, so when the constant flux is orthogonal to the solenoidal fields and its stream has no potential component, the pure flux block is `⟨q, σ⁻¹ q⟩_U`. Both of those conditions are then discharged from the structure of the problem, for a coefficient field constant in each direction. The first is not an assumption at all: a constant edge field is itself a gradient, of `x ↦ ∑_i a_i x_i`, and `L²_sol,0(U)` is orthogonal to every gradient by definition. The second follows, by the skewness of the stream, as soon as the stream of the constant field is itself solenoidal, which is exactly the manuscript's `∇*κ_R e_j = 0`; and that identity is proved for the model: a free axis carries no lines, so a free column of the stream coefficients has no transposed entry and reduces to `−2 U_{i,j}`, every entry of which is a field of its own axis `i` and so is killed by `∇*_i`. The cell side asks only that the stream of the constant field be orthogonal to the gradients of the zero-boundary potentials — `∇*κ_R e_j = 0` in the interior, nothing on the boundary, where the potentials vanish. What is still missing between the two pieces is the identification of the finite-cell plaquette field `κ_R` with the multipliers `U_{i,j}`, the model and the cell being built separately; its elementary half is in place, the dictionary sending a function `g` of the environment to the lattice field `x ↦ g(τ_x ω)` and `∇_i` to the lattice difference in direction `i`. Through it the two sides meet: a column whose entries are stationary fields of functions killed by `∇_i` in their own direction is constant along that direction, and since the weight `w_U(x,i)` is a product over the directions other than `i` and so does not see the `i`-th coordinate, the two terms of `∇*` cancel at every interior vertex, which gives the condition the cell asks for. The identities of §2.4 are identities in `L²(ℙ)`, so they come as almost everywhere statements, and the argument is carried out in that form too: the lattice is countable and `ℙ` is translation invariant, so the exceptional sets of all the sites together are still null, and for almost every environment the column is constant along its direction at every site at once. The passage from the `L²` classes themselves is made as well: a class killed by `∇_i^*` has a real pointwise representative killed by it almost everywhere, and the real parts of a column of such classes give, for almost every environment, an edge field orthogonal to every zero-boundary gradient. Constancy is asked only at the interior vertices, which is what a stream can satisfy: off the edges of the cell the stream of a field vanishes, so the two sides would not agree there. The plaquette bookkeeping is carried out, so the cell side is complete. The stream of a constant field at an edge `(x,i)` collapses to the plaquettes carrying that edge, four families pinned by the base point and one of the two directions; near an interior vertex every such plaquette lies in the cell, so the four index sets are just the directions above or below `i`; and the plaquette weight of `(y,k,l)` is a product over the directions other than `k` and `l`, so shifting the base point back along one of the plaquette's own directions leaves it unchanged. The stream of a constant field therefore does not change along the edge's own direction, as soon as the entries it meets do not, and that is `∇*κ_R e_j = 0`. The two sides are then joined: for a plaquette field whose entries are stationary fields of functions of the environment killed by `∇*` in the direction they are paired with — which is what the free columns of `(rep)` supply — the coarse-grained form at the pure flux datum is `⟨q, σ⁻¹q⟩_U` for almost every environment, which is `σ_{R,*}⁻¹(U) e_j = ν⁻¹ e_j`. The coefficients of `(fourier)`, `κ_{kl} = 2(U_{l,k} − U_{k,l})`, are then built from real pointwise representatives of the multipliers — which are left as data, subject only to `∇_i* U_{i,j} = 0` — and the identity is proved for them: for a pure flux datum supported in the free directions, `σ_{R,*}⁻¹(U)e_j = ν⁻¹e_j` for almost every environment. A free axis carries no lines, so in a free column only the transposed entry survives and the whole column is killed by the adjoint derivative in its own axis, which is what the cell asks for. Taking expectations in `(dual)` gives `𝐄 S 𝐀(U)⁻¹ S ≤ 𝐄 𝐀(U)`, and Jensen's inequality for matrix inversion — proved from the Legendre transform, a supremum of expectations being at most the expectation of the supremum, rather than from operator convexity — gives `(𝐄 𝐀)⁻¹ ≤ 𝐄 𝐀⁻¹`. Together they give the expected matrix the duality property `𝐄 𝐀 ≥ S (𝐄 𝐀)⁻¹ S`, and feeding that into `(matlower)` turns an upper bound `𝐄 𝐀 ≤ c I` into the lower bound `𝐄 𝐀 ≥ c⁻¹ I`. The expected matrix is bundled as a bilinear form on the data, and the linear algebra of the reflection and permutation arguments is proved: a symmetric form invariant under the reflection of one coordinate has no entries off the diagonal in it, and one invariant under a permutation exchanging two coordinates has equal diagonal entries there. That those invariances hold for the line environments — the model half of the argument — is not formalised. [Measurability](OrientedLines/Discrete/Measurability.lean) · [Free directions](OrientedLines/Discrete/FreeDirection.lean) · [Multipliers](OrientedLines/Model/MultiplierField.lean) · [Stationary fields](OrientedLines/Model/StationaryField.lean) · [Reversal](OrientedLines/Model/Reversal.lean) · [Reflection](OrientedLines/Model/Reflection.lean) · [Line symmetries](OrientedLines/Model/LineSymmetry.lean) · [Stream coefficients](OrientedLines/Model/StreamCoefficients.lean) |
| [Proposition 3.1 · Joint moment comparison](paper/main.tex#L627) | **Formalised in part.** The estimate `(ibp)` that drives the interpolation of Step 2, `\|𝐄[ξ a(ξ)] − 𝐄[ξ²]𝐄[a′(ξ)]\| ≤ (2/3)𝐄[ξ⁴]‖a‴‖∞`, is proved for a variable supported in `[−1,1]` whose first and third moments vanish, which is what the manuscript's symmetry supplies, and specialised to a line variable, whose second and fourth moments are one. Its two ingredients are proved: a two-sided Taylor bound about an interior point, Mathlib having only the expansion about an endpoint, and `(𝐄ξ²)² ≤ 𝐄ξ⁴`, both asking for the derivatives on `[−1,1]` alone, as the manuscript's `C³([−1,1])` does; a function continuous there is integrable against a variable supported there, which is what the estimate needs of it. The differentiation of the cell energy in Step 1, the interpolation itself and the quadratic response quantities of Step 3 are not formalised. [Lean](OrientedLines/Analysis/ReplacementStep.lean), [Taylor](OrientedLines/Analysis/TaylorBound.lean) |
| [Proposition 3.2 · Concentration on rectangles](paper/main.tex#L737) | **Formalised in part.** The line variables are proved independent, the environment being a product measure over the lines, and the exponential bound of `(signmom)`, `𝐄 e^{t ∑ a_b ξ_b} ≤ e^{t² ∑ a_b² / 2}`, is proved for a finite array from Hoeffding's lemma, with the Gaussian tail bound it gives by Chernoff's inequality. The bound is proved to pass to an almost sure limit of finite line sums, by Fatou's lemma, which is the step by which the manuscript reaches the square-summable arrays, and the field of a square-summable array is proved to be such a limit, by convergence in measure along its partial sums, so that the field itself is proved sub-Gaussian with its squared `ℓ²` norm as the constant. The same argument bounds the moments of the maximum of finitely many sub-Gaussian variables — the exponential of the maximum is at most the sum of the exponentials, so their number enters only as a factor in front — which is the second bound of `(rough)`, obtained in the manuscript by a union bound. The moment bounds of `(signmom)`, `\mathbf{E}|X|^k ≤ C_k (∑ a_b²)^{k/2}`, are derived from it with the explicit constant `C_k = 2√e·k!`, by bounding a power with a term of the exponential series; the concentration statement itself is not formalised. One further step of its proof is: the restriction of the line variables changes the problem, in the transformed coordinates, by `I + B` with `B² = 0`, and the display `(stable)` converts a bound on `‖B‖` into one on the change of the minimiser. That step is pure linear algebra on an inner product space and is proved — the Euler equation says the restricted minimiser pairs with `Tv` as the original does with `v`, and testing at `v = z` with `T⁻¹ = I − B`, which is where `B² = 0` enters, gives `‖z‖ ≤ (1+‖B‖)²(2‖B‖+‖B‖²)‖Y‖` and `‖T(Y+z) − Y‖ ≤ 3‖B‖(1+‖B‖)⁴‖Y‖`. [Lean](OrientedLines/Model/SubGaussian.lean), [moments](OrientedLines/Analysis/SubgaussianMoments.lean) · [`(stable)`](OrientedLines/Analysis/ShearStability.lean) |
| [Section 4.1 · Boundary estimates and changes of stream](paper/main.tex#L792) | **Formalised in part.** The antisymmetric face potential `B_{ij} = ∇_i(∇*∇)⁻¹V_j − ∇_j(∇*∇)⁻¹V_i` is proved to recover the field it is built from, `∑_j ∇*_j B_{ji} = V_i`, by the commutation of the difference operators, which is proved, and `∇*V = 0`. The inverse Laplacian is not formed: what the construction uses of it is exactly two identities — that `W_i = (∇*∇)⁻¹V_i` solves the Poisson equation, and that `∑_j ∇*_j W_j` vanishes, which is where `∇*V = 0` enters — so `W` is taken as data subject to those. The variance bound `ᴱ\|B\|² ≤ Cρ²σ_ρ²` by Parseval, the cutoff `η_ρ` and the finite-cell current are not formalised. [Lean](OrientedLines/Model/FacePotential.lean) |
| [Proposition 4.1 · A deterministic energy estimate](paper/main.tex#L841) | **Not formalised.** |
| [Proposition 4.2 · Comparison of two cutoffs](paper/main.tex#L966) | **Not formalised.** Proved jointly with Lemma 4.6 by induction. |
| [Lemma 4.3 · Bounds for the minimizing potentials](paper/main.tex#L980) | **Formalised in part.** Its variational core is proved on any cell: the pairing `⟨T Z, S T Z'⟩` loses its stream terms by the skew-symmetry of `κ_U`, it is `p · q` for admissible pairs with pure gradient and pure flux data, and expanding `‖T Z - S T Z'‖² ≥ 0` gives the manuscript's `𝓔(Z_i) + 𝓔(W_i) ≥ 2`, here as `2 p · q ≤ P·A(U)P + Q·A(U)Q` for the two data. The exact identity `(pairen)`, which measures the gap in that comparison, is proved as well. The maximum principle it then applies is proved, in the weak form it uses: if the jump operator `∑_i [c_i(x)(h(x+e_i)−h(x)) + c_i⁻(x)(h(x−e_i)−h(x))]` with nonnegative coefficients is nonnegative at every interior vertex, and one coefficient is strictly positive, then `h` attains its maximum over the cell at a vertex that is not interior. Neither connectivity nor induction is needed: among the maximisers take one whose coordinate in that direction is largest; were it interior, every term would be nonpositive while their sum is nonnegative, so each would vanish, and the strictly positive coefficient would carry the maximum one step further. The minimum principle follows for `−h`, and together they give the two-sided bound `‖h‖_∞ ≤ max over the non-interior vertices` for a solution, which is the form the manuscript uses. A balanced operator annihilates the affine functions, so the bound also holds after subtracting one — the manuscript's "after subtraction of the affine value at a corner". The content of the zero-boundary Poincaré inequality it applies is one-dimensional and is proved: a sequence vanishing at one end satisfies `\|f(n)\|² ≤ N ∑_{t<N} \|f(t+1)−f(t)\|²` by telescoping and Cauchy–Schwarz, and the same summed along the line. It is then carried onto a cell: a sum over the vertices splits along the lines in a fixed direction, through the bijection with the lower face times the range of heights, and a potential vanishing outside the interior vanishes at the foot of every line, so `∑_x \|u(x)\|² ≤ R(R+1) ∑ \|∇_i u\|²` with `R` the side length in that direction. The orthogonality at the relaxed minimum that `(relaxen)` rests on is proved as well, and without describing the relaxed class: it is enough that the relaxed minimiser minimises along the line through it and the minimiser, which gives the Euler equation in that one direction, hence `𝓔(Z)` = `𝓔(Z̄)` + `𝓔(Z - Z̄)` and so `𝓔(Z - Z̄) ≤ 𝓔(Z) + 𝓔(W) - 2` whenever `𝓔(Z̄) + 𝓔(W) ≥ 2`. The relaxed class itself and the moment estimates are not formalised. [Lean](OrientedLines/Discrete/PairBound.lean) · [Maximum principle](OrientedLines/Discrete/MaximumPrinciple.lean) · [Poincaré](OrientedLines/Discrete/Poincare.lean) · [Relaxed minimum](OrientedLines/Discrete/RelaxedEnergy.lean) |
| [Lemma 4.4 · Comparison of the mean energies](paper/main.tex#L1023) | **Not formalised.** |
| [Lemma 4.5 · Moment estimates for the coarse-grained matrices](paper/main.tex#L1110) | **Not formalised.** |
| [Lemma 4.6 · Contraction between two cutoffs](paper/main.tex#L1134) | **Not formalised.** Proved jointly with Proposition 4.2 by induction. |
| [Lemma 4.7 · Reference fields for the added frequencies](paper/main.tex#L1171) | **Not formalised.** Uses no other result of the manuscript. |
| [Lemma 4.8 · Comparison with the reference matrix](paper/main.tex#L1245) | **Not formalised.** |
| [Proposition 4.9 · Spatial iteration and the original rate](paper/main.tex#L1355) | **Not formalised.** Proved jointly with Lemma 4.11 by induction. |
| [Lemma 4.10 · Iteration at large symmetric jump rates](paper/main.tex#L1365) | **Not formalised.** |
| [Lemma 4.11 · Comparison of symmetric jump rates](paper/main.tex#L1437) | **Not formalised.** Proved jointly with Proposition 4.9 by induction. |
| [Proposition 5.1 · Maximum estimates for the minimizing potentials](paper/main.tex#L1519) | **Formalised in part.** The elementary inequalities that drive the Moser iteration of Step 2 are proved for `W(z) = (z²+a²)^{1/2}`, `Φ = W^k` and `Ψ = ∫₀ᶻ W^{(k-2)/2}` with `a ≠ 0` and `k ≥ 2`: that `Φ″` lies between `k W^{k-2}` and `k² W^{k-2}`; the segment bound `|y-x| max(W(x),W(y))^{(k-2)/2} ≤ 8k |Ψ(y)-Ψ(x)|`, which comes from the `1`-Lipschitz property of `W` and Bernoulli’s inequality; and from these the difference inequalities `|Φ′(y)-Φ′(x)| ≤ k² max(W(x),W(y))^{(k-2)/2} |Ψ(y)-Ψ(x)|`, `|W(y)^{k/2}-W(x)^{k/2}| ≤ (k/2) |Ψ(y)-Ψ(x)|` and the two-sided convexity bound `(1024k)⁻¹ |Ψ(y)-Ψ(x)|² ≤ Φ(y)-Φ(x)-Φ′(x)(y-x) ≤ 8k³ |Ψ(y)-Ψ(x)|²`. The lower half of the last needs more than the segment bound, because the increment of `Ψ` can sit where the Taylor weight is small; we cut the interval into `≈ 16k` equal pieces and sum the bound `k |Ψ(v)-Ψ(u)|² ≤ Φ(y)-Φ(x)-Φ′(x)(y-x)` over them. On a finite state space we also prove the identity stationarity gives, `-∑ₓ m(x) Φ′(f(x)) Lf(x) = ∑_{x,y} m(x) c(x,y) [Φ(f(y))-Φ(f(x))-Φ′(f(x))(f(y)-f(x))]`, for rates whose weighted column sums vanish — so it applies to a difference of two generators as well — and, with the convexity bounds, that testing with `Φ′(f)` is between `(1024k)⁻¹` and `8k³` times the Dirichlet form of `Ψ(f)`, that the form of `W(f)^{k/2}` is at most `k²/4` times that of `Ψ(f)`, and the absorption step: if the rates of a second generator are at most `ε` times the symmetric edge weight `w(e) = m(x)c(x,y)+m(y)c(y,x)` and `32768 k⁴ ε ≤ 1`, half of the lower bound survives the perturbation. The edge sum that the source is tested against is bounded by Cauchy–Schwarz, `(∑_e w(e)|∇Φ′(f)(e)|)² ≤ k⁴ (∑_e w(e)[W(f(x))^{k-2}+W(f(y))^{k-2}]) ∑_e w(e)|∇Ψ(f)(e)|²`, using that the endpoint maximum raised to `k-2` is at most the sum of the two endpoint values; and the Young step that turns the tested inequality into a bound for the Dirichlet form is proved. We also prove the two pieces that close the iteration: that the factors `(C k^8)^{1/k}` along `k_j = 2·3^j` have product at most `1728 C^{3/4}`, however many steps are taken, because `∑_j 3^{-j}` and `∑_j j·3^{-j}` are summed in closed form; and that on a finite set whose weights are at least `δ` the maximum of `|f|` is at most `δ^{-1/k} (∑ m |f|^k)^{1/k}`. The joined Markov generator itself, the discrete Sobolev inequality and the moments over the environment are not formalised. |
| [Proposition 5.2 · Local energy identities](paper/main.tex#L1652) | **Not formalised.** |
| [Proposition 5.3 · The original generator and quadratic variation](paper/main.tex#L1756) | **Not formalised.** The operator $H$ on $L^2(\mathbb P)$, its resolvent and the duality it uses are formalised. [Operator and resolvent](OrientedLines/Model/LaplacianL2.lean) · [Gradients](OrientedLines/Model/DiscreteGradient.lean) |
| [Section 6.1 · Additive functionals of the environment process](paper/main.tex#L1831) | **Formalised in part.** We prove the resolvent estimates behind `(maxadd)` and, for the martingale bound `(curtail)`, Freedman's inequality for a bounded martingale on the event that its predictable bracket stays below a threshold, and the corresponding running-maximum bound. The forward and backward decomposition `(fb)` is not formalised. [Resolvent](OrientedLines/Model/LaplacianL2.lean) · [Freedman](OrientedLines/Martingale/BoundedFreedmanExponential.lean) · [Running maximum](OrientedLines/Martingale/BoundedFreedmanRunningMaximum.lean) |
| [Lemma 6.1 · Occupation estimates](paper/main.tex#L1938) | **Not formalised.** |
| [Lemma 6.2 · Quadratic variation and martingale jumps](paper/main.tex#L1979) | **Not formalised.** The martingale functional central limit theorem it feeds is formalised; see below. |

### External inputs

The manuscript's proofs cite two results from the literature. Both are **proved
in Lean** in this repository rather than assumed, so the formalisation will not
rest on them as hypotheses.

| Input | Reference | Form proved in Lean |
| --- | --- | --- |
| Martingale functional central limit theorem | Whitt, *Proofs of the martingale FCLT*, Probab. Surv. **4** (2007), Theorem 2.1(ii); cited at [main.tex#L1891](paper/main.tex#L1891) and [#L2042](paper/main.tex#L2042) | For a triangular array of martingale differences with the pointwise variance condition and the Lindeberg condition, the linear interpolations converge in distribution to a Brownian motion; the joint limit follows by the Cramér–Wold step. [Scalar FCLT](OrientedLines/Whitt/FunctionalCLT.lean) · [Joint limit](OrientedLines/Whitt/Joint.lean) · [Tightness](OrientedLines/Whitt/ContinuousTightness.lean) |
| Freedman's inequality | Freedman, cited at [main.tex#L1865](paper/main.tex#L1865) | For a martingale from zero with increments at most $b$ and a predictable nondecreasing dominator $V$ of its conditional variances, $P(\lvert M_n\rvert\ge t,\ V_n\le v)\le2\exp(-t^2/(2(v+bt/3)))$. [Lean](OrientedLines/Martingale/BoundedFreedmanExponential.lean) |

Standard Brownian motion in $\mathbb R^3$ is also **constructed** in Lean rather
than assumed, so the frozen statement is not vacuous: see
[`nonempty_standardBrownianModel`](OrientedLines/Model/BrownianExistence.lean)
and the Kolmogorov extension and continuity arguments in
[OrientedLines/Brownian/](OrientedLines/Brownian/).

### Reproducing the checks

With the pinned Lean toolchain installed, we run the following commands from the
repository root.

```bash
lake exe cache get
lake build
bash scripts/check_all.sh
```

`lake build` builds the library, which is sorry-free; the frozen statement is
not a default target. `scripts/check_all.sh` builds both, then runs every guard:

```text
lake build                              the library, with no errors and no warnings
lake build Frozen                       the frozen statement, with its one expected warning
                                        no placeholder anywhere in the library
scripts/check_frozen_statement.py       the frozen bytes, the one allowed body, and the quarantine
scripts/test_frozen_statement_guard.sh  ten mutations of the frozen file, each of which must be caught
scripts/check_definition_drift.py       the definitions the frozen statement reaches, by hash
scripts/build_proof_graph.py            the proof graph against the manuscript
scripts/check_library_root.py           every module reachable from the library root
                                        an axiom scan over the whole library
```

The axiom scan is the gate against an unnoticed `sorry`: it imports the library
in a fresh process and reports every constant whose closure uses an axiom other
than `propext`, `Classical.choice` and `Quot.sound`.

## Repository layout

| | |
| --- | --- |
| `paper/` | the manuscript, `main.tex` and `main.pdf` |
| `OrientedLines/` | the Lean library: the model, the environment process, the discrete calculus, and the Skorokhod, martingale and Brownian layers |
| `Frozen/` | the frozen statement of Theorem 1.1 and its quarantined provider |
| `Audit/` | the independent audits of the statement |
| `docs/` | the statement and its correspondence, the plan, the proof graph, the freeze, the reuse record and the build baseline |
| `scripts/` | the guards, and `check_all.sh` to run them all |

Parts of the Skorokhod, martingale and Brownian layers are reused from
[RWs-in-square-ice](https://github.com/tuan-minh-nguyen/RWs-in-square-ice);
[docs/REUSE.md](docs/REUSE.md) records what came from there and what was
rewritten.

## Licence

Apache-2.0; see [LICENSE](LICENSE) and
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
