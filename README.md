# Superdiffusive invariance principles for the three-dimensional Manhattan walk and Matheron–de Marsily model

Lean formalisation of Theorem 1.1 of the manuscript
*Superdiffusive invariance principles for the three-dimensional Manhattan walk
and Matheron–de Marsily model* by
[Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/).

[LaTeX](paper/main.tex) · [PDF](paper/main.pdf)

## Model

Fix $d_{\rm fix}\in\lbrace1,2,3\rbrace$ and let $e_1,e_2,e_3$ be the standard basis of
$\mathbb R^3$. For $i\le d_{\rm fix}$, every line of $\mathbb Z^3$ in direction
$e_i$ carries an independent Rademacher orientation $\omega(x,i)\in\lbrace-1,1\rbrace$,
constant along that line; for $i\gt d_{\rm fix}$ we set $\omega(x,i)=0$. We write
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
$d_{\rm fix}\in\lbrace1,2,3\rbrace$, for $\mathbb P$-almost every $\omega$, the following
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
statement and its bytes are unchanged. The declaration for all three regimes
still has the one authorised `by sorry`. The one-direction instance is proved
separately in the library. Nothing in the library may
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
| [Theorem 1.1 · Quenched and annealed invariance principles](paper/main.tex#L95) | **One direction formalised; two and three remain open in Lean.** The combined statement is frozen with the one authorised `by sorry`. [One-direction theorem](OrientedLines/Model/OneDirectionTheorem.lean) · [Statement](Frozen/InvariancePrinciple.lean) · [Correspondence](docs/STATEMENT.md) · [Source audit](Audit/InvariancePrinciple-audit.md) · [Statement audit](Audit/statement-audit-2026-12-17.md) |
| [Section 2.1 · Doubly stochastic random environments](paper/main.tex#L182) | **Formalised** for the line environments. The standing hypotheses (ds), (sv), (ell) and (flow) are verified; the environment seen from the walker is stationary and ergodic, its generator (Ggen) has the Dirichlet form (dirform) and the stated adjoint, and the walk has mean zero at every time. [Hypotheses](OrientedLines/Model/StandingHypotheses.lean) · [Environment process](OrientedLines/Model/EnvironmentChain.lean) · [Dirichlet form](OrientedLines/Model/DirichletForm.lean) · [Ergodicity](OrientedLines/Model/Ergodicity.lean) · [Adjoint](OrientedLines/Model/AdjointGenerator.lean) · [Mean zero](OrientedLines/Model/WalkMean.lean) |
| [Section 2.2 · Discrete gradients and stream matrices](paper/main.tex#L225) | **Formalised for the line environments.** On a cell: the weights (weights), the duality $\langle\nabla f,F\rangle_U=\langle f,\nabla^{\ast}F\rangle_U$, the product rule (product), the face averages (faceavg) and the skew-symmetry of the stream form (stream). Of (divform) the plaquette expansion is proved, and so is the collection of the coefficients of $u(x)h(x\pm e_i)$ on the full lattice: the terms at the far corners cancel in pairs under the antisymmetry of $\kappa$, and what is left collects into the differences $\sum_j[\kappa_{ij}(x)-\kappa_{ij}(x-e_j)]$ that (curl) names, so with (curl) as a hypothesis the divergence of the stream of a gradient is the manuscript’s $\nabla^{\ast}\kappa\nabla h(x)=-2\sum_k v_k(\tau_x\omega)[h(x+k)-h(x)]$. That the operator used is the one of (stream) is proved, not assumed: for an edge field of finite support, pairing with it gives the manuscript’s plaquette sum over the plaquettes $(x,i,j)$ with $i\lt j$. For the actual line environments the full stream is constructed without a cutoff by anchoring its Fourier multiplier at the origin. Its square integrability, stationary increments, and (curl) hold simultaneously almost surely on the full lattice, and (divform) is proved for the actual generator on the full lattice and at interior vertices. [Full stream](OrientedLines/Model/AnchoredStream.lean). The curl and invariance identities needed for the Fourier cutoff stream are also proved in [StreamCoefficients.lean](OrientedLines/Model/StreamCoefficients.lean). Adding the symmetric part $\nu I$ then gives the representation (cutgen), for a drift constant along its own direction, and taking the coordinate function for $h$ gives the first identity of (rep), $\nabla^{\ast}\kappa e_i=-2(\varphi_i-v_i)$. [Lean](OrientedLines/Discrete/Box.lean) · [Plaquette expansion](OrientedLines/Discrete/DivForm.lean) · [Divergence form](OrientedLines/Discrete/StreamDivergence.lean) |
| [Section 2.3 · Coarse-grained matrices](paper/main.tex#L312) | **Formalised.** The problem (energy) has exactly one minimiser, linear in the datum, and the energy exceeds the minimum by that of the difference; $A(U)$ is the matrix of that form, symmetric and positive definite. Also proved: (psi), including uniqueness with zero mean, (euler), the block operator and (Jid), uniqueness of the maximizer of $J^*$ modulo constants, the dual formula (freevar) with $A_{\ast}(U)=SA(U)^{-1}S$, the comparison (dual) $A_{\ast}(U)\le A(U)$, and (matlower), including the case the manuscript applies, $A(U)\le cI\Rightarrow A(U)\ge c^{-1}I$. [Energy and minimiser](OrientedLines/Discrete/Energy.lean) · [Coarse-grained form](OrientedLines/Discrete/Coarse.lean) · [The matrix A(U)](OrientedLines/Discrete/CoarseMatrix.lean) · [Euler equations](OrientedLines/Discrete/Euler.lean) · [The potential of (psi)](OrientedLines/Discrete/Potential.lean) · [Block operator](OrientedLines/Discrete/BlockOperator.lean) · [Corrector](OrientedLines/Discrete/Corrector.lean) · [Duality](OrientedLines/Discrete/Dual.lean) · [The functional J](OrientedLines/Discrete/JStar.lean) · [Quadratic minimisation](OrientedLines/Analysis/QuadraticMin.lean) · [(matlower)](OrientedLines/Analysis/MatrixLower.lean) |
| [Proposition 2.1 · Gluing over an aligned rectangular partition](paper/main.tex#L410) | **Formalised.** The identity (strict) and the subadditivity $A(U)\le\sum_Q(\lvert Q\rvert/\lvert U\rvert)A(Q)$, with the final assertion: a change of stream carrying $L^2_{\mathrm{pot},0}(U)$ into $L^2_{\mathrm{sol},0}(U)$ shears the flux by an automorphism of the admissible pairs, so the block $\sigma_{\ast}^{-1}(U)$ is unchanged. [Gauge](OrientedLines/Discrete/StreamGauge.lean) · [Identity](OrientedLines/Discrete/GluingIdentity.lean) · [Partitions and weights](OrientedLines/Discrete/Partition.lean) · [Gluing the fields](OrientedLines/Discrete/Gluing.lean) |
| [Section 2.4 · Application to the line environments](paper/main.tex#L461) | **Formalised in part.** The line variables are an orthonormal family in $L^2(\mathbb P)$, independent across lines, so a square-summable array defines a field by an isometry; the transverse characters form a Hilbert basis, Parseval's identity holds, and every square-integrable multiplier has a field of exactly the same $L^2$ norm, and translation multiplies the multiplier by a character, which gives $\nabla_iU_{i,j}=0$. The multipliers $U_{i,j}$ of (fourier) are constructed wherever the symbol is bounded below, in particular off a ball around the origin, and the first identity of (rep), $\sum_{j\ne i}\nabla_j^{\ast}U_{i,j}=-(\varphi_i-v_i)$, is proved for them. The two identities of (envgen) are proved pointwise for the auxiliary rates at arbitrary $\nu$, with the reversed rates in the adjoint expression. The adjoint duality and invariance identity for bounded measurable functions are proved for every auxiliary rate. The free-component generator identities, quenched jump-skeleton martingale, conditional covariance and compensated product martingale are proved. The free coordinates have quenched mean zero and exact quenched second moments at every continuous time, for every environment; the continuous-time predictable covariation remains to be recorded. The curl and direction invariance are verified simultaneously at every lattice vertex for the actual Fourier cutoff stream. The exact identity (cutgen) for the auxiliary spatial generator is proved, with its low-frequency drift explicit. [Actual cutoff stream](OrientedLines/Model/StreamCoefficients.lean) · [Line variables](OrientedLines/Model/LineVariables.lean) · [(envgen)](OrientedLines/Model/SymmetricPart.lean) · [Torus characters](OrientedLines/Analysis/TorusFourier.lean) · [Multiplier fields](OrientedLines/Model/MultiplierField.lean) · [Cut-off multipliers](OrientedLines/Analysis/CutoffMultiplier.lean) · [Covariance of the drifts](OrientedLines/Model/DriftCovariance.lean) |
| [Proposition 2.2 · Coarse-grained matrices of the line environments](paper/main.tex#L521) | **Formalised.** Lean proves the full expected block identity (canon), including the vanishing mixed blocks, the diagonal pure-flux block and the lower bound on the expected gradient block. The normalization $\bar s\ge\nu$ is constructed independently of the positive Fourier weights using reflection and permutation invariance. The full free-direction matrix–vector identity is proved for every positive-volume cell, almost surely, as are invariance of the pure-flux block under changes of positive Fourier weights with the same cutoff and the constant-trial bound. [Cell symmetries](OrientedLines/Discrete/CellSymmetry.lean) · [Cutoff symmetries and normalization](OrientedLines/Model/CutoffSymmetry.lean) · [Free directions](OrientedLines/Discrete/FreeDirection.lean) · [Trial bound](OrientedLines/Discrete/TrialBound.lean) · [(canon)](OrientedLines/Analysis/CanonicalForm.lean) · [(delta)](OrientedLines/Analysis/TraceDefect.lean) |
| [Section 3.1 · Fourier estimates](paper/main.tex#L588) | **Formalised in part.** The two angular integrals (varband) names are proved with their values: with numerators $\bar s^2\cos^2t$ and $\nu^2\sin^2t$ over $(\bar s\cos^2t+\nu\sin^2t)^2$ they are $\pi\sqrt{\bar s/\nu}$ and $\pi\sqrt{\nu/\bar s}$, by differentiating $\int_0^{2\pi}(\bar s\cos^2t+\nu\sin^2t)^{-1}\mathrm{d}t=2\pi/\sqrt{\nu\bar s}$ under the integral sign. Parseval's identity is now proved for the transverse torus. The discrete symbols are bounded below by their quadratic approximations on the fundamental square. Using the exact planar anisotropic annular integral and Parseval, the band variances (varband) are proved for the actual line streams in both the two- and three-oriented-axis environments, with an explicit constant depending only on the ratio of the outer and inner radii. The first band is covered by the radius-five upper bound on the entire transverse torus. The complete uniform moment estimates (rough) remain to be assembled. [Angular integrals](OrientedLines/Analysis/TrigIntegral.lean) · [Lattice Fourier bands](OrientedLines/Analysis/FourierEnergy.lean) · [Actual stream variances](OrientedLines/Model/StreamCoefficients.lean) |
| [Proposition 3.1 · Joint moment comparison](paper/main.tex#L627) | **Formalised in part.** The estimate (ibp), $\lvert\mathbf E[\xi a(\xi)]-\mathbf E[\xi^2]\mathbf E[a'(\xi)]\rvert\le\tfrac23\mathbf E[\xi^4]\lVert a'''\rVert_\infty$, is proved for a variable supported in $[-1,1]$ with vanishing first and third moments, and specialised to a line variable; its ingredients, a two-sided Taylor bound about an interior point and $(\mathbf E\xi^2)^2\le\mathbf E\xi^4$, ask for the derivatives on $[-1,1]$ alone. The algebra of its Step 1 is proved: the perturbing operator $D=s(L+L^t)+s^2L^tL$ of (perturb) has $\langle Y,D''Y\rangle=2\lVert LY\rVert^2$ and a bound on $D(s)Y$ in terms of $\lVert LY\rVert$ and $\lVert L^tY\rVert$, and the relation that differentiating $Q_sQ_s^{-1}=I$ expresses is the resolvent identity $a^{-1}-b^{-1}=-a^{-1}(a-b)b^{-1}$. The exact perturbed minimum (perturb), including existence of the minimizer and the inverse compression bound, and the quadratic response bounds of Step 3 are proved. The first three derivatives of the inverse compressed operator and uniform polynomial norm bounds are proved for the actual compression. The first three derivatives of the scalar minimum, the squared-response bounds for orders two and three, the first derivative bound, their finite-family sums under the squared-sum hypothesis (Lb), and cancellation of the first derivative under the operator covariance identity are now proved. The exact centered-Gaussian integration-by-parts identity for arbitrary multivariate polynomials, including affine images and their covariance coefficients, is proved. Differentiation of the Gaussian polynomial integral in the square-root interpolation and in an arbitrary differentiable mean, as well as its endpoint continuity, are proved by finite polynomial expansion. The conditional replacement estimate (ibp) averaged over a finite family of independent symmetric signs, the four-coefficient remainder estimates and the endpoint bound for a derivative of order $t^{-1/2}$ are proved. The deterministic product rule through order three and the uniform derivative sums for actual finite products of the perturbed minima, including the sums of separate suprema, are proved. The Gaussian estimates (gaussquad) are proved for arbitrary finite-dimensional centered Gaussian linear images, including singular covariance: the fourth moment of a quadratic polynomial is at most 405 times its squared second moment, and the mixed linear–quadratic second moment is at most 405 times the product of the second moments. The corresponding fine-energy probabilistic moment bounds, the interpolation itself and the final stochastic comparison remain open. [Lean](OrientedLines/Analysis/ReplacementStep.lean) · [Taylor](OrientedLines/Analysis/TaylorBound.lean) · [(perturb)](OrientedLines/Analysis/PerturbationCalculus.lean) · [Product derivatives](OrientedLines/Analysis/ProductDerivatives.lean) · [Gaussian quadratic moments](OrientedLines/Analysis/GaussianQuadratic.lean) · [Gaussian polynomial interpolation](OrientedLines/Analysis/GaussianPolynomial.lean) · [Conditional sign replacement](OrientedLines/Analysis/SignReplacement.lean) |
| [Proposition 3.2 · Concentration on rectangles](paper/main.tex#L737) | **Formalised in part.** The line variables are independent; the exponential bound (signmom), $\mathbf Ee^{t\sum_ba_b\xi_b}\le e^{t^2\sum_ba_b^2/2}$, passes to square-summable arrays by Fatou and gives the moment bounds $\mathbf E\lvert X\rvert^k\le C_k(\sum_ba_b^2)^{k/2}$ with $C_k=2\sqrt ek!$, and the moments of a finite maximum. The display (stable) is proved: $\lVert z\rVert\le(1+\lVert B\rVert)^2(2\lVert B\rVert+\lVert B\rVert^2)\lVert Y\rVert$. The nilpotency of $(Lb)$ is proved from the block shape of $L_b$, and with it $(I+sL_b)^{-1}=I-sL_b$. The concentration statement itself is not formalised. [Lean](OrientedLines/Model/SubGaussian.lean) · [moments](OrientedLines/Analysis/SubgaussianMoments.lean) · [(stable)](OrientedLines/Analysis/ShearStability.lean) |
| [Section 4.1 · Boundary estimates and changes of stream](paper/main.tex#L792) | **Formalised in part.** The antisymmetric face potential $B_{ij}=\nabla_i(\nabla^{\ast}\nabla)^{-1}V_j-\nabla_j(\nabla^{\ast}\nabla)^{-1}V_i$ is proved to recover $\sum_j\nabla_j^{\ast}B_{ji}=V_i$, with the inverse Laplacian left as data satisfying the two identities the construction uses. The three dyadic sums it and Section 4.3 use are proved with their constants: $\sum_{\rho\ge R}(R/\rho)^2\le4/3$, $\sum_\rho\rho/L\le2$ and $\sum_r(r/L)\sqrt{\beta/r}\le(2+\sqrt2)\sqrt{\beta/L}$, together with the two the cutoff oscillation (cutosc) uses, $\sum_{\rho\le L}\rho/L\le2$ and $\sum_{\rho\ge R}(R/\rho)^2(\rho/L)\le2R/L$. The two multipliers of (gauge) are proved to have magnitude at most one, and the squaring step of (gauge2) is proved: if the roots differ by at most $d$ and the original quantity is at most $M$, the quantities differ by at most $2\sqrt Md+d^2$. The second half of (bdry) is deduced from the first: in $L^2$ of the environment the triangle inequality turns band bounds $C\sqrt{\rho/R}\sigma_\rho$ into $C\sum_\rho\sqrt{\rho/R}\sigma_\rho$, which $\sum_{\rho\le R}\sqrt{\rho/R}\le2+\sqrt2$ makes uniform in the number of bands. The variance bound, the cutoff $\eta_\rho$ and the finite-cell current are not formalised. [Lean](OrientedLines/Model/FacePotential.lean) · [Dyadic sums](OrientedLines/Analysis/DyadicSums.lean) · [(bdry)](OrientedLines/Analysis/MinkowskiEnvironment.lean) · [(gauge)](OrientedLines/Analysis/GaugeChange.lean) |
| [Proposition 4.1 · A deterministic energy estimate](paper/main.tex#L841) | **Not formalised.** The spectrum its Step 1 uses is proved: the half-shifted cosine $\varphi_n(k)=\cos(\pi n(k+\tfrac12)/N)$ satisfies the Neumann condition at both ends with no condition on $n$, the discrete Laplacian multiplies it by $4\sin^2(\pi n/(2N))$, and the product over the three coordinates is an eigenfunction of the weighted Laplacian with the eigenvalue the manuscript records. Step 1 is reduced to the model: the pairing it splits into weighted means on the side-$a$ cubes and centred remainders obeys the exact identity $\sum_xw_xA_xB_x=W\langle A\rangle\langle B\rangle+\sum_xw_x(A_x-\langle A\rangle)(B_x-\langle B\rangle)$, the centred pairing is bounded by weighted Cauchy--Schwarz, and the final division by $\lVert f\rVert$ is the step from $x^2\le Kx$ to $x\le K$. The contraction its Step 4 closes with is proved: Young's inequality absorbs half of $g_L$, and the rearrangement leaves the factor $2C'/(1+2C')$ on $g_R$, which is strictly below one. [Neumann cosines](OrientedLines/Analysis/NeumannCosine.lean) · [Contraction](OrientedLines/Analysis/Contraction.lean) · [(anpoin)](OrientedLines/Discrete/MeanSplit.lean) |
| [Proposition 4.2 · Comparison of two cutoffs](paper/main.tex#L966) | **Not formalised.** The short- and wide-cutoff comparisons are still open in Lean. |
| [Lemma 4.3 · Bounds for the minimizing potentials](paper/main.tex#L980) | **Formalised.** Lean proves the relaxed minimizer, the two scalar interior equations, the exact energy comparison, the gradient comparison and weighted Poincaré inequalities. For the actual Fourier stream, the bounded-drift event, the logarithmic multiplier variance and the fourth moment of the stream, and the uniform energy moment control the exceptional-event contribution using (range). The normalization of the expected flux diagonals is constructed in [CutoffSymmetry.lean](OrientedLines/Model/CutoffSymmetry.lean); the sum of paired energy defects equals $\delta_R$, and is nonnegative. The two inequalities in (pot) for general normalized data and both inequalities in (potprod) for an arbitrary deterministic finite-cell contraction are proved with explicit constants depending only on the lower scale constant in (range). [Relaxed minimizer](OrientedLines/Discrete/InteriorRelaxedMinimiser.lean) · [Energy moments](OrientedLines/Discrete/TrialMoments.lean) · [Potential moments](OrientedLines/Discrete/PotentialMoments.lean) · [(pot) and (potprod)](OrientedLines/Model/CutoffPotentialBounds.lean) |
| [Lemma 4.4 · Comparison of the mean energies](paper/main.tex#L1023) | **Formalised in part.** The exact finite-cell identity (proj) and its squared projection bound are verified with the cell weights. The corrected trial fields (correct) and their admissible gluing and energy bound (trial) are proved, using the actual fine-cell minimizers at the local mean data. The mean comparisons (meanstep) and (initJ) still require the joint moment replacement and the stochastic error estimates. [Deterministic comparison](OrientedLines/Discrete/MeanComparison.lean) |
| [Lemma 4.5 · Moment estimates for the coarse-grained matrices](paper/main.tex#L1110) | **Not formalised.** Its closing steps are proved: by polarisation, a bound on the quadratic form at the coordinate data and at their pairwise sums bounds every entry by $3/2$ of it, and hence the form itself, which is how the scalar estimates become a matrix estimate; and (matlower) with $B=I$, which turns the one-sided bound $M\le(1+\varepsilon)I$ into $\lVert M-I\rVert\le\varepsilon$. The Young step its proof opens with is proved too: a perturbation of a field costs a factor $1+\eta$ on the field and $1+\eta^{-1}$ on the perturbation. [Polarisation](OrientedLines/Analysis/Polarisation.lean) · [Matrix comparison](OrientedLines/Analysis/MatrixLower.lean) · [Young](OrientedLines/Analysis/Oscillation.lean) |
| [Lemma 4.6 · Contraction between two cutoffs](paper/main.tex#L1134) | **Not formalised.** Its change of normalisation is exact and is proved: with $X$ the sum of the gradient entries in the oriented directions, the new trace difference is $bG+(1-b)G_3-2(b-1)^2$, and $bG-3(b-1)^2$ when there is no free direction, as is the expansion $(1+b)^{-1}=1-b+b^2/(1+b)$ the proof uses. [Renormalisation](OrientedLines/Analysis/Renormalisation.lean) |
| [Lemma 4.7 · Reference fields for the added frequencies](paper/main.tex#L1171) | **Not formalised.** Uses no other result of the manuscript. The Taylor coefficients of (profiles) are bounded as the manuscript states: for a point of the cell every partial sum of the absolute coefficients of one coordinate is at most $\exp(R\lvert\xi_j\rvert)$, and on the range of frequencies the multiplier is cut off to, the three multiply to at most $e^3$. The reference matrix (refmat) is accounted for: its flux block is the exact reciprocal of its gradient block, so it differs from the identity by $b$ in norm, while its trace differs from $2d_{\rm fix}$ by $d_{\rm fix}b^2/(1+b)$, which on substituting the two values of $b$ gives exactly the first error term of (referr) in each case, with the constant $4/\pi^2$. Its trial expansion (trial) is proved, that correcting a field by $E-D$ changes its energy by the two cross terms and the energy of the correction, and so is the oscillation bound behind (oscerr), $\lVert e^{i\theta}-1\rVert\le\lvert\theta\rvert$. Its integral computations are proved. The elementary integral is $\int_0^{2\pi}dt/(a\cos^2t+b\sin^2t)=2\pi/\sqrt{ab}$, by way of the Poisson integral formula and a doubling of the angle; differentiating it under the integral sign in each variable gives $\pi/(\bar s^{3/2}\sqrt\nu)$ and $\pi/(\sqrt{\bar s}\nu^{3/2})$ for the two transverse integrals, whose sum is $\pi(\bar s+\nu)/(\bar s\nu)^{3/2}$. [Transverse integrals](OrientedLines/Analysis/TrigIntegral.lean) · [(trial)](OrientedLines/Analysis/Oscillation.lean) · [(refmat)](OrientedLines/Analysis/ReferenceMatrix.lean) · [(profiles)](OrientedLines/Analysis/Profiles.lean) · [Renormalisation](OrientedLines/Analysis/Renormalisation.lean) |
| [Lemma 4.8 · Comparison with the reference matrix](paper/main.tex#L1245) | **Not formalised.** The deterministic half of its display (prodosc) is proved: the increment of a product splits as $Z(x)[W(x)-W(y)]+[Z(x)-Z(y)]W(y)$, so its square is at most twice the sum of the squares, and this survives integration. The fourth-moment bound that decouples the two expectations is left to the caller. [Product oscillation](OrientedLines/Analysis/ProductOscillation.lean) |
| [Proposition 4.9 · Spatial iteration and the original rate](paper/main.tex#L1355) | **Not formalised.** Proved jointly with Lemma 4.11 by induction. The limit (asym) asserts is proved from the estimate the iteration supplies: along a sequence whose $\log R$ tends to infinity, $\lvert x^{3/2}-A\log R\rvert\le C+C'x^{11/8}$ forces $x^{3/2}/\log R\to A$, the error being of strictly lower order once $x^{3/2}$ is known to grow at most linearly. [(asym)](OrientedLines/Analysis/Iteration.lean) |
| [Lemma 4.10 · Iteration at large symmetric jump rates](paper/main.tex#L1365) | **Not formalised.** Its two elementary steps are proved: a sequence with $\delta_{j+1}\le\theta\delta_j+e$ and $0\le\theta\lt1$ stays below $\theta^j\delta_0+e/(1-\theta)$, with the matching bound on the partial sums, and the left Riemann sum of an increasing function is at most its integral, which is how Step 3 sums its errors, closing with $\int_a^bs^{3/8}\mathrm{d}s\le\tfrac8{11}b^{11/8}$. The absorption that then turns (iterate) into (largeasym) is proved: for $0\lt p\lt q$ and any $\varepsilon\gt0$, $x^p\le\varepsilon x^q+M^p$ with $M=\varepsilon^{1/(p-q)}$, so the error $C\nu^{-1/4}\bar s^{11/8}$ is absorbed by half of $\bar s^{3/2}$ up to a constant. With that absorption, (iterate) is shown to pin $\bar s^{3/2}$ between $\tfrac23(AL-C-K)$ and $2(AL+C+K)$, which is the comparison (largeasym) reads off. [Iteration](OrientedLines/Analysis/Iteration.lean) |
| [Lemma 4.11 · Comparison of symmetric jump rates](paper/main.tex#L1437) | **Not formalised.** Proved jointly with Proposition 4.9 by induction. The half-plane fact its Step 1 turns on is proved, that $\Re z\gt0$ gives $\Re(z^{-1})\gt0$, with the two comparisons it feeds: a two-term form with positive coefficients dominates the reference one by the smaller of the two ratios and is dominated by it times the larger, and Cauchy--Schwarz on two terms. Its Step 2 is proved: (ratecomp) pins the ratio between the fixed adapted parameter $\nu\bar s(\rho)/\rho$ and $\bar s(\nu)$ between $1$ and $(\nu/\rho)^2$, which is at most $2$ once the reference rate is at least $\sqrt2+1$. The splitting its Step 3 closes with is proved: a ratio in $(0,1]$ bounded below by $\rho^{-2}$ is the $n$-th power of a single factor in $[\tfrac12,1]$ as soon as $n\ge2\log\rho/\log2$. Two further elementary steps are proved: the variation at a complex rate is at most $C/c$ times the response, from coercivity below and boundedness above against the reference energy; and (ratecomp), because the energy at rate $\nu$ rescales the two terms of the energy at rate $\rho$ by $\nu/\rho$ and $\rho/\nu$, and a minimum inherits a two-sided comparison of its form. [Rate comparison](OrientedLines/Analysis/RateComparison.lean) · [Complex rates](OrientedLines/Analysis/ComplexRate.lean) |
| [Proposition 5.1 · Maximum estimates for the minimizing potentials](paper/main.tex#L1519) | **Formalised in part.** The machinery of Step 2 is proved. For $W=(z^2+a^2)^{1/2}$, $\Phi=W^k$ and $\Psi(z)=\int_0^zW^{(k-2)/2}$ with $k\ge2$: the convexity bound $kW^{k-2}\le\Phi''\le k^2W^{k-2}$ and the difference inequalities, among them $(1024k)^{-1}\lvert\Delta\Psi\rvert^2\le\Phi(y)-\Phi(x)-\Phi'(x)(y-x)\le8k^3\lvert\Delta\Psi\rvert^2$. On a finite state space: the identity that testing a stationary jump generator with $\Phi'(f)$ collects those Taylor errors, its two-sided control by the Dirichlet form of $\Psi(f)$, and the absorption step. The joined generator of Step 1 is built on an abstract cell, and the ladder closes, $\lVert f\rVert_{k_J}\le1728C^{3/4}\lVert f\rVert_2$ along $k_j=2\cdot3^j$. Its Gagliardo-Nirenberg form is proved on a box of $\mathbb Z^3$: for $f$ vanishing on the boundary slices, $\sum\lvert f\rvert^{3/2}$ is at most the product over the three directions of $(\tfrac12\sum\lvert\nabla_if\rvert)^{1/2}$. The two inputs are the line bound $2\lvert u_k\rvert\le\sum_t\lvert u_{t+1}-u_t\rvert$ for a sequence vanishing at both ends, which makes each factor miss one coordinate, and the three-dimensional Loomis-Whitney inequality, by two applications of Cauchy-Schwarz. Its $L^6$ form follows and is proved: for the same $f$, $\sum\lvert f\rvert^6\le4096\prod_i\sum\lvert\nabla_if\rvert^2$, by applying the first form to $f^4$ and closing the resulting self-improving inequality; combining the three energies by the geometric-arithmetic mean inequality gives $\lVert f\rVert_6\le C\lVert\nabla f\rVert_2$. The manuscript applies it to a function that does not vanish on the boundary, and that form is proved too: a value of a line is at most its mean plus its total variation, and the Loomis--Whitney step, which needs only three nonnegative line bounds, then gives the same product inequality with each factor carrying the mean of the line beside its variation. Carrying that extra term through the $L^6$ form is not done; the index shift its proof uses is proved with the boundary correction that would carry it. Of Step 3, the derivative of a quadratic form in its argument is proved, $\tfrac{d}{dt}A(P+tW,P+tW)\rvert_0=2A(P,W)$, which is how (fluxder) differentiates the minimum with respect to the constant gradient; and the two identities behind the derivative of the minimum are proved on any real vector space: the Euler equation of the difference, and that the minimum exceeds its linear prediction by exactly the perturbed energy of the displacement of the minimiser. The deterministic half of (grad4) is proved too: a gradient is at most twice the supremum of its potential, so the weighted fourth power is at most the square of that bound times the second power. [Loomis-Whitney](OrientedLines/Analysis/LoomisWhitney.lean) · [Perturbation](OrientedLines/Analysis/QuadraticPerturbation.lean) · [Convexity](OrientedLines/Analysis/MoserConvexity.lean) · [Identity](OrientedLines/Discrete/MoserIdentity.lean) · [Joined generator](OrientedLines/Discrete/JoinedGenerator.lean) · [Iteration](OrientedLines/Analysis/MoserIteration.lean) · [Fourth power](OrientedLines/Analysis/FourthPower.lean) |
| [Proposition 5.2 · Local energy identities](paper/main.tex#L1652) | **Formalised in part.** Two deterministic steps are proved on any cell: the summation by parts that defines the bulk term, $\langle\eta_e p,\nabla u\rangle_U=-\langle u_e p,\nabla\eta\rangle_U$ for $u$ vanishing on the boundary, from the product rule and the vanishing mean of the gradient of a zero-boundary potential; and the trace form of (pairen), that the defects at the $2d$ coordinate data sum to $\operatorname{tr}A(U)-2d$. Polarisation, the step by which (locgen) passes from (comm) for one gradient to two, is proved as a named identity. The curl identity behind (comm) is proved, that the second differences of a function commute, so $\nabla_jF_i=\nabla_iF_j$ for $F=\nabla z$, together with the two shapes of bound the face sum is then read off by Cauchy--Schwarz, with the plaquette coefficients and the test function in the supremum norm. The currents, the moment bounds and the approximations by finitely many line variables are not formalised. [Lean](OrientedLines/Discrete/LocalIdentity.lean) · [(comm)](OrientedLines/Discrete/Commutator.lean) |
| [Proposition 5.3 · The original generator and quadratic variation](paper/main.tex#L1756) | **Not formalised.** The operator $H$ on $L^2(\mathbb P)$, its resolvent and the duality it uses are formalised, and so is the transport identity its proof verifies by collecting the two endpoints of each edge: against a test function of finite support the vertex pairing with the centred difference of $h$ is twice the edge pairing of $v_jh_e$ with the gradient, no vertex term remaining. The maximum principle its first paragraph uses is proved: at an interior maximum of a solution every term of the generator is nonpositive, so equality propagates along each edge of positive rate, hence along any chain of them, and a solution with zero boundary data whose interior points all reach the boundary vanishes, which is the invertibility asserted there. Its symmetric Dirichlet form is positive definite on those functions even when some rates vanish, as the manuscript records. The zero-boundary Poincaré inequality it then applies is proved on a cell. The drift of (envgen) is proved to be a divergence: for a multiplier constant along its own direction, $\tfrac12\sum_jv_j(\tau_{e_j}-\tau_{-e_j})u$ is the divergence of $-\tfrac12v_j(u+u\circ\tau_{e_j})$, which is the identity (cross) of Section 6.2 and the second current of (equation). The split of (qdef) that (bracket) rests on is proved as an identity on the lattice: with a multiplier constant along its own direction, the density is the vertex function associated with $\lvert F\rvert^2$ plus the divergence of $-\tfrac12(\phi_jF_j^2)_j$. The error term of (bracket) is reduced to Cauchy--Schwarz over the incident edges: the gap between two vertex means of squares factors as the vertex mean of $(F-\nabla\psi)(F+\nabla\psi)$, which is at most the geometric mean of the two vertex means of squares. [Operator and resolvent](OrientedLines/Model/LaplacianL2.lean) · [Gradients](OrientedLines/Model/DiscreteGradient.lean) · [Transport pairing](OrientedLines/Discrete/TransportPairing.lean) · [Maximum principle](OrientedLines/Discrete/MaximumPrinciple.lean) · [Poincaré](OrientedLines/Discrete/Poincare.lean) · [(qdef)](OrientedLines/Discrete/BracketSplit.lean) |
| [Section 6.1 · Additive functionals of the environment process](paper/main.tex#L1831) | **Formalised in part.** The splitting of (maxadd) is proved: writing $f=T^{-1}h+\nabla^{\ast}\nabla h/2$, its pairing with $h$ is exactly $T^{-1}\lVert h\rVert^2+\lVert\nabla h\rVert^2/2$, so each of the two terms the proof estimates separately is at most that pairing; the Dirichlet form $\langle L^{\ast}Lh,h\rangle=\lVert Lh\rVert^2$ is proved with it. Jensen for the time integral is proved too. The resolvent estimates behind (maxadd), and for (curtail) Freedman's inequality for a bounded martingale on the event that its predictable bracket stays below a threshold, with the running-maximum bound. Of the decomposition (fb), the drift identity is proved: the jump sums of the two compensated martingales cancel, and their drifts add to the divergence of the current because the two rates along each coordinate line add to one. The martingales themselves are not formalised. [Forward-backward](OrientedLines/Model/ForwardBackward.lean) · [Resolvent](OrientedLines/Model/LaplacianL2.lean) · [Freedman](OrientedLines/Martingale/BoundedFreedmanExponential.lean) · [Running maximum](OrientedLines/Martingale/BoundedFreedmanRunningMaximum.lean) · [(maxadd)](OrientedLines/Analysis/ResolventSplit.lean) |
| [Lemma 6.1 · Occupation estimates](paper/main.tex#L1938) | **Not formalised.** The three series it checks all converge: $\sum_nn^{-2}(1+\log n)^4$, the logarithmic weight being absorbed by a fractional power; $\sum_ne^{-cn^a}$ for every positive $a$, by splitting the exponential into $k$ equal factors and keeping the quadratic term of each; and $\sum_nn^{-6}$. [Summability](OrientedLines/Analysis/Summability.lean) |
| [Lemma 6.2 · Quadratic variation and martingale jumps](paper/main.tex#L1979) | **Not formalised.** The second relation of (scales) is proved, that $a_T^2/(T\bar s)$ is pinned between two multiples of $(\log2)^\gamma$ as soon as $\bar s\asymp n^\gamma$. The step from (asym) to (covlim) is proved: rescaling the denominator from $\log R_n$ to $\log T_n$ multiplies the limit by the limit of the ratio, and the two constants that produces are exactly the entries of $\Sigma$, $(3/\pi)^{2/3}2^{-2/3}=(3/(2\pi))^{2/3}$ and $(2/\sqrt\pi)2^{-1/2}=\sqrt{2/\pi}$. Chebyshev at a fixed moment is proved, which is how (spmax) turns the cell moment bound of (maxmom) into a tail bound. The union bound its Step 2 removes the corrector with is proved, that finitely many events each of probability at most $b$ have union at most their number times $b$, together with the two-sided tail the manuscript reaches by applying its one-sided bound to the field and to its negative. So is the step (exitbound) takes, that an inclusion of events at every scale passes to the upper limits of their probabilities. The martingale functional central limit theorem it feeds is formalised; see below. The polarisation it obtains the cross brackets by is proved for the discrete bracket, the sum of the squared increments: twice the cross variation is the bracket of the sum less the two brackets, and every squared jump is at most the bracket. [Quadratic variation](OrientedLines/Martingale/QuadraticVariation.lean) · [Union bound](OrientedLines/Analysis/UnionBound.lean) · [(covlim)](OrientedLines/Analysis/Covariance.lean) |
| [Section 6.3 · One oriented direction](paper/main.tex#L2081) | **Conclusion formalised.** The full one-direction instance of Theorem 1.1 is proved, with the original walk, all real time scales, and the stated annealed covariance. See the proof stages below. [Lean theorem](OrientedLines/Model/OneDirectionTheorem.lean) |

### One oriented direction: proof stages

[`invariance_principle_one`](OrientedLines/Model/OneDirectionTheorem.lean)
proves the quenched and annealed limits in the half-line Skorokhod $J_1$
space with the manuscript's normalisation, for all real $T$ tending to infinity.
It also proves square integrability and the annealed covariance limit at time
one. The two- and three-direction cases are not covered by this proof.

1. **Fourier estimates.** The cut-off Poisson identity and all three estimates
   in (onevar) are proved, including the gradient energy
   $(2/\pi)\log R+O(1)$. The exact second-moment formula yields
   $\mathbf E X_1(t)^2=(t/\pi)\log t+O(t)$; the free block is $tI_2$
   and the mixed annealed entries are zero.
   [Fourier estimates](OrientedLines/Model/OneDirectionMoments.lean) ·
   [Axial second moment](OrientedLines/Model/AxialSpectralMoment.lean) ·
   [Covariance](OrientedLines/Model/OneDirectionCovariance.lean)
2. **Corrected jump chain.** The original quenched jump chain has an exact
   martingale decomposition. Its actual predictable covariance includes the
   squared discrete drift correction. Heat estimates give concentration of
   the axial and mixed sums without truncating the independent orientations.
   [Decomposition](OrientedLines/Model/OneDirectionSkeletonMartingale.lean) ·
   [Predictable covariance](OrientedLines/Model/OneDirectionVectorQV.lean)
3. **Uniform error bounds.** Along the chosen cutoffs, stationarity at jump
   times removes the corrector increment. A positive transverse heat
   majorant and eighth moments of translated blocks remove the accumulated
   low-frequency drift, uniformly on compact intervals.
   [Corrector removal](OrientedLines/Model/OneDirectionCorrectorMax.lean) ·
   [Low-frequency removal](OrientedLines/Model/OneDirectionResidualMax.lean)
4. **Joint limit and physical time.** The fourth moments imply conditional
   Lindeberg. Joint finite-dimensional convergence and tightness give the
   Brownian limit of the interpolated martingales. The original jump clock
   gives uniform approximation in probability, and the resulting Skorokhod
   limit passes from dyadic times to all real time scales by Brownian
   rescaling. Integration against the environment law gives the annealed
   limit.
   [Joint half-line limit](OrientedLines/Model/OneDirectionHalfLinePolygon.lean) ·
   [Clock approximation](OrientedLines/Model/OneDirectionClockCoupling.lean) ·
   [All time scales](OrientedLines/Model/OneDirectionPhysicalLimit.lean)

For two and three oriented directions, Lemma 4.3 is proved for the actual
cutoff stream, with the constructed expected flux normalization, the trace
defect, both potential estimates and the product estimate. The expected block identity of Proposition 2.2 is also proved. The short- and
wide-cutoff comparisons needed for the effective diffusivity remain separate
obligations.

### External inputs

The manuscript's proofs cite two results from the literature. Both are **proved
in Lean** in this repository rather than assumed, so the formalisation will not
rest on them as hypotheses.

| Input | Reference | Form proved in Lean |
| --- | --- | --- |
| Martingale functional central limit theorem | Whitt, *Proofs of the martingale FCLT*, Probab. Surv. **4** (2007), Theorem 2.1(ii); cited at [main.tex#L1891](paper/main.tex#L1891) and [#L2042](paper/main.tex#L2042) | For a triangular array of martingale differences with the pointwise variance condition and the Lindeberg condition, the linear interpolations converge in distribution to a Brownian motion; the joint limit follows by the Cramér–Wold step. [Scalar FCLT](OrientedLines/Whitt/FunctionalCLT.lean) · [Joint limit](OrientedLines/Whitt/Joint.lean) · [Tightness](OrientedLines/Whitt/ContinuousTightness.lean) |
| Freedman's inequality | Freedman, cited at [main.tex#L1865](paper/main.tex#L1865) | For a martingale from zero with increments at most $b$ and a predictable nondecreasing dominator $V$ of its conditional variances, $P(\lvert M_n\rvert\ge t, V_n\le v)\le2\exp(-t^2/(2(v+bt/3)))$. [Lean](OrientedLines/Martingale/BoundedFreedmanExponential.lean) |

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
