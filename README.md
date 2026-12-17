# Superdiffusive invariance principles for the three-dimensional Manhattan walk and Matheron-de Marsily model

This repository holds the manuscript and a Lean 4 formalisation of its main result.

| | |
| --- | --- |
| `paper/main.tex`, `paper/main.pdf` | the manuscript (59 pages) |
| `OrientedLines/` | the Lean library |
| `Frozen/InvariancePrinciple.lean` | the **frozen** Lean statement of Theorem 1.1, not part of the default build |
| `frozen-manifest.json`, `docs/FROZEN.md` | what the freeze binds, and the guards that enforce it |
| `docs/STATEMENT.md` | the statement, its correspondence with the manuscript, and the audit |
| `docs/PLAN.md` | the layers of the proof and what each still needs |
| `docs/REUSE.md` | what was reused from `RWs-in-square-ice` |
| `docs/PROOF-GRAPH.md` | the manuscript's proof dependency graph, extracted from the source |
| `docs/PERFORMANCE.md` | the measured build baseline |
| `scripts/` | the guards, and `check_all.sh` to run them all |

## Status

The library builds with no errors and no warnings, contains no `sorry`, `admit`,
custom axiom, `native_decide`, heartbeat override or `unsafe`, and every one of
its constants uses only the three standard axioms of Lean. It is 61 files and
about 13,500 lines; the axiom scan over a clean rebuild in a fresh clone reports
1,190 constants, 958 theorems and no use of a non-standard axiom.

The **statement** of Theorem 1.1 is written in Lean, audited against the
manuscript, approved by the author on 18 December 2026 and **frozen**. It is the
single public declaration of `Frozen/InvariancePrinciple.lean`, bound by
`frozen-manifest.json` with state `DRAFT_SORRY`: the statement is final, the
proof does not exist, and the body is the one authorised `by sorry`. Nothing in
the library may import it or name it, and `lake build` does not build it, so the
library itself stays free of `sorry`. See [`docs/FROZEN.md`](docs/FROZEN.md).

The **proof** is not complete. What is proved is the whole of the setting of
Section 2.1 together with the third conclusion of Theorem 1.1:

* the model: the environment, the jump rates, the quenched and annealed laws of
  the walk, the Skorokhod space, the normalisations of the three cases, and the
  existence of a standard Brownian motion in `ℝ³`;
* the standing hypotheses of Section 2.1 for the line environments — the doubly
  stochastic condition `(ds)`, the decomposition `(sv)` of the rates into their
  symmetric and antisymmetric parts, the uniform ellipticity and centring
  `(ell)`, and the flow relations `(flow)`;
* the translations preserve the law of the environment and act ergodically, in
  both the exact and the almost-sure form;
* the generator `G` of the environment process, its adjoint `G*`, the identity
  `(envgen)`, the duality `(Ggen)`, and both halves of `(dirform)`: `𝔼[Gf] = 0`
  and the Dirichlet form `-⟨f, Gf⟩ = ½ ∑ᵢ 𝔼|∇ᵢf|²`;
* the ergodicity of the environment process: a bounded measurable `f` with
  `Gf = 0` is almost everywhere constant;
* the discrete gradients `∇_i`, `∇_i^*` of Section 2.2 and their adjointness on
  `L²(ℙ)`;
* the stationarity of the environment seen from the walker: `𝐄[g(τ_{X_k}ω)] =
  𝔼_ℙ[g]` for every bounded measurable `g` and every number `k` of jumps, and
  the Markov property of that chain in test-function form — the discrete-time
  Dynkin identity;
* the discrete calculus of Section 2.2 on a rectangular cell: the face weights,
  the normalised inner products, the weighted adjoint and its adjointness
  `⟨∇f, F⟩_U = ⟨f, ∇^*F⟩_U`, the product rule, the plaquette averages and the
  skew-symmetry of the stream form;
* the operator `H = ½∇^*∇` on `L²(ℙ)`: self-adjoint, with
  `⟨f, Hf⟩ = ½ ∑_i ‖∇_i f‖²` and `0 ≤ H ≤ 6`; and, for every `λ > 0`, the
  resolvent `(λ + H)^{-1}` of the display `(maxadd)`, with
  `‖(λ + H)^{-1}‖ ≤ λ^{-1}` and the three estimates the manuscript draws from
  the identity `⟨f, h⟩ = λ‖h‖² + ⟨h, Hh⟩`;
* the walk has mean zero, `𝐄[X_i(t)] = 0`, at every time;
* the third conclusion of Theorem 1.1: every coordinate of the rescaled
  position at time one is square integrable under the annealed law;
* the martingale central limit theorem and the functional central limit theorem
  for martingale difference arrays, and Freedman's inequality, ported unchanged
  from [`RWs-in-square-ice`](https://github.com/tuan-minh-nguyen/RWs-in-square-ice).

The two convergence statements and the convergence of the covariance matrix —
the remaining content of Theorem 1.1 — are not proved. `docs/PLAN.md` sets out
the layers they need.

## Building

```
lake exe cache get   # optional, if a Mathlib cache is reachable
lake build
```

The toolchain is `leanprover/lean4:v4.33.1` and Mathlib is pinned in
`lake-manifest.json`. A clean rebuild of the library takes about two minutes on
two cores once Mathlib is built.

`Frozen` is deliberately not a default target, so `lake build` never elaborates
the frozen statement and the library stays free of `sorry`. To elaborate it:

```
bash scripts/check_all.sh         # build, both targets, every guard, the axiom scan
```

## License

Apache License 2.0, as in
[`RWs-in-square-ice`](https://github.com/tuan-minh-nguyen/RWs-in-square-ice),
from which parts of this library are adapted. Third-party components retain
their own licences; see [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).
