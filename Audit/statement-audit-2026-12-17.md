# Statement audit of the frozen anchor

Date: 2026-12-17. Target: the sole frozen anchor of the project.

## 1. Manifest identity (pinned before reading any implementation code)

| Field | Value |
| --- | --- |
| Anchor ID | `theorem-1.1-invariance-principle` |
| Kind / state | theorem / `DRAFT_SORRY` |
| Path | `Frozen/InvariancePrinciple.lean` |
| Export | `OrientedLines.invariance_principle` |
| Provider | `Frozen.Providers.InvariancePrinciple.invariance_principle_proof` |
| Source | `paper/main.tex:95-133` (Theorem 1.1, label `main`) |
| Source revision | `767aac5e…` (sha256 of `paper/main.tex`) |
| Contract | `oriented-lines-invariance-principle` v1 |
| Split policy | `NOT_SPLIT` — frozen as one joint declaration |
| Author approval | `tuan-minh-nguyen`, approval version 1 |

Recomputed mechanical values, all **MATCH**: `prefix_sha256` `602517d5…`,
`suffix_sha256` `35327f5a…`, `abi_sha256` `fcbb12e2…`, source revision hash.
Body is exactly `  by sorry\n` (1 line, 11 bytes; limits 1 line / 200 bytes).
Exactly one manifest owner for the one file in the frozen tree; the graph root
`main` names this entry and this export.

## 2. Source reconstruction (from `paper/main.tex:95-133`, not from Lean)

Premises: `B = (B₁,B₂,B₃)` is standard Brownian motion in `ℝ³`; `d_fix ∈ {1,2,3}`.
Quantifier order: `B` and `d_fix` are fixed first, then "for `ℙ`-almost every `ω`",
then the limit `T → ∞`. Carrier: `D([0,∞),ℝ³)` with the Skorokhod `J₁` topology.
Conclusions, in the order the source gives them: (i) the quenched convergence under
`P_ω` for a.e. `ω`; (ii) the same convergences under the annealed law `P`; (iii) the
annealed covariance matrix of the rescaled position at time one converges to the
covariance matrix of the Brownian limit — which presupposes that position to be
square integrable. Normalisations and limits, display `(limits)`:

| `d_fix` | oriented coordinates | free coordinates | oriented limit s.d. |
| --- | --- | --- | --- |
| 1 | `X₁/√(T log T)` | `X₂/√T`, `X₃/√T` | `π^(-1/2)` |
| 2 | `X₁,X₂ / √(T (log T)^{2/3})` | `X₃/√T` | `(3/(2π))^(1/3)` |
| 3 | `X / √(T (log T)^{1/2})` | — | `(2/π)^(1/4)` |

Free coordinates have limit standard deviation `1`. No errata or rulings apply
beyond the recorded `NOT_SPLIT` ruling.

## 3. Five-bin binder table

Both explicit binders are project-owned bundles and are expanded recursively.

| # | Expanded binder | Bin | Source / ruling citation |
| --- | --- | --- | --- |
| 1 | `M.Ω : Type` | TYPING | carrier of the probability space carrying `B` |
| 2 | `[M.mΩ : MeasurableSpace M.Ω]` | TYPING | type formation for a law |
| 3 | `M.P : Measure M.Ω` | TYPING | the law under which `B` is Brownian |
| 4 | `[M.hP : IsProbabilityMeasure M.P]` | TYPING | "standard Brownian motion" is given under a probability law |
| 5 | `M.B : Axis → ℝ≥0 → M.Ω → ℝ` | TYPING | the process `B = (B₁,B₂,B₃)`, L96 |
| 6 | `M.isStandard.gaussian` | SOURCE | "standard Brownian motion in `ℝ³`", L96 |
| 7 | `M.isStandard.mean` | SOURCE | ibid. |
| 8 | `M.isStandard.covariance` | SOURCE | ibid. (`cov[Bᵢ s, Bⱼ t] = δ_{ij} min(s,t)`) |
| 9 | `M.isStandard.cont` | SOURCE | ibid. (continuous paths; see the note below) |
| 10 | `m : LineModel` | SOURCE | "For each `d_fix ∈ {1,2,3}`", L96 |

Counts: **SOURCE 5, STANDING 0, TYPING 5, RULED 0, EXCESS 0.**

No estimate, gate, witness, convenience premise, or earlier manuscript result
appears as a binder. The data `m` carries `d_fix`, the exponent `γ` and the limit
standard deviations as computed functions of the constructor, not as hypotheses,
so the three cases of the display cannot be weakened independently.

Note on binder 9: `cont` asks for continuity of `t ↦ Bᵢ(t)(ω)` at every `ω`
rather than almost surely. This selects the continuous modification, the
standard convention for "standard Brownian motion"; it constrains the models
quantified over, so non-vacuity matters and is proved
(`OrientedLines.nonempty_standardBrownianModel`, checked transiently below).

## 4. Transient checks (untracked, deleted after recording)

Run with `lake env lean` on a file importing `OrientedLines` and
`Frozen.InvariancePrinciple`; all elaborate with no error and no warning.

* Normalisations, coordinate by coordinate, against display `(limits)`:
  `spatialScale` at `(d_fix, γ) = (1,1), (2,2/3), (3,1/2)` equals
  `√(T log T)`/`√T`, `√(T (log T)^{2/3})`/`√T`, `√(T (log T)^{1/2})`
  on the oriented and free axes respectively (7 checks).
* Limit coefficients: `π^(-1/2), 1, 1`; `(3/(2π))^(1/3), (3/(2π))^(1/3), 1`;
  `(2/π)^(1/4)` on every axis (6 checks).
* `scaledPath a T z t i = (a i)⁻¹ * continuousPath 0 z (T * t) i`: the rescaled
  walk is `X(Tt)` divided by the normalisation, started at the origin.
* The Brownian characterisation is used in the direction the source states it
  (mean zero, `δ_{ij} min(s,t)` covariance), and `M.scaledPath σ w t i = σ i * Bᵢ(t)(w)`.
* `Nonempty StandardBrownianModel` — the statement is not vacuous.
* **Exact-type check**: an `example` at the independently retyped statement whose
  body is `fun M m => OrientedLines.invariance_principle M m`.

## 5. Verdicts

```text
DECLARATION_FIDELITY: PASS
DRAFT_ALLOWLIST: PASS
PROOF_STATUS: FROZEN_UNPROVED
```

`DRAFT_ALLOWLIST`: the manifest allows no draft frozen or audit paths, and the
repository guard `scripts/check_frozen_statement.py` confirms that the only
`sorry` in the project is the registered body, that no module outside the anchor
names the export, and that no module outside the provider imports the provider.
The mutation suite `scripts/test_frozen_statement_guard.sh` reports 10 caught of 10.

A draft anchor cannot pass theorem closure or axiom closure, and this one does
not claim either. The statement is final; the proof is not begun at the top level.

Independence: the declaration was written by the same agent that compiled this
report, so §2 is a re-derivation rather than a first independent reading. The
independent source reading of record is `Audit/InvariancePrinciple-audit.md`
(verdict PASS), and the statement has not changed since: `abi_sha256` is
unchanged from the approval recorded in the manifest.
