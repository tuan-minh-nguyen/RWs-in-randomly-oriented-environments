# Independent refute-first audit of `OrientedLines.invariance_principle`

Auditor: independent agent (did not write the declaration or its definitions).
Date: 2026-12-17 (UTC). Toolchain: Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

**Result in one line.** I could not break the statement. No blocking defect; two non-blocking
"should-fix" items about machine-checked evidence, and one conjunct (`MemLp`) that is not
literally in the source and needs an author ruling. `STATEMENT_VERDICT: PASS`.

---

## 0. Object, pins, method

### 0.1 Pins (sha256; identical at my three hash runs, 10:32, 10:50 and 11:01 UTC)

| File | sha256 |
|---|---|
| `/home/claude/approval/InvariancePrinciple.lean` (candidate, 65 lines) | `c761087115a8912b1ee44ce89eaccd2f491239e974bd67660a08e2da7fa74cbd` |
| `paper/main.tex` (source, 2190 lines) | `767aac5ebea1feaffbd749f0010f31aa29a83fc9b02eff830625eb003b0cf4b8` |
| `OrientedLines/Path/Skorokhod.lean` | `a7348adb750c4ce591607b6be464fa7daea2ea813e62ee26bc56b468464b50a4` |
| `OrientedLines/Path/JumpClock.lean` | `cccf46d0d01be28616fdd135be76605ffe13fd68921998ae2daa57513fd09609` |
| `OrientedLines/Model/Environment.lean` | `2927ccf1ddd19f2bf48fc570f18ddee60af97ccf2e8d4f799561d5add3bcc4ce` |
| `OrientedLines/Model/JumpChain.lean` | `edf040acfe1181f42a5cf522ddcedb9b54e6f03d6121293f26c320c3f2a59311` |
| `OrientedLines/Model/JumpChainKernel.lean` | `a18b49714f7add666f982f2847b58942d28a9f1b752a6982419e7434bb78b42a` |
| `OrientedLines/Model/Walk.lean` | `2b981ff894a75ab7c84851ec0c98749efd963d60d8c4bbb66f717e16b0854b1a` |
| `OrientedLines/Model/ScaledPath.lean` | `e1f9a50d456d82028834bd9b551188489eeb04cfc34a0e4ebd3135491224e3ad` |
| `OrientedLines/Model/LineModel.lean` | `7459f7d3e86bdf72bd93c474207cfcebba6bcdd9138a7552c82f83f0abd4c27f` |
| `OrientedLines/Model/Brownian.lean` | `de44457c7448e266789bf02ffe4598b585e2f63a8eb7a6ebc0682117e287c994` |
| `OrientedLines/Model/Cases.lean` (evidence) | `715e8fe370476eeb7ba91502f0881becd4d5f5755c7406ec48cbebf9d94416ac` |
| `OrientedLines/Model/ClockGood.lean` (evidence) | `12e7d167ca2303c8b5029986b886c435258f44c5253b41ecdfbcd26b5b543673` |
| `OrientedLines/Model/BrownianExistence.lean` (evidence) | `6c251a3eca9ae1296a22e8d07bce5096f0bcacc19abc72b118e3680448f89b82` |

**The project was edited while I audited.** `OrientedLines/Path/Skorokhod.lean` was rewritten
at 10:31 UTC (6408 → 7226 bytes) by a concurrent `lake build` session: two lemmas
(`IsJ1Limit.of_locallyUniform`, `IsJ1Limit.const`, now lines 90–104) were inserted. I re-read
the whole file; the meaning-carrying bodies (`SkorokhodSpace`, `IsJ1Limit`, the three
instances, `ofContinuous`, `ofCadlag`) are textually unchanged. New modules also appeared
(`Model/Translation.lean`, `Martingale/`, `Whitt/`); no audited file imports them. This
verdict is for the bytes hashed above and must be re-pinned if any of them changes.

### 0.2 Method (skill `lean-statement-audit`) and what was skipped

Followed: independent reconstruction from the raw LaTeX (lines 40–140 read in full, plus the
proof passages the statement depends on for interpretation: 144, 1979–2012, 2060–2078,
2125–2138); five-bin binder test with recursive expansion of the bundled structure; body audit
of every project definition down to Mathlib; transient Lean checks; axiom checks.

Skipped because there is no manifest, anchor or frozen tree yet: versioned anchor ID,
manifest byte/hash comparison, provider path, rulings registry, seal check. Draft-anchor
lines are given at the end with `DRAFT_ALLOWLIST: N/A`.

Process notes. I ran one read-only `git log` (nothing was modified) before recalling that git
was off limits; no other git command was run. I did not run `lake build/update/clean` and did
not modify any file under the project or the candidate. Scratch files are in
`/home/claude/audit-scratch/` (transient; they can be deleted).

---

## 1. Independent reconstruction of the source statement

Model (`main.tex` 55–92), quoted where it carries meaning:

* l.55: `fix $d_{\rm fix}\in\{1,2,3\}$ … $\mathcal{U}_i=\{x=(x_1,x_2,x_3)\in \Z^3 : x_i=0\}$`.
* l.57: `\Omega=\prod_{i=1}^{d_{\rm fix}}\{-1,1\}^{\mathcal{U}_i},\quad \Pp=\bigotimes_{i=1}^{d_{\rm fix}}\ \bigotimes_{x\in\mathcal{U}_i}\tfrac12(\delta_{-1}+\delta_1)`, "equipped with its product sigma-algebra" (l.59).
* l.63: `We extend them to all $x\in\Z^3$ by setting $\omega(x,i)=\omega(x-x_ie_i,i)$ for $i\le d_{\rm fix}$ and $\omega(x,i)=0$ for $i>d_{\rm fix}$.`
* l.73–77: `let $P_\omega$ be the law of the continuous-time nearest-neighbor Markov chain $X$ on $\Z^3$, starting at the origin, with generator` `(L_\omega f)(x) =\frac12\sum_{i=1}^3 \big[ (1+\omega(x,i))(f(x+e_i)-f(x)) +(1-\omega(x,i))(f(x-e_i)-f(x))\big]`.
* l.78: `The total jump rate is three. At each jump, the walker chooses one of the three axes uniformly. For $i\le d_{\rm fix}$, it moves in the prescribed orientation along the corresponding line, whereas for $i>d_{\rm fix}$, it chooses either neighboring vertex with equal probability.`
* l.88: `\mathbf P(d\omega,dX)=\Pp(d\omega)P_\omega(dX)`.

Theorem (95–133). Quantifier order, outer to inner:

1. `Let $B=(B_1,B_2,B_3)$ be standard Brownian motion in $\R^3$.` (any such B)
2. `For each $d_{\rm fix}\in\{1,2,3\}$,`
3. `for $\Pp$-almost every $\omega$, the following convergences hold under $P_\omega$ as $T\to\infty$, in the space $D([0,\infty),\R^3)$ equipped with the Skorokhod $J_1$ topology:`
   * d_fix=1: `(X_1(Tt)/\sqrt{T\log T}, X_2(Tt)/\sqrt T, X_3(Tt)/\sqrt T)_{t\ge0} ⇒ (\pi^{-1/2}B_1(t),B_2(t),B_3(t))_{t\ge0}`
   * d_fix=2: normalisation `\sqrt{T(\log T)^{2/3}}` on coordinates 1,2 and `\sqrt T` on 3; limit `((3/(2\pi))^{1/3}B_1, (3/(2\pi))^{1/3}B_2, B_3)`
   * d_fix=3: `X(Tt)/\sqrt{T(\log T)^{1/2}} ⇒ (2/\pi)^{1/4}B(t)`
4. l.132: `The same convergences hold under the annealed law $\mathbf P$.`
5. l.132: `Moreover, in each case, the annealed covariance matrix of the rescaled position at time one converges to the covariance matrix of the corresponding Brownian limit.`

No premise other than the standing model. Constants: none hidden. T is a real parameter
(proof, l.2062: "For arbitrary $T\to\infty$, take $2^n\le T<2^{n+1}$").

---

## 2. Classification tables

### 2.1 Binders of `invariance_principle (M : StandardBrownianModel) (m : LineModel)`

There are exactly two explicit binders, no implicit binder, no instance binder, no universe
parameter (`#check` in `A01_elab.lean`). `M` is a project structure, expanded field by field.

| # | Expanded binder | Kind | Bin | Source / reason |
|---|---|---|---|---|
| 1 | `M.Ω : Type` | field of explicit `M` | TYPING | l.96: a Brownian motion lives on some probability space. Universe 0 only: Ruling R1. |
| 2 | `M.mΩ : MeasurableSpace M.Ω` | instance field | TYPING | l.96 |
| 3 | `M.P : Measure M.Ω` | field | TYPING | l.96 |
| 4 | `M.hP : IsProbabilityMeasure M.P` | instance field | TYPING | l.96 |
| 5 | `M.B : Axis → ℝ≥0 → M.Ω → ℝ` | field | SOURCE | l.96 `$B=(B_1,B_2,B_3)$` |
| 6 | `M.isStandard.gaussian : IsGaussianProcess (fun p : Axis × ℝ≥0 => B p.1 p.2) P` | Prop field | SOURCE | l.96 "standard Brownian motion in $\R^3$", unfolded |
| 7 | `M.isStandard.mean : ∀ i t, P[B i t] = 0` | Prop field | SOURCE | l.96, unfolded |
| 8 | `M.isStandard.covariance : ∀ i j s t, cov[B i s, B j t; P] = if i = j then min s t else 0` | Prop field | SOURCE | l.96, unfolded |
| 9 | `M.isStandard.cont : ∀ ω i, Continuous (B i · ω)` | Prop field | SOURCE | l.96, unfolded; "every path" instead of "almost every path": Ruling R1 |
| 10 | `m : LineModel` (`one`/`two`/`three`) | explicit | SOURCE | l.96 `For each $d_{\rm fix}\in\{1,2,3\}$` |

Counts: SOURCE 6, STANDING 0, TYPING 4, RULED 0, **EXCESS 0**.

### 2.2 Conjuncts of the conclusion

| # | Conjunct (candidate lines) | Classification | Source |
|---|---|---|---|
| C1 | `∀ᵐ ω ∂environmentLaw m.dfix, TendstoInDistribution (fun T z => scaledPath (spatialScale m.dfix m.logExponent T) T z) atTop (M.scaledPath m.limitCoeff) (fun _ => quenchedLaw ω 0) M.P` (39–43) | SOURCE | l.96–131 |
| C1.a | field `forall_aemeasurable`: the rescaled path is an a.e.-measurable map into `D` with its Borel σ-algebra, for **every** `T : ℝ≥0` | TYPING | implicit in "convergences hold under $P_\omega$ … in the space $D$" |
| C1.b | field `aemeasurable_limit`: same for the Brownian path | TYPING | same |
| C1.c | field `tendsto`: weak convergence of the laws along `atTop` | SOURCE | l.96 `as $T\to\infty$`, `⇒` |
| C2 | `TendstoInDistribution … (fun _ => annealedLaw m.dfix 0) M.P` (44–47), fields as C1.a–c | SOURCE | l.132 first sentence; l.86–92 |
| C3 | `∀ (T : ℝ≥0) (i : Axis), MemLp (fun q => scaledPath (spatialScale m.dfix m.logExponent T) T q.2 1 i) 2 (annealedLaw m.dfix 0)` (48–52) | **NOT IN SOURCE** literally. Implied by "covariance matrix" (l.132) for large T; goes beyond the source for `T ≤ 1`. True. See D1, R4. | — |
| C4 | `∀ i j : Axis, Tendsto (fun T => cov[… i, … j; annealedLaw m.dfix 0]) atTop (𝓝 (cov[fun w => M.scaledPath m.limitCoeff w 1 i, fun w => M.scaledPath m.limitCoeff w 1 j; M.P]))` (53–62) | SOURCE | l.132 second sentence |

---

## 3. Refutation attempts, point by point

Each item states the attack, the evidence and the outcome. Lean evidence names refer to the
scratch files listed in §8; every one of them compiles with axioms
`[propext, Classical.choice, Quot.sound]` only.

### (a) Normalisations, constants, oriented coordinates — not refuted

* `spatialScale` (`ScaledPath.lean:57–58`): `if (i : ℕ) < dfix then Real.sqrt (T * Real.log T ^ γ) else Real.sqrt T`.
  `#print` with `pp.numericTypes`: `γ : ℝ`, so `^` is `Real.rpow`; application binds tighter than
  `^`, which binds tighter than `*`. Checked: `spatialScale dfix γ T i = Real.sqrt (T * Real.rpow (Real.log T) γ)` for an oriented `i` (`A02`).
* `logExponent` elaborates to `(1 : ℝ)`, `(2 / 3 : ℝ)`, `(1 / 2 : ℝ)`; `two.logExponent ≠ 0`, `three.logExponent ≠ 0` proved (`A02`). No natural-number division.
* `limitDeviation` elaborates to `Real.pi ^ (-(1 / 2 : ℝ))`, `((3 : ℝ) / ((2 : ℝ) * Real.pi)) ^ (1 / 3 : ℝ)`, `((2 : ℝ) / Real.pi) ^ (1 / 4 : ℝ)`. Checked: `one.limitDeviation ^ 2 = 1 / π`, `two.limitDeviation ^ 3 = 3 / (2π)`, `three.limitDeviation ^ 4 = 2 / π` (`A02`).
* Indexing: `∀ i : Fin 3, (i : ℕ) < one.dfix ↔ i = 0`; `< two.dfix ↔ i = 0 ∨ i = 1`; always `< three.dfix` (`decide`, `A02`). This is the paper's `i ≤ d_fix` with 1-based `i`.
* The candidate at `one`, `two`, `three` is *definitionally* the statement with the explicit vectors
  `![√(T log T), √T, √T]` / `![π^(-1/2), 1, 1]`, `![√(T (log T)^(2/3)), √(T (log T)^(2/3)), √T]` / `![(3/(2π))^(1/3), (3/(2π))^(1/3), 1]`,
  `![√(T (log T)^(1/2)) ×3]` / `![(2/π)^(1/4) ×3]` (`A11`: `simp only [spatialScale_*, limitCoeff_*]; rfl`).
* Independent plausibility check of constants *and* clock rate (mine, heuristic): with one jump per axis at rate 1,
  the self-consistent second-moment equation gives variance `1/π`, `c³ = 3/(2π)`, `c⁴ = 2/π` for `d_fix = 1,2,3`, as in the theorem and as in the proof (`main.tex` 1986, 2010, 2136). A clock of rate 1 instead of 3 would contradict the free-coordinate limit `B_i`.

### (b) Environment — not refuted

* Sample space `Environment dfix := (i : OrientedAxis dfix) → TransversePlane i.1 → Bool` with the product σ-algebra (`MeasurableSpace.pi`, `#synth`), `OrientedAxis dfix = {i : Fin 3 // (i:ℕ) < dfix}`, `TransversePlane i = {x // x i = 0}`: this is `∏_{i ≤ d_fix} {-1,1}^{U_i}`.
* `environmentLaw dfix = Measure.infinitePi fun i => Measure.infinitePi fun _ => fairOrientation`, `fairOrientation = 2⁻¹ • (dirac false + dirac true)`. `Measure.infinitePi` is the product measure (Mathlib `ProductMeasure.lean:358`; its `if` is on "all factors are probability measures", true here). Checked: every coordinate has law `fairOrientation`, `ℙ(ω i u = true) = 1/2`, independence across axes and across the lines of an axis (`A09`).
* `drift ω x i = if h : (i:ℕ) < dfix then sgn (ω ⟨i,h⟩ (transverse i x)) else 0`. Checked: `(transverse i x : Lattice) = x - x i • unitVec i`; `drift ω (x + n • unitVec i) i = drift ω x i`; values `±1` on oriented axes and `0` on free axes; at a point `u` of `U_i` it is `sgn (ω i u)` (`A03`, `A04`). The `else 0` branch is the source's own `ω(x,i)=0 for i>d_fix`.

### (c) The walk — not refuted

Construction: `quenchedLaw ω start = gapLaw.prod (skeletonLaw ω start)` on
`WalkSpace = (ℕ → ℝ) × (ℕ → Axis × Bool)`; `continuousPath start z t = walkState start z.2 ((realizedJumpClock z.1).count t)`.

* Rates: `jumpRate ω x (i,true) = (1 + ω(x,i))/2`, `jumpRate ω x (i,false) = (1 − ω(x,i))/2`; `spatialJump (i,true) = e_i`, `(i,false) = −e_i`; each axis has total probability `1/3` (`A03`); `jumpRate_sum = 3` (library).
* Jump chain: first move `skeletonLaw_first_move` (library). **Every later move** (not in the library; my check `A07`):
  `(skeletonLaw ω start).map (fun C => (frestrictLe k C, C (k+1))) = (skeletonLaw ω start).map (frestrictLe k) ⊗ₘ nextChoiceKernel ω start k` and
  `nextChoiceKernel ω start k (frestrictLe k C) {c} = ENNReal.ofReal (jumpRate ω (walkState start C (k+1)) c / 3)`.
  So the positions form the Markov chain with transition probabilities rate/3, started at `start`.
* Holding times: `gapLaw = Measure.infinitePi fun _ => expMeasure 3`. `expMeasure r = gammaMeasure 1 r = volume.withDensity (gammaPDF 1 r)` with density `r * exp (-(r * x))` on `x ≥ 0` (Mathlib `Exponential.lean:96`, `Gamma.lean:45`): `r` is a **rate**. Checked: `gapLaw {g | g n ≤ x} = ofReal (1 − exp (−(3x)))`, the gaps are independent, the clock is independent of the jump chain under `quenchedLaw`, with the right marginals (`A08`).
* Count convention: `count t = Nat.find (∃ n, t < jumpTime n)`, `jumpTime n = g 0 + … + g n`. Checked for good gaps: `continuousPath start (g,C) t = start` for `t < g 0` (the first holding time is present), and `= walkState start C (n+1)` for `arrivalTime g n ≤ t < arrivalTime g (n+1)` (jump at the arrival time included, right-continuous) (`A08`); càdlàg for every sample point (`isCadlagPath_continuousPath`, library).
* Start: `quenchedLaw ω 0`, `annealedLaw m.dfix 0` and `scaledPath` (which hard-codes `continuousPath 0`) all use the origin; `continuousPath_zero` (library).

A jump chain with probabilities `q(x,y)/q(x)` run on independent exponential holding times of
parameter `q(x) ≡ 3` is the textbook definition of the (non-explosive) continuous-time chain
with generator `(rates)` (e.g. Norris, *Markov Chains*, §2.6, equivalent forms in §2.8; cited
from memory, section numbers not re-checked), and it is literally the description in
`main.tex` l.78 and l.144. The generator / `(qtrans)` form is not stated in Lean: Ruling R3,
Defect 3.

### (d) Fallbacks and junk values — not refuted

* `realizedJumpClock g = if hg : GoodGaps g then goodJumpClock g hg else JumpClock.regularClock` (`Walk.lean:82–83`). `¬GoodGaps` is null: `ae_goodGaps`, `ae_goodGaps_quenchedLaw` (library, sorry-free); also null under the annealed law, and `{g | GoodGaps g}` is measurable (`A08`). All four conjuncts are statements about laws/integrals, so the fallback cannot change them.
* Normalisation for small `T`: for **every** `T ∈ [0,1]`, every model and every oriented `i`, `spatialScale m.dfix m.logExponent T i = 0` (`A13`: `Real.log T ≤ 0`, real powers of a negative base, `Real.sqrt` of a nonpositive number), so by `0⁻¹ = 0` the oriented coordinates of the "rescaled" path are identically `0` there. For `T > 1` the normalisation is positive (`A11`). The junk region is invisible to `atTop`; it is touched only by C1.a/C2.a (measurability for all `T`, true) and by C3 (D1).
* `choiceWeight = ENNReal.ofReal (jumpRate/3)`: no truncation, `jumpRate_nonneg` (library). `PMF.ofFintype` carries the proof that the weights sum to 1. `Measure.map` of a non-measurable map and `cov` of non-integrable variables are guarded by the fields of `TendstoInDistribution` and by C3.

### (e) Annealed law — not refuted

`annealedLaw dfix start = environmentLaw dfix ⊗ₘ quenchedKernel dfix start` and
`quenchedKernel dfix start ω = quenchedLaw ω start` (`quenchedKernel_apply`, library). Mathlib:
`(μ ⊗ₘ κ) s = ∫⁻ a, κ a (Prod.mk a ⁻¹' s) ∂μ` (`MeasureCompProd.lean:61`). This is
`ℙ(dω) P_ω(dz)` on `Environment × WalkSpace`; `lintegral_annealedLaw` and `fst_annealedLaw`
(library) say the same. The path is a measurable function of `z`, so the law of the rescaled
path under it is the law under `𝐏` of the paper.

### (f) Skorokhod space and J₁ — not refuted (rests on a cited theorem, not on Lean)

* `SkorokhodSpace E`: `toFun : ℝ≥0 → E`, right-continuous at every `t` (`ContinuousWithinAt toFun (Ioi t) t`), a left limit at every `t` (`∃ l, Tendsto toFun (𝓝[<] t) (𝓝 l)`, vacuous at `0` because `Iio 0 = ∅` in `ℝ≥0`). With `ext`, this is exactly `D([0,∞), E)`.
* `IsJ1Limit x y := ∃ e : ℕ → (ℝ≥0 ≃o ℝ≥0), ∀ H ε, 0 < ε → ∀ᶠ n in atTop, (∀ t, edist (e n t) t < ε) ∧ ∀ t ≤ H, edist (x t) (y n (e n t)) < ε`.
  Billingsley, *Convergence of Probability Measures* (2nd ed.), §16, Theorem 16.1: `x_n → x` in `D[0,∞)` iff there are `λ_n ∈ Λ_∞` (continuous increasing maps of `[0,∞)` onto itself) with `sup_{t<∞} |λ_n t − t| → 0` and, for each `m`, `sup_{t≤m} |x_n(λ_n t) − x(t)| → 0`.
  Comparison: order isomorphisms of `[0,∞)` are exactly the continuous increasing bijections; the supremum of `|λ_n t − t|` is over the whole half-line in both; in both the **approximating** path is composed with the time change (`y n (e n t)` against `x t`) and the limit is not; `∀ᶠ` distributes over the conjunction, so the single quantifier block is the conjunction of the two limits; `ε = ∞` is harmless.
  How I checked the literature: I stated the theorem from memory and then compared with two online texts.
  (i) An automated text extraction of a scanned copy of the book ([copy consulted](https://www.ceremade.dauphine.fr/~bouchard/pdf/Billi.pdf)) confirms the definition of `Λ_∞`, the shape of Theorem 16.1 (time changes `λ_n ∈ Λ_∞`, one condition on them and one "for each m"), Theorem 16.3 and Theorem 16.6. The two displayed formulas are missing from the extraction (they are numbered (16.5)–(16.6) there); the proof text, garbled by character recognition, reads as a supremum over all `t` of `|λ_n t − t|` tending to `0` and as `‖x_n λ_n − x‖` on `[0,c]` tending to `0`.
  (ii) A recent paper ([arXiv:2609.18503](https://arxiv.org/pdf/2609.18503), proof of its Proposition 2.5) uses the same characterisation with clean formulas, citing Jacod–Shiryaev, Chapter VI, Theorem 1.14(a): from `f_n → f` in J₁ on `D(ℝ₊)` it takes strictly increasing `λ_n` with `λ_n(0) = 0`, `λ_n(t) → ∞`, `sup_{t∈ℝ₊} |λ_n(t) − t| → 0` and `sup_{t∈[0,K]} ‖(f_n∘λ_n)(t) − f(t)‖ → 0` for every `K`.
  Both agree with `IsJ1Limit` on the three points that could go wrong: the supremum for the time changes is over the whole half-line, the sequence (not the limit) is composed with the time change, and the second supremum is over compact intervals. I did not have the printed second edition in front of me; a reader who has it should confirm the two displays of Theorem 16.1.
* Topology: `IsOpen U := ∀ x ∈ U, ∀ y, x.IsJ1Limit y → ∀ᶠ n in atTop, y n ∈ U`.
  **Claim: this is the J₁ topology `τ`.** Proof. (1) By Theorem 16.1 (with the Euclidean norm in place of `|·|`), `y_n → x` in `τ` iff `x.IsJ1Limit y`. (2) Hence the Lean-open sets are exactly the `τ`-sequentially open sets. (3) `τ` is metrisable (Billingsley's metric `d°_∞`; the space is separable and complete by his Theorem 16.3), hence first countable, hence sequential: sequentially open = open. ∎
  Consequently the continuous functions, the Borel σ-algebra and weak convergence are those of J₁. (Direct variant for weak convergence: a bounded `f` is continuous for the Lean topology iff `f (y n) → f x` along every `IsJ1Limit` sequence, iff it is `τ`-continuous.)
* `EuclideanSpace ℝ (Fin 3)`: `#synth` gives `PiLp.instPseudoEMetricSpace 2`; `dist x y = √(∑ i, (x i − y i)²)` (`A04`). The sup-norm is bi-Lipschitz equivalent, so `IsJ1Limit`, the topology and the Borel sets are the same as for `Fin 3 → ℝ`; coordinates are accessed by `x i`. It does not matter.
* Machine-checked sanity of the encoding (`A06`): `IsJ1Limit` forces `y n 0 → x 0`; if the limit is continuous it forces `y n t → x t` for every `t`; evaluation at `0` is continuous for the instance topology, so the topology is not indiscrete. It is not discrete either: by the library's `IsJ1Limit.of_locallyUniform` the constant paths `1/n` converge to the constant path `0` (this last remark is an argument, I did not run it in Lean).

What is **not** machine-checked: step (1)/(3), i.e. that this sequential topology is metrisable
with exactly these convergent sequences. See D2, R2.

### (g) `TendstoInDistribution` — not refuted

Mathlib `ConvergenceInDistribution.lean:64–71`: fields `forall_aemeasurable`, `aemeasurable_limit`,
`tendsto : Tendsto (β := ProbabilityMeasure E) (fun n => ⟨(μ n).map (X n), _⟩) l (𝓝 ⟨μ'.map Z, _⟩)`.
The topology on `ProbabilityMeasure E` is the weak one (`ProbabilityMeasure.lean:289–290`); from C1 I
derived convergence of `∫ f` for every bounded continuous `f` on the path space, and measurability
with respect to `borel _` of the J₁ instance (`A05`). The filter is `atTop` on `ℝ≥0`: `T → ∞`
through real values, as in the paper (l.2062). In C1 the quantifier `∀ᵐ ω ∂environmentLaw m.dfix`
is **outside** the convergence: one null set of environments for the whole family in `T`.

### (h) Brownian model — not refuted

* `IsStandardBrownian B P`: jointly Gaussian over `Axis × ℝ≥0` (Mathlib `IsGaussianProcess`: every finite family has a Gaussian law, which includes a.e.-measurability), mean `0`, `cov[B i s, B j t] = δ_ij min(s,t)`, every path continuous. These fix the finite-dimensional laws of three independent standard real Brownian motions started at `0`. Checked (`A10`): the three coordinate processes are independent (`IsGaussianProcess.iIndepFun_of_covariance_eq_zero`); each is `IsBrownianReal` in Mathlib's sense (library lemma); `B i 0 = 0` a.s.; `B i t ∼ gaussianReal 0 t` (mean 0, variance `t`).
* Quantifying over all `StandardBrownianModel` is the reading of "Let B be standard Brownian motion": the conclusion depends only on the law of the path on `D`, and that law is determined by the finite-dimensional laws (cylinder sets generate the Borel σ-algebra, Billingsley Thm 16.6(iii)), so it is the same for every `M`. Restricting to `Ω : Type` and to all-paths-continuous versions loses nothing at the level of laws (R1).
* The class is not empty: `nonempty_standardBrownianModel`, axioms `[propext, Classical.choice, Quot.sound]`.
* Consumption: `cov[fun w => M.scaledPath σ w 1 i, fun w => M.scaledPath σ w 1 j; M.P] = if i = j then σ i * σ j else 0` (`A05`, `A12`), i.e. the right-hand side of C4 is `diag(σ_i²)`.

### (i) Covariance clause and the `MemLp` conjunct — not refuted; one ruling

* C4 is the statement of l.132: entrywise convergence of the 3×3 matrix `Cov_𝐏(X_i(T)/a_i, X_j(T)/a_j)` to `Cov(σ_i B_i(1), σ_j B_j(1)) = δ_ij σ_i²`. From the candidate at `one` I derived: annealed variance of `X₁(T)/√(T log T)` tends to `1/π`; covariance of an oriented and a free coordinate tends to `0`; variance of `X₂(T)/√T` tends to `1` (`A12`).
* Mathlib `covariance X Y μ = ∫ ω, (X ω − μ[X]) * (Y ω − μ[Y]) ∂μ` (`Covariance.lean:44`), with the Bochner convention that a non-integrable integrand integrates to `0`. Without an integrability clause, an **off-diagonal** entry could "converge to `0`" through that junk value (the limit of every off-diagonal entry is `0`); a diagonal entry could not (junk `0 ≠ σ_i² > 0`). In this model the position is bounded by the number of jumps, so no junk actually occurs, but the reader cannot see that from C4 alone.
* Decision: C3 is a **harmless explicit integrability clause**, true, and implied by the source's use of "covariance matrix". It is what the audit method asks for when a conclusion uses an integral-defined quantity. It is not a statement defect. The only part beyond the source is its range `∀ T : ℝ≥0`: for `T ≤ 1` it speaks about the junk-normalised variable (true, and for oriented coordinates trivially so). See D1 for an optional sharper form and R4 for the ruling.

### (j) Vacuity and triviality — not refuted

* Binder types are inhabited (`A12`); the statement, taken as a `Prop`, depends on no `sorry` and no extra axiom (`A05`: `#print axioms Stmt`); the byte-identical copy of the candidate elaborates with the single warning `declaration uses sorry` at 38:8 (`A00`).
* Not trivially false through measurability: the Borel σ-algebra of J₁ on `D([0,∞),ℝ³)` is generated by the evaluations at a dense set of times (Billingsley Thm 16.6(iii)). `z ↦ scaledPath a T z` has measurable evaluations for every `T ≥ 0` and every constant `a` (the count is a measurable function of the gaps, `GoodGaps` is a measurable event), so C1.a/C2.a hold. For any `M`, each `B i t` is a.e.-measurable (Gaussian law), so the path map agrees a.e. with a map whose evaluations at rational times are measurable: C1.b/C2.b hold for every `M`.
* Not trivially true: the topology is J₁ (f), neither discrete nor indiscrete; C4 produces the specific numbers `1/π`, `1`, `0`.
* Universes: `StandardBrownianModel : Type 1`, `Ω : Type`; no universe parameter in the theorem.

### (k) Stronger or weaker than the source — one item

* "for each d_fix ∈ {1,2,3}" = `(m : LineModel)`; "in each case" = the same `m` in C3–C4; "the same convergences hold under the annealed law" = C2 with the same normalisation and limit.
* Stronger than the literal text: C3 (true, D1/R4); measurability clauses C1.a–b, C2.a–b for every `T ≥ 0` (typing).
* Weaker than the literal text: nothing found. (`Ω : Type` and all-paths-continuous restrict the universally quantified `B`, without loss at the level of laws.)

---

## 4. Definition verdicts

Source line numbers refer to `paper/main.tex`. "Lib" = proved in the project; "A0x" = my transient check.
Where several small definitions share one block, every line of the block applies to each of them.

The audit method fails automatically any definition that uses an `if`/`dite`/default branch
outside the source domain to paper over missing mathematics. I looked at every such branch
reachable from the statement and none is of that kind:

* `drift` (`else 0`), `spatialScale` and `limitCoeff` (`if (i:ℕ) < dfix`): the source's own case split (l.63, l.98–131).
* `realizedJumpClock` (`else JumpClock.regularClock`): taken only on an event that is **proved** null (`ae_goodGaps`), and every use in the statement is a law, an almost-sure statement or an integral. Nothing is deferred.
* `Measure.infinitePi` (`else 0` when a factor is not a probability measure), `Measure.map` (`0` for a non-measurable map), Bochner integrals and `cov` (`0` when not integrable): Mathlib conventions; the guards hold or are part of the conclusion (C1.a–b, C2.a–b, C3).
* `Real.log`, real powers, `Real.sqrt`, `⁻¹` at `T ≤ 1`: Mathlib conventions giving normalisation `0` (`A13`); outside the source domain and invisible to `T → ∞`. They surface only in C3 and in the measurability fields (Defect 1).

### `OrientedLines/Path/Skorokhod.lean`

```
SkorokhodSpace (36–40)                                   compared with l.96
BODY_MATCH: OK — functions on ℝ≥0, right-continuous everywhere, left limit everywhere (vacuous at 0)
PUBLIC_CARRIER: OK — any topological E; used at EuclideanSpace ℝ (Fin 3)
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
SkorokhodSpace.IsJ1Limit (56–59)                         compared with l.96 and Billingsley Thm 16.1
BODY_MATCH: OK — same time changes, same global sup, sequence composed with the time change, sup over [0,H]
PUBLIC_CARRIER: OK — pseudo-e-metric E, sequences indexed by ℕ
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL — literal transcription of the cited characterisation; sanity A06
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
instance TopologicalSpace (SkorokhodSpace E) (63–72)     compared with l.96 ("Skorokhod J₁ topology")
BODY_MATCH: OK — sequentially open sets of IsJ1Limit = J₁-open sets (argument in §3(f))
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: OK — the three axioms of a topology are proved in the instance; no choice
CHARACTERIZATION: OK on paper only — equality with the metric J₁ topology uses Billingsley Thm 16.1 and metrisability; no Lean theorem states it (D2, R2)
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS (conditional on R2)
```
```
instance MeasurableSpace / BorelSpace (75, 77)           compared with l.96 (laws on D)
BODY_MATCH: OK — `borel _` of the topology above (A04: `rfl`)
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
SkorokhodSpace.ofContinuous (107–110)                    compared with l.105–129 (limit paths)
BODY_MATCH: OK — a continuous function as a càdlàg path; `ofContinuous_apply` is `rfl`
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
SkorokhodSpace.ofCadlag (117–143)                        compared with l.100–125 (t ↦ X(Tt))
BODY_MATCH: OK — `toFun t := X (c * t)`; càdlàg proved, constant path for c = 0
PUBLIC_CARRIER: OK — c : ℝ≥0, X càdlàg on ℝ
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```

### `OrientedLines/Path/JumpClock.lean`

```
JumpClock (33–37)                                        compared with l.73–78
BODY_MATCH: OK — positive, strictly increasing, unbounded jump times (non-explosive)
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
JumpClock.count (44)                                     compared with l.73–78 (right-continuous chain)
BODY_MATCH: OK — least n with t < jumpTime n = number of jump times ≤ t
PUBLIC_CARRIER: OK — all real t (0 before the first jump, also for t < 0)
WELL_DEFINEDNESS: OK — `Nat.find` on the field `unbounded`
CHARACTERIZATION: OK — Lib: count_eq_zero_iff, count_eq_succ_iff, count_jumpTime (70–86)
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
JumpClock.IsCadlagPath (120–122)                         compared with l.96
BODY_MATCH: OK — right-continuous and with left limits at every real time
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
JumpClock.regularClock (287–296)                         no source counterpart (fallback clock only)
BODY_MATCH: OK — jump times 1,2,3,…; used only on the null event ¬GoodGaps
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: OK — Lib: ae_goodGaps (ClockGood.lean:111)
DEFINITION_VERDICT: PASS
```

### `OrientedLines/Model/Environment.lean`

```
Lattice (26), Axis (29), unitVec (32)                    compared with l.55
BODY_MATCH: OK — ℤ³ as Fin 3 → ℤ, axes Fin 3 (0-based), e_i = Pi.single i 1
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
sgn (35)                                                 compared with l.57 ({-1,1})
BODY_MATCH: OK — true ↦ 1, false ↦ −1 (the law is symmetric, the labelling is immaterial)
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
OrientedAxis (38)                                        compared with l.57, l.63 (i ≤ d_fix)
BODY_MATCH: OK — {i : Fin 3 // (i:ℕ) < dfix}; A02 `decide` for dfix = 1,2,3
PUBLIC_CARRIER: OK — any dfix : ℕ; used at m.dfix ∈ {1,2,3}
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
TransversePlane (41), transverse (44–45)                 compared with l.55, l.63
BODY_MATCH: OK — U_i = {x // x i = 0}; projection x ↦ x − x_i e_i (A03)
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
Environment (48)                                         compared with l.57, l.59
BODY_MATCH: OK — ∏_{i ≤ d_fix} {-1,1}^{U_i}, product σ-algebra
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
fairOrientation (51–52)                                  compared with l.57, l.61
BODY_MATCH: OK — ½(δ_false + δ_true); A03: mass 2⁻¹ on each value
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
environmentLaw (62–64)                                   compared with l.57–62
BODY_MATCH: OK — product over oriented axes of products over U_i of the fair law
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: OK — Mathlib infinitePi; its guard (all factors probability measures) holds
CHARACTERIZATION: OK — A09: fair marginals, independence across axes and across lines
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
drift (72–73)                                            compared with l.63–66
BODY_MATCH: OK — ω(x,i) = ω(x − x_i e_i, i) for i ≤ d_fix, 0 for i > d_fix (the dite is the source's case split)
PUBLIC_CARRIER: OK — all x ∈ ℤ³, all i
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL — A03/A04: constant along lines, values ±1 / 0
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```

### `OrientedLines/Model/JumpChain.lean`

```
Choice (28), spatialJump (31)                            compared with l.75
BODY_MATCH: OK — move (i, ±) with displacement ±e_i (A03)
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
jumpRate (34–35)                                         compared with l.75, l.83, l.144
BODY_MATCH: OK — (1 ± ω(x,i))/2 (A03)
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL — Lib: jumpRate_nonneg, jumpRate_sum (= 3)
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
choiceWeight (69–70), choicePMF (81–82)                  compared with l.78
BODY_MATCH: OK — probability rate/3 of each move; axis uniform (A03)
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: OK — Lib: choiceWeight_sum = 1; ofReal of a nonnegative number
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
walkState (88–89), prefixState (100–101)                 compared with l.73 ("starting at the origin")
BODY_MATCH: OK — start + sum of the first k displacements; A07: prefixState of moves 0..k = walkState (k+1)
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
nextChoiceKernel (104–106)                               compared with l.78
BODY_MATCH: OK — law of move k+1 given moves 0..k = choicePMF at the position reached
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: OK — kernel on a finite space; Markov instance proved
CHARACTERIZATION: N/A_LITERAL — Lib: nextChoiceKernel_apply; A07: nextChoice_along
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
skeletonLaw (115–116)                                    compared with l.73–78
BODY_MATCH: OK — Ionescu–Tulcea law: first move from choicePMF ω start, then nextChoiceKernel
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: OK — Mathlib Kernel.trajMeasure (Traj.lean:763); probability instance
CHARACTERIZATION: OK — first move: Lib skeletonLaw_first_move (157); every later move: A07 skeleton_step (not yet in the library, D3)
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```

### `OrientedLines/Model/JumpChainKernel.lean`

```
skeletonKernel (187–189)                                 compared with l.86–92
BODY_MATCH: OK — `toFun ω := skeletonLaw ω start`; the auxiliary kernels (49, 74, 88, 107) enter only the proof of measurability
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: OK — Lib: measurable_skeletonLaw (164), sorry-free
CHARACTERIZATION: N/A_LITERAL — Lib: skeletonKernel_apply is `rfl`
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```

### `OrientedLines/Model/Walk.lean`

```
ClockSpace (33), WalkSpace (36)                          auxiliary sample space; source has none (R3)
BODY_MATCH: OK — sequences of holding times × sequences of moves, product σ-algebra
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
gapLaw (42–43)                                           compared with l.78 ("total jump rate is three")
BODY_MATCH: OK — i.i.d. exponential holding times of RATE 3 (density 3·exp(−3x))
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: OK — infinitePi guard holds (rate 3 > 0)
CHARACTERIZATION: OK — Lib: map_eval_gapLaw (ClockGood.lean:42); A08: independence, distribution function 1 − exp(−3x)
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
arrivalTime (50–51), GoodGaps (61–63), goodJumpClock (66–74)   compared with l.73–78
BODY_MATCH: OK — n-th jump at g 0 + … + g n (first holding time present); positivity and non-explosion
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: OK — JumpClock fields proved from GoodGaps
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
realizedJumpClock (82–83)                                compared with l.73–78
BODY_MATCH: OK — the clock of partial sums on GoodGaps; a fixed clock on the complement
PUBLIC_CARRIER: OK — total on ℕ → ℝ; the default branch is taken only on a null event
WELL_DEFINEDNESS: OK — Lib: ae_goodGaps (ClockGood.lean:111) shows the branch is a null event
CHARACTERIZATION: OK — Lib: realizedJumpClock_of_good
CHOICE_INDEPENDENCE: OK — every exported use is a law, an a.e. statement or an integral; Lib: ae_goodGaps_quenchedLaw; A08: ae_good_annealed
DEFINITION_VERDICT: PASS
```
```
continuousPath (91–92)                                   compared with l.73–78
BODY_MATCH: OK — X(t) = jump chain after the number of jumps up to and including time t
PUBLIC_CARRIER: OK — all real t (constant = start for t < first jump)
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: OK — Lib: continuousPath_zero, continuousPath_at_arrival, isCadlagPath_continuousPath; A08: path_before_first, path_between
CHOICE_INDEPENDENCE: OK — through realizedJumpClock
DEFINITION_VERDICT: PASS
```
```
quenchedLaw (116–117)                                    compared with l.73–85
BODY_MATCH: OK — holding times independent of the jump chain, which is legitimate because the total rate is constant
PUBLIC_CARRIER: OK — a law on WalkSpace, not on path space (R3)
WELL_DEFINEDNESS: OK — product of two probability measures
CHARACTERIZATION: OK as the textbook jump-chain/holding-time definition of the chain with generator (rates); the generator and (qtrans) forms are not stated in Lean (R3, D3). A08: marginals and independence
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS (conditional on R3)
```
```
quenchedKernel (125–126), annealedLaw (137–138)          compared with l.86–92
BODY_MATCH: OK — ℙ(dω) P_ω(dz)
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: OK — kernel measurability from skeletonKernel
CHARACTERIZATION: OK — Lib: quenchedKernel_apply, fst_annealedLaw, lintegral_annealedLaw
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```

### `OrientedLines/Model/ScaledPath.lean`

```
rescale (26–27)                                          compared with l.99–125
BODY_MATCH: OK — (x_i / a_i)_i as a point of Euclidean ℝ³ (`rescale_apply` is `rfl`)
PUBLIC_CARRIER: OK — any a; a_i = 0 gives coordinate 0 (Mathlib `0⁻¹ = 0`), reached only for T ≤ 1
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
scaledPath (46–49)                                       compared with l.99–125
BODY_MATCH: OK — t ↦ (X_i(Tt)/a_i)_i started at the origin; `scaledPath_apply` is `rfl`; A11
PUBLIC_CARRIER: OK — start point 0 is hard-coded; the candidate also passes 0 to both laws (note D6)
WELL_DEFINEDNESS: OK — càdlàg proved for every sample point
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
spatialScale (57–58)                                     compared with l.42, l.99–125
BODY_MATCH: OK — √(T (log T)^γ) on oriented coordinates, √T on free ones; natural logarithm, real power
PUBLIC_CARRIER: OK for T > 1 (positive, A11). For T ≤ 1 the oriented value is 0 (A13): outside the source, invisible to T → ∞
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL — Lib: spatialScale_one/two/three (Cases.lean:21–41)
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```

### `OrientedLines/Model/LineModel.lean`

```
LineModel (29–35), dfix (40–43)                          compared with l.55, l.96
BODY_MATCH: OK — three cases with d_fix = 1, 2, 3
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
logExponent (46–49)                                      compared with l.42, l.100, l.111, l.124
BODY_MATCH: OK — 1, 2/3, 1/2 as real numbers (A02)
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
limitDeviation (52–55), limitCoeff (59–60)               compared with l.106, l.117–119, l.128
BODY_MATCH: OK — π^(−1/2), (3/(2π))^(1/3), (2/π)^(1/4) on oriented coordinates, 1 on free ones (A02)
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL — Lib: limitCoeff_one/two/three (Cases.lean:44–60)
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```

### `OrientedLines/Model/Brownian.lean`

```
IsStandardBrownian (32–38)                               compared with l.96
BODY_MATCH: OK — centred Gaussian family with covariance δ_ij min(s,t), continuous paths
PUBLIC_CARRIER: OK — any measurable space and measure (Gaussianity forces a probability measure)
WELL_DEFINEDNESS: N/A_LITERAL — predicate
CHARACTERIZATION: OK — Lib: isBrownianReal (67); A10: independence of the coordinates, start at 0, N(0,t) marginals
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
```
StandardBrownianModel (41–50)                            compared with l.96
BODY_MATCH: OK — a probability space with a process satisfying IsStandardBrownian
PUBLIC_CARRIER: OK — Ω : Type (R1)
WELL_DEFINEDNESS: OK — Lib: nonempty_standardBrownianModel (BrownianExistence.lean:145), sorry-free
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: OK — the conclusions depend on M only through the law of the path, which the predicate determines (§3(h); argument on paper)
DEFINITION_VERDICT: PASS
```
```
StandardBrownianModel.scaledPath (56–60)                 compared with l.105–129
BODY_MATCH: OK — t ↦ (σ_i B_i(t))_i; `scaledPath_apply` is `rfl`
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: OK — continuity from the field `cont`
CHARACTERIZATION: N/A_LITERAL — A05/A12: covariance at time one is diag(σ_i²)
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```

### Mathlib notions (read in `.lake/packages/mathlib/Mathlib/`)

| Notion | Where | What it is |
|---|---|---|
| `MeasureTheory.TendstoInDistribution` | `MeasureTheory/Function/ConvergenceInDistribution.lean:64–71` | a.e.-measurability of every `X i` and of `Z`, and `Tendsto` of the pushforward laws in `ProbabilityMeasure E` (weak topology) |
| `ProbabilityMeasure` topology | `MeasureTheory/Measure/ProbabilityMeasure.lean:289–290, 346` | induced by integration of bounded continuous functions |
| `ProbabilityTheory.covariance` | `Probability/Moments/Covariance.lean:44–45` | `∫ (X − μ[X]) (Y − μ[Y]) ∂μ`; `0` if not integrable |
| `ProbabilityTheory.expMeasure r` | `Probability/Distributions/Exponential.lean:96`, `Gamma.lean:45, 128` | density `r * exp (-(r * x))` on `x ≥ 0`: rate `r` |
| `Measure.infinitePi` | `Probability/ProductMeasure.lean:358` | product measure of probability measures (`0` otherwise; the guard holds here) |
| `Kernel.trajMeasure μ₀ κ` | `Probability/Kernel/IonescuTulcea/Traj.lean:763` | law of the trajectory with initial law `μ₀` and conditional laws `κ n` given the past |
| `IsGaussianProcess` | `Probability/Distributions/Gaussian/IsGaussianProcess/Def.lean` | every finite family has a Gaussian law |
| `gaussianReal μ v` | `Probability/Distributions/Gaussian/Real.lean:222` | mean `μ`, variance `v` |
| `Measure.compProd` | `Probability/Kernel/Composition/MeasureCompProd.lean:61` | `(μ ⊗ₘ κ) s = ∫⁻ a, κ a (Prod.mk a ⁻¹' s) ∂μ` |

---

## 5. DEFECTS

None is blocking.

1. **[note — the only clause not literally in the source]** `/home/claude/approval/InvariancePrinciple.lean:48–52`.
   C3 is true and is the right guard for C4, but (i) the source does not state it, and (ii) it is quantified over all `T : ℝ≥0`, including `T ≤ 1`, where the oriented normalisation is `0` (`A13`) and the paper's normalisation is undefined.
   Optional correction, if the author wants the clause free of junk values: replace lines 48–52 by
   `(∀ (t : ℝ≥0) (i : Axis), MemLp (fun q : Environment m.dfix × WalkSpace => (continuousPath 0 q.2 (t : ℝ) i : ℝ)) 2 (annealedLaw m.dfix 0)) ∧`
   ("the position is square integrable under the annealed law at every time"). It implies the present clause for all `T ≥ 0` and is implied by it for `T > 1` (both directions compile: `A14`). A smaller change is to insert `1 < T →`. Keeping the clause as it is also defensible (R4).

2. **[should-fix, non-blocking — evidence]** `OrientedLines/Path/Skorokhod.lean:56–72`.
   The topology is J₁ by the argument in §3(f), but the library proves nothing that ties it to a metric: only `IsJ1Limit.tendsto` (84), `of_locallyUniform` (92), `const` (101). No change to the statement is proposed. Proposed correction: before sealing, land (they are needed by the proof anyway) (a) uniqueness of `IsJ1Limit` limits in a metric target, (b) `Tendsto y atTop (𝓝 x) ↔ x.IsJ1Limit y` or metrisability, (c) `borel` = σ-algebra generated by the evaluations. My `A06` lemmas (convergence of initial values; pointwise convergence to a continuous limit; continuity of evaluation at 0) can be copied as a first instalment. Until then the identification is an author ruling (R2).

3. **[should-fix, non-blocking — evidence]** `OrientedLines/Model/JumpChain.lean` (after line 162) and `OrientedLines/Model/ClockGood.lean` / `Walk.lean`.
   The library characterises only the first move (`skeletonLaw_first_move`). Proposed correction: land the short lemmas I checked in `A07`/`A08`: the step identity for `skeletonLaw` from Mathlib's `Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure`; `prefixState start (frestrictLe k C) = walkState start C (k+1)`; independence of the holding times; `IndepFun Prod.fst Prod.snd (quenchedLaw ω start)` with its two marginals; the path formulas before the first jump and between jumps; nullity of `¬GoodGaps` under the annealed law. With these, "jump chain with probabilities rate/3 on i.i.d. rate-3 holding times" is machine-checked in full.

4. **[note]** `OrientedLines/Model/Walk.lean:82–83`. Default branch of `realizedJumpClock`. Null event, proved; no change.

5. **[note]** `OrientedLines/Model/Brownian.lean:38, 43`. `cont` asks every path to be continuous and `Ω : Type`. No loss at the level of laws; no change proposed (R1).

6. **[note]** `OrientedLines/Model/ScaledPath.lean:46–49` against candidate lines 43, 47, 52, 59. `scaledPath` hard-codes the start `0` while `quenchedLaw`/`annealedLaw` take a `start` argument; the candidate passes `0` everywhere, so there is no mismatch. Optional: document this in the docstring of `scaledPath`, or give it a `start` argument.

7. **[note — proof obligation, not a discrepancy]** fields `forall_aemeasurable` and `aemeasurable_limit` inside C1 and C2. Proving them needs "Borel σ-algebra of J₁ = σ-algebra of the evaluations" (Billingsley Thm 16.6(iii)), hence separability/metrisability of the sequentially defined topology. True, but a real piece of work that the statement commits the project to.

8. **[note — proof obligation]** C4 uses the centred `cov`; the paper proves limits of second moments (`main.tex` 2066–2078, 2133–2138). The Lean proof needs the extra step `𝐄 X_i(T) = 0` (stationarity of the environment seen from the walker, or the reflection symmetry).

9. **[note — process]** `OrientedLines/Path/Skorokhod.lean` changed during the audit (§0.1). Re-pin by hash at approval.

---

## 6. AUTHOR RULINGS NEEDED

1. **R1 — what "Let B be standard Brownian motion in ℝ³" quantifies over.** Candidate: every `StandardBrownianModel`, i.e. sample space in `Type` (universe 0), all paths continuous, jointly Gaussian with mean 0 and covariance `δ_ij min(s,t)`. Alternatives: almost surely continuous paths plus a modification; a fixed canonical Wiener measure; universe-polymorphic `Ω`. All give the same theorem at the level of laws.
2. **R2 — the J₁ topology as "sequentially open for the convergence of Billingsley's Theorem 16.1".** Correct by that theorem and metrisability, neither of which is proved in Lean. Alternative: define a metric (Billingsley's `d°_∞` or Ethier–Kurtz) and take its topology; heavier, same object.
3. **R3 — the walk as a construction.** `P_ω` is the product of the law of i.i.d. rate-3 holding times and the Ionescu–Tulcea law of the moves, on the auxiliary space `(ℕ → ℝ) × (ℕ → Axis × Bool)`, with `X` a function of the sample point; the paper's `P_ω` is a law on path space named through its generator. Accept the jump-chain description (which is also l.78 and l.144 of the paper) as the definition?
4. **R4 — the square-integrability conjunct C3**: keep as it is (all `T ≥ 0`), restrict to `1 < T`, or replace by the normalisation-free form of Defect 1.
5. **R5 — "annealed covariance matrix"** read as the centred covariance under `𝐏` (Mathlib `cov`), all nine entries, real `T → ∞`; and "covariance matrix of the corresponding Brownian limit" read as that of the limit at time one, `diag(σ_i²)`.
6. **R6 — the null-event clock.** Any total choice on `¬GoodGaps` gives the same theorem; the candidate uses the clock ringing at `1, 2, 3, …`.

---

## 7. Candidate errors or ambiguities in the SOURCE

No error found in lines 40–140. Ambiguities and unstated conventions:

1. l.132, with l.2064–2078 and l.2131–2138: "annealed covariance matrix … converges". The proofs bound and compute second moments (`\mathbf E|X_i(T)-M_{R,i}(T)|^2`, `\mathbf E M_{R,1}(T)^2`) and never mention the annealed mean. The statement is about covariances; the two agree because `𝐄 X(T) = 0`, which is true but not said.
2. l.100–125 with l.132: the normalisations `\sqrt{T\log T}`, `\sqrt{T(\log T)^{2/3}}`, `\sqrt{T(\log T)^{1/2}}` are undefined or zero for `T ≤ 1`; "the rescaled position at time one" is therefore meant for large `T` only. Harmless for the limit.
3. l.132: "the covariance matrix of the corresponding Brownian limit" does not say "at time one".
4. l.55 against l.96: `d_fix` is fixed in §1.1 and then quantified again ("For each"); `Ω`, `ℙ`, `P_ω` depend on it. Harmless.
5. l.73: the path space and regularity of `X` (càdlàg, right-continuous) and the construction of the chain are not stated; standard.
6. l.96: the J₁ topology on `D([0,∞),ℝ³)` (one time change for all three coordinates) is not recalled; standard.
7. l.42 against l.100–125: the abstract writes the normalisations with `t`, the theorem with `T`. Cosmetic.
8. l.59: stray comma after the family `\big(\omega(x,i)\big)_{…}`. Cosmetic.
9. l.67–68: `(\tau_x\omega)(y,i)=\omega(x+y,i)` uses the extension of l.63 on the right-hand side for `y ∈ U_i`; fine once read that way. (The project's new `Model/Translation.lean`, not audited here, formalises exactly this reading.)

Cross-checks of the source that came out consistent: l.144 restates the rates used in Lean; l.1986 and l.2010 give the variances `(3/(2π))^{2/3}`, `\sqrt{2/π}`, the squares of the constants in the theorem; l.2136 gives `1/π`; l.2062 confirms real `T`.

---

## 8. Lean experiments (all under `/home/claude/audit-scratch/`)

Command for each: `export PATH="$HOME/.elan/bin:$PATH"; cd /home/claude/rws-in-randomly-oriented-environments && lake env lean /home/claude/audit-scratch/<file>.lean`. Final outputs are in `final_run.log`.

| File | What it establishes | Outcome |
|---|---|---|
| `A00_candidate_copy.lean` | byte-identical copy of the candidate elaborates | only `declaration uses sorry` at 38:8 |
| `A01_elab.lean` | elaborated type with numeric types and coercions shown; no universe parameter | as expected |
| `A02_numerals.lean` | real exponents and constants, precedence, oriented indices, two junk values | all `example`s compile |
| `A03_env.lean`, `A04_env2.lean` | `transverse`, `drift`, rates, displacements, rate-3 distribution function, instances on the path space, Euclidean distance, axioms of 22 library items | compile; axioms standard |
| `A05_stmt.lean` | statement as a `Prop` has standard axioms only; Borel measurability; weak convergence unfolds to integrals of bounded continuous functions; limit covariance | compile |
| `A06_j1.lean` | three sanity properties of `IsJ1Limit` and of the topology | compile |
| `A07_markov.lean` | transition law of the jump chain at every step | compile |
| `A08_clock.lean` | i.i.d. rate-3 holding times, independence from the jump chain, path convention, null fallback under the annealed law | compile |
| `A09_envlaw.lean` | fair and independent line orientations | compile |
| `A10_bm.lean` | independence of the Brownian coordinates, start at 0, `N(0,t)` marginals | compile |
| `A11_cases.lean` | candidate at `one`/`two`/`three` ⇔ explicit reconstructed statements (`rfl` after the `Cases` lemmas); positivity of the normalisation for `T > 1` | compile |
| `A12_consume.lean` | inhabitation of the binders; from the candidate: variances `1/π`, `1` and covariance `0` for one oriented axis | compile |
| `A13_junk.lean` | oriented normalisation is `0` for every `T ∈ [0,1]` in all three models | compile |
| `A14_memlp_alt.lean` | the normalisation-free integrability clause against C3, both directions | compile |

Two of my own proof scripts in the first version of `A03_env.lean` failed (a `simp` normal form and a missing import); they were auditor slips, were fixed in `A04_env2.lean`, and are recorded in `final_run.log`. No experiment exposed a problem in the candidate or in the project.

---

## 9. Verdict lines

```text
DECLARATION_FIDELITY: PASS
DRAFT_ALLOWLIST: N/A (no manifest yet; the only `sorry` is the proof body, line 63)
PROOF_STATUS: UNPROVED (pre-approval candidate; FROZEN_UNPROVED once manifested)
```

Five-bin counts: SOURCE 6, STANDING 0, TYPING 4, RULED 0, EXCESS 0.
Conclusion: C1, C2, C4 SOURCE; C3 not literally in the source (true, implied; Ruling R4).
Blocking defects: 0. Should-fix: 2 (evidence only). Notes: 7. Rulings requested: 6.

STATEMENT_VERDICT: PASS
