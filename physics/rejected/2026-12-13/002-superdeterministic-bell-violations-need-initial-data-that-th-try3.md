# Superdeterministic Bell violations need initial data that the settings do not fix

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [002-superdeterministic-bell-violations-need-initial-data-that-th-try3.lean](002-superdeterministic-bell-violations-need-initial-data-that-th-try3.lean)

## Result
Take any world that satisfies the hypothesis. Then that world contains a Bell test in which the initial data of the universe are not, almost surely, a function of the two measurement settings. No function g satisfies init = g(a, b) almost surely, and this holds even if g is allowed to be non-measurable. So the initial data must fix the settings and also carry more information than the settings themselves.

## How it follows from the hypothesis
1. Take a test T that violates CHSH at settings i, i', j, j'. Suppose init = g(a, b) almost surely for some g.
2. **Fixed by initial data.** The hypothesis gives λ = h(init) almost surely. So λ = h(g(a, b)), which makes λ a function of the settings.
3. **Local determinism.** A = F(a, λ) and B = G(b, λ) almost surely. Then A = α(a, b) and B = β(a, b) almost surely, where α(i, j) = F(i, h(g(i, j))) and β(i, j) = G(j, h(g(i, j))) (`obs_det`).
4. **Deterministic statistics.** P(x, y | i, j) is 1 when (x, y) = (α(i,j), β(i,j)) and 0 otherwise. So E(i, j) = sgn α(i,j) · sgn β(i,j) (`corr_det`).
5. **No-signalling from the quantum statistics.** The two spectral projections of a ±1 observable sum to the identity (`proj_add`). The Born weights are linear in each projector. So P(x | i, j) does not depend on j, and P(y | i, j) does not depend on i (`bornNum_addA/B`, `born_addA/B`).
6. **Combining 4 and 5.** Alice's deterministic outcome α(i, j) cannot depend on j, and β(i, j) cannot depend on i (`alpha_const`, `beta_const`).
7. **Contradiction.** The CHSH combination now has the form u w + u z + v w − v z, with u, v, w, z each equal to ±1. Its absolute value is at most 2 (`chsh_le`). That contradicts the violation, so no such g exists (`core`, `main`).

## Why the hypothesis is needed
The proof uses every part of the hypothesis:
- `FixedByInitialData` ties λ to `init`.
- `LocalDeterministic` ties the outcomes to λ.
- `QuantumStatistics` rules out signalling.
- The Bell violation supplies the contradiction.

The counter-world `wConst` uses the same quantum-reproducing test as the model in the statement, but its initial data are constant. Constant initial data are trivially a function of the settings, so `Result` fails there.

```lean
open MeasureTheory

/-- In some Bell test the initial data of the universe are not (almost surely) a function of
the measurement settings, i.e. they carry information beyond the settings. -/
def Result (w : World) : Prop :=
  ∃ e : w.Exp, ¬ ∃ g : Fin (w.test e).mA × Fin (w.test e).mB → ℝ,
    ∀ᵐ r ∂w.μ, w.init r = g ((w.test e).a r, (w.test e).b r)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English says what `Result` says: some test in the world has `init` that is not almost surely a function of (a, b). The quantifier is over every `g` with no measurability condition, which matches the "even if g is allowed to be non-measurable" remark. The sentence "the initial data must fix the settings" goes beyond `Result`, but it is just the `FixedByInitialData` assumption repeated, so it adds no new claim. The counter-world point (with constant initial data, `Result` fails) is also correct.

**FROM_WILD: NO.** Result does not use the wild part of superdeterminism at all.
- **The defining assumption is never used.** The hypothesis that makes this superdeterminism is `¬ SettingIndependent`: the hidden variables are correlated with the settings. The proof outline (steps 1–7) never mentions it. It uses only `FixedByInitialData`, `LocalDeterministic`, `QuantumStatistics` and the Bell violation.
- **What is left is a textbook fact.** If init = g(a, b), then the hidden variable λ and both outcomes are fixed by the settings. That makes the statistics a deterministic table. The quantum statistics force no-signalling, so the table is a deterministic local strategy, and such strategies satisfy CHSH ≤ 2. The fact being used is "a CHSH violation means the outcomes cannot be fixed by the settings alone".
- **Measurement dependence does no work.** The argument goes through the same way with or without it.
- **The "initial data" packaging is trivial.** Because λ = h(init), "init is not a function of the settings" follows directly from "the outcomes are not a function of the settings". So `Result` adds nothing that is specific to superdeterminism.

**NOVELTY: KNOWN.** It is standard that a CHSH violation rules out outcomes being fixed in advance (determinism) when no-signalling holds. One arXiv review states it as a "known fact": violating CHSH means none of the outcomes in the experiment can be predetermined. Related background is in Fine (1982), Masanes, Acín and Gisin (2006) and the Colbeck–Renner randomness results. The search I ran was `deterministic no-signalling correlations are local satisfy CHSH; Bell violation implies outcomes not determined by settings`. That search did not turn up an explicit statement that "deterministic no-signalling boxes are local"; I'm citing that from background knowledge.

**Verdict:** Not worth keeping. It is a restatement of a known fact that does not depend on superdeterminism.

Sources:
- [arXiv:0903.5042](https://arxiv.org/pdf/0903.5042)
- [arXiv:1006.3680](https://arxiv.org/pdf/1006.3680v1)
- [arXiv:1302.4180](https://arxiv.org/pdf/1302.4180)
- [arXiv:0911.3427](https://arxiv.org/pdf/0911.3427v1)
