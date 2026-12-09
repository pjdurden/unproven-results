# Superdeterministic outcomes are fixed by the initial data but not by the settings, and the hidden variable is not a function of the settings

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [002-superdeterministic-outcomes-are-fixed-by-the-initial-data-bu-try3.lean](002-superdeterministic-outcomes-are-fixed-by-the-initial-data-bu-try3.lean)

## Result
Suppose a world satisfies the superdeterminism hypothesis. Then two things hold.

1. **Predictable from the initial data.** In every Bell test, the pair of outcomes is almost surely a measurable function of the initial data of the universe. Someone who knew those data could predict every outcome of every test.
2. **Not predictable from the settings.** There is a Bell test in which the outcome pair is not almost surely a function of the setting pair. In that same test the hidden variable is not almost surely a function of the setting pair either.

So the conspiracy can only be partial. The hidden variable must depend on the settings, but it cannot simply be read off from them. The information that decides the outcomes is in the initial data, and it goes beyond the record of which settings were chosen.

## How it follows from the hypothesis
1. **Outcomes from initial data.** Local determinism gives A = F(a, λ) and B = G(b, λ) almost surely. "Fixed by initial data" gives (a, b) = s(init) and λ = h(init) almost surely. Putting these together, (A, B) = Φ(init) almost surely, where Φ(z) = (F(s(z).1, h(z)), G(s(z).2, h(z))) is measurable.
2. **Linearity of the Born rule.** bornNum is additive in each tensor factor, and proj O (+1) + proj O (−1) = 1. Together these give no-signalling under QuantumStatistics: P(A = x | i, j) = born(ψ, P_i^x ⊗ 1) does not depend on j, and the same holds for B.
3. **Statistics when outcomes depend only on settings.** Suppose (A, B) = f(a, b) almost surely. Every setting pair has positive, finite measure, so obs(i, j, x, y) is 1 when f(i, j) = (x, y) and 0 otherwise.
4. **The outcome functions become local.** Summing step 3 over the other party's outcome gives an indicator. By step 2 that indicator cannot depend on the remote setting. So f(i, j).1 depends only on i, and f(i, j).2 depends only on j.
5. **The CHSH value is at most 2.** Step 3 gives corr(i, j) = sgn f(i, j).1 · sgn f(i, j).2. After step 4, the CHSH combination is a0b0 + a0b1 + a1b0 − a1b1 with every entry ±1, and its absolute value is at most 2. This contradicts the Bell violation the hypothesis requires.
6. **The hidden variable is not a function of the settings.** If λ = g(a, b), then local determinism would make (A, B) a function of the settings, which step 5 rules out.

## Why the hypothesis is needed
Part 1 fails without the clause that the initial data fix the settings and the hidden variable. The counterexample is the frozen local-deterministic quantum model `test1`, placed in a world whose initial data are constant. Its outcomes are not almost surely constant, because every outcome pair at settings (0, 0) has positive weight, so no function of the initial data can predict them. Part 2 relies on the clauses about quantum statistics and Bell violation: step 5 is exactly where the required violation is contradicted.

```lean
open MeasureTheory

/-- The outcome pair of test `e` is almost surely a measurable function of the initial data. -/
def OutcomesFromInit (w : World) (e : w.Exp) : Prop :=
  ∃ Φ : ℝ → Bool × Bool, Measurable Φ ∧
    ∀ᵐ r ∂w.μ, ((w.test e).A r, (w.test e).B r) = Φ (w.init r)

/-- The outcome pair is almost surely a function of the setting pair alone. -/
def OutcomesFromSettings {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : BellTest Ω μ) : Prop :=
  ∃ f : Fin T.mA × Fin T.mB → Bool × Bool, ∀ᵐ ω ∂μ, (T.A ω, T.B ω) = f (T.a ω, T.b ω)

/-- The hidden variable is almost surely a function of the setting pair alone. -/
def LamFromSettings {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : BellTest Ω μ) : Prop :=
  ∃ g : Fin T.mA × Fin T.mB → ℝ, ∀ᵐ ω ∂μ, T.lam ω = g (T.a ω, T.b ω)

/-- Every test's outcomes are predictable from the initial data, while in some test neither the
outcomes nor the hidden variable are determined by the settings. -/
def Result (w : World) : Prop :=
  (∀ e : w.Exp, OutcomesFromInit w e) ∧
    ∃ e : w.Exp, ¬ OutcomesFromSettings (w.test e) ∧ ¬ LamFromSettings (w.test e)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Part 1 of the English says the outcome pair is almost surely a measurable function of init in every test. That is `OutcomesFromInit`. Part 2 says there is a test where neither the outcome pair nor λ is almost surely a function of the setting pair. That is `¬OutcomesFromSettings ∧ ¬LamFromSettings` in the same test. The line "the conspiracy can only be partial" is commentary. Its claim that λ depends on the settings is just `¬SettingIndependent` from the hypothesis repeated back. Nothing is claimed beyond what Result says.
- **FROM_WILD: NO.**
  - Part 1 just chains the modelling clauses: A = F(a, λ), (a, b) = s(init) and λ = h(init) give (A, B) = Φ(init). That is "determinism implies predictability from the initial data". It uses nothing from superdeterminism, and the clause that does the work, `FixedByInitialData`, is effectively an assumption of determinism.
  - Part 2 never uses the wild clause (`¬SettingIndependent`). It uses only QuantumStatistics and BellViolation. Quantum statistics are no-signalling, so outcomes that are a deterministic function of the settings must be local. Local deterministic ±1 assignments give |CHSH| ≤ 2, which contradicts the violation. The λ half follows from that through LocalDeterministic.
  - So Part 2 is textbook Bell/CHSH reasoning: deterministic no-signalling boxes are local, as in the Popescu–Rohrlich and Barrett et al. analysis of the no-signalling polytope. Quantum mechanics plus a CHSH violation gives it on its own, with or without superdeterminism.
  - Nothing here tests or constrains the conspiracy, i.e. the correlation between λ and the settings.
- **NOVELTY: KNOWN.** Both parts are standard. Determinism gives predictability from initial data. That deterministic no-signalling correlations satisfy CHSH ≤ 2 is folklore in Bell-nonlocality reviews. The search found no paper using the exact "λ is not a function of the settings" wording. But the content is a direct corollary of the standard results, and the measurement-dependence literature already says setting-dependent λ is what lets local deterministic boxes beat 2 (see the 2026 "Bell Experiment, Monadically" toy model).
- **Verdict:** Not worth keeping. It is correct, but it is a restatement of determinism plus Bell's theorem with superdeterminism attached for decoration.

Sources:
- [Rethinking Superdeterminism (arXiv:1912.06462)](https://arxiv.org/pdf/1912.06462)
- [Measurement dependence in a Bell inequality arising from the dynamics of hidden variables (arXiv:2307.07655)](https://arxiv.org/html/2307.07655v2)
- [The Bell Experiment, Monadically (arXiv:2611.26777)](https://arxiv.org/pdf/2611.26777)
- [What does the world look like according to superdeterminism?](https://ar5iv.labs.arxiv.org/html/2009.13908)
- [Friedman et al. 2019 (cosmic Bell / measurement dependence)](https://asfriedman.physics.ucsd.edu/Papers/Friedman+2019a.pdf)
- [arXiv:1809.01307](https://arxiv.org/pdf/1809.01307)
- [Parts and Wholes (arXiv:0811.1027)](https://arxiv.org/pdf/0811.1027)
