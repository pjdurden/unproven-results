# Superdeterministic Bell tests require initial data that is not a.e. constant

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [002-superdeterministic-bell-tests-require-initial-data-that-is-n-try1.lean](002-superdeterministic-bell-tests-require-initial-data-that-is-n-try1.lean)

## Result
In any world that satisfies the hypothesis, the initial data cannot be almost surely constant. For every candidate value `c`, the histories whose initial data differs from `c` have positive probability. So one sharp initial condition cannot host superdeterministic Bell tests. Different setting pairs must come from different initial data, which means the "conspiracy" needs a real statistical spread over initial conditions.

## How it follows from the hypothesis
1. The hypothesis says a Bell violation occurs in some test `e`, so at least one test exists. It also says the initial data fixes the settings in every test: there is a measurable `s` with `(a, b) = s(init)` almost surely.
2. Suppose, for contradiction, that `init = c` almost surely. With step 1 this gives `a = (s c).1` almost surely.
3. Alice has at least two settings (`2 ≤ mA`), so some setting `i` differs from `(s c).1`.
4. Every pair of settings occurs with positive probability (`settings_pos`), so the event `{a = i ∧ b = 0}` has positive measure.
5. That event lies inside `{a ≠ (s c).1}`, which is null by step 2 (`ae_iff`, `measure_mono_null`). This is a contradiction.

## Why the hypothesis is needed
Without the hypothesis, a world can have no Bell tests and a point-mass ensemble: the Dirac measure at 0, with `init` constant at 0. There the initial data is almost surely constant, so `Result` fails. Two parts of the hypothesis drive the argument: some test must exist, and in every test the settings are functions of the initial data. Each test also has at least two settings on each side, and every pair of settings occurs. Together these force the initial data to vary.

```lean
open MeasureTheory

/-- The initial data of the universe is not almost surely equal to any single value. -/
def Result (w : World) : Prop := ∀ c : ℝ, ¬ ∀ᵐ r ∂w.μ, w.init r = c
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The formal Result says ∀c, ¬(init = c a.e.). The English sentence "for every c, the histories whose init ≠ c have positive probability" is exactly equivalent to that, so the core statement matches. The rest of the English claims more than Result does. It says "one sharp initial condition cannot host superdeterministic Bell tests" and that the "conspiracy needs a real statistical spread over initial conditions." Those lines suggest a limit on superdeterminism. The theorem gives no such limit. In this model the ensemble μ is the statistical spread, and the actual settings come from it. That spread is required by `settings_pos` and the setting counts, both of which are built into the `BellTest` structure. Superdeterminism plays no part. The prompt says to answer NO when unsure, and this extra physical reading is enough to make me unsure, so MATCH is NO.
- **From the wild part.** The proof uses only these pieces:
  - At least one test exists (taken from `∃ e, BellViolation`, used only to get a test).
  - The settings are a measurable function of `init` (`FixedByInitialData`, the setting half).
  - `two_le_mA` and `settings_pos`, which are fields of the structure. They are modelling assumptions, not part of the hypothesis.

  The proof never uses `LocalDeterministic`, `QuantumStatistics`, `¬SettingIndependent`, the size of the CHSH violation, or the hidden-variable half of `FixedByInitialData`. The whole argument is this: if X takes at least two values with positive probability and X = s(init) a.e., then init is not a.e. constant. That is basic measure theory, since a function of a constant is constant. Any world where a variable setting is a function of `init` satisfies Result, whether or not the theory is superdeterministic. The setup is ordinary determinism plus variable settings. The wild ingredient, measurement dependence that reproduces Bell violations, does no work. This is a trivial consequence of modelling choices.
- **Novelty.** The underlying fact (a deterministic function of an a.s. constant input is a.s. constant) is textbook. The physics point is also standard in the superdeterminism literature: in a deterministic theory the settings depend on initial conditions, and any statistical-independence talk refers to an ensemble over those initial conditions. Hossenfelder & Palmer and Waegell & McQueen both treat it this way. I found no separate statement of this exact "init is not a.e. constant" result, but nobody would publish it because it is immediate. Search: "superdeterminism initial conditions settings function of initial data must vary statistical independence ensemble". Sources:
  - [Rethinking Superdeterminism (arXiv 1912.06462)](https://arxiv.org/pdf/1912.06462)
  - [From statistical dependence to the space of possible superdeterministic theories (arXiv 2509.23047)](https://arxiv.org/pdf/2509.23047)
  - [Statistical independence and superdeterminism (PhilSci)](https://philsci-archive.pitt.edu/26764/1/Statistical_independence_and_superdeterminism.pdf)
  - [What does the world look like according to superdeterminism? (arXiv 2009.13908)](https://arxiv.org/pdf/2009.13908)
  - [Hossenfelder, Frontiers in Physics review](https://publikationen.ub.uni-frankfurt.de/opus4/files/53529/fphy-08-00139.pdf)
- **Verdict.** Discard. The Lean proof is correct, but the result is trivial and says nothing about superdeterminism.
