# Under superdeterminism, setting choices are never independent of the universe's initial data

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [002-under-superdeterminism-setting-choices-are-never-independent-try1.lean](002-under-superdeterminism-setting-choices-are-never-independent-try1.lean)

## Result
Take any world that satisfies the superdeterminism hypothesis. In every Bell test in that world, the chosen pair of settings is statistically dependent on the initial data of the universe. Formally, there is a measurable set S of initial-data values and a setting pair (i, j) for which

P(init ∈ S and a = i and b = j) ≠ P(init ∈ S) · P(a = i and b = j).

So no device for selecting settings yields settings that are independent of the universe's initial data, however far back its randomness is traced. This includes devices driven by quasar light emitted billions of years ago. Cosmic Bell tests try to rule out a common cause by pushing it further back in time. Under the hypothesis, pushing it back can never make the settings independent of the initial data.

## How it follows from the hypothesis
1. Fix a test e. The hypothesis supplies `FixedByInitialData`: there is a measurable map g with lam = g(init) almost surely. It also supplies `¬ SettingIndependent`: the hidden variable is correlated with the settings.
2. Suppose the settings were independent of the initial data (`InitIndependent`).
3. Take any measurable set s of hidden-variable values. Because g is measurable, g⁻¹(s) is a measurable set of initial data.
4. Because lam = g(init) almost surely, two pairs of events agree up to a null set:
   - {lam ∈ s, a = i, b = j} and {init ∈ g⁻¹(s), a = i, b = j}
   - {lam ∈ s} and {init ∈ g⁻¹(s)}

   So each pair has equal probabilities (`measure_congr`).
5. Apply the independence assumption from step 2 to S = g⁻¹(s), then rewrite using step 4. This gives P(lam ∈ s, a = i, b = j) = P(lam ∈ s) · P(a = i, b = j) for every s, i and j. That is `SettingIndependent`, which contradicts step 1. So in every test, the settings depend on the initial data.

## Why the hypothesis is needed
The result needs two parts of the hypothesis together:
- **Determinism from initial data:** the hidden variable is a function of the initial data.
- **The conspiracy:** the hidden variable is correlated with the settings.

Without them the result fails. The world `wConst` is a counterexample. It uses the same finite quantum model as the frozen file:
- It keeps the same ensemble, settings, outcomes and quantum statistics, including the CHSH violation.
- Its initial data is constant, though. A constant variable is independent of everything, so the settings are independent of the initial data.

So `Result wConst` fails, and `needs` proves this.

```lean
open MeasureTheory

/-- The setting pair of a Bell test is statistically independent of given initial data. -/
def InitIndependent {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (init : Ω → ℝ)
    (T : BellTest Ω μ) : Prop :=
  ∀ S : Set ℝ, MeasurableSet S → ∀ (i : Fin T.mA) (j : Fin T.mB),
    μ.real {ω | init ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} =
      μ.real {ω | init ω ∈ S} * μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- In every Bell test, the settings are statistically dependent on the initial data. -/
def Result (w : World) : Prop :=
  ∀ e : w.Exp, ¬ InitIndependent w.init (w.test e)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The "Formally…" line does match `Result`. Several of the English claims go further than `Result`:
  - The cosmic-Bell and quasar paragraph ("however far back its randomness is traced", "no device…") is interpretation that `Result` does not contain. `Result` only says the setting pair is correlated with the variable called `init`. It says nothing about devices, causal history or timing.
  - The "Why the hypothesis is needed" section says the result needs both determinism-from-initial-data and the conspiracy (¬SettingIndependent). That is false, as shown in the next point. The `wConst` "counterexample" only shows that `Result` is not a tautology about every `World`. It does not show that the conspiracy part does any work.
- **FROM_WILD.** `Result` follows from one modelling assumption alone: the first half of `FixedByInitialData`, which says (a,b) = s(init) almost everywhere, together with `settings_pos` and `two_le_mA`.
  - Take S = s⁻¹({(i,j)}). Then P(init∈S, a=i, b=j) = P(a=i, b=j) =: p.
  - Independence would force p = p², so p is 0 or 1.
  - But `settings_pos` gives p > 0. Because there are at least two settings, each with positive mass, p < 1. That is a contradiction.
  - So a non-constant function of init is never independent of init. This is elementary probability. It uses neither `¬SettingIndependent`, nor `LocalDeterministic`, nor `QuantumStatistics`, nor `BellViolation`.
  - The proof given goes through lam = g(init) and the conspiracy. That is a more roundabout route to a fact the hypothesis already builds in. The "wild" content (local hidden variables reproducing Bell violations through the conspiracy) is decorative.
  - Put physically: if the settings are by assumption determined by the initial data, they are trivially not independent of it. This restates determinism. It is not a consequence of superdeterminism.
- **NOVELTY.** This is standard. Superdeterminism is defined as the violation of Statistical Independence, with settings fixed by the initial state. That settings depend on the initial conditions is the premise of the framework in Hossenfelder–Palmer, not a result derived from it. The cosmic Bell test literature (arXiv:1808.05966) already frames the remaining loophole exactly this way.
- **Searches:** "superdeterminism measurement settings determined by initial conditions statistical independence violated Hossenfelder Palmer".
- **Verdict:** not worth keeping.

Sources:
- [Rethinking Superdeterminism, arXiv:1912.06462](https://arxiv.org/abs/1912.06462v2)
- [Frontiers in Physics version](https://www.frontiersin.org/journals/physics/articles/10.3389/fphy.2020.00139/pdf)
- [Palmer et al., arXiv:2010.01324](https://arxiv.org/pdf/2010.01324v1)
