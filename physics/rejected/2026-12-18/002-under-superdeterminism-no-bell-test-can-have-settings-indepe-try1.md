# Under superdeterminism, no Bell test can have settings independent of the initial data

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [002-under-superdeterminism-no-bell-test-can-have-settings-indepe-try1.lean](002-under-superdeterminism-no-bell-test-can-have-settings-indepe-try1.lean)

## Result
Suppose every Bell test in a world meets four conditions:
- its outcomes are local and deterministic;
- its settings and hidden variable are fixed by the initial data;
- it reproduces the quantum statistics;
- its settings are not independent of the hidden variable.

Then in no Bell test of that world are the chosen settings statistically independent of the initial data of the universe. For every test there is a measurable set S of initial data and a pair of settings (i, j) with

μ(init ∈ S and settings = (i, j)) ≠ μ(init ∈ S) · μ(settings = (i, j)).

So under this hypothesis there can be no cosmic Bell test whose setting choices carry no statistical information about the cosmic initial conditions. The settings always carry some information about the initial data of the universe.

## How it follows from the hypothesis
1. Fix a test T in the world. Because T is fixed by the initial data, there is a measurable map h with λ = h(init) almost surely.
2. Take any measurable set s of hidden-variable values. The event {λ ∈ s, a = i, b = j} equals the event {init ∈ h⁻¹(s), a = i, b = j} up to a null set. In the same way, {λ ∈ s} equals {init ∈ h⁻¹(s)} up to a null set. So the two events in each pair have the same probability (`real_congr`).
3. The set h⁻¹(s) is measurable because h is measurable. Suppose the settings were independent of the initial data. Applying this to h⁻¹(s) would make the joint probability of the hidden variable and the settings factorise for every s, i and j. That is exactly setting independence of T (`indep_of_init`).
4. The hypothesis says T is never setting-independent. This contradicts step 3, so the settings of T cannot be independent of the initial data (`main`).

## Why the hypothesis is needed
Take the frozen finite quantum model `mkTest tag`, but put it in a world whose initial data is constant (`init = 0`). A constant variable is independent of everything (`const_indep`). So in this world the settings are independent of the initial data, and Result fails (`needs`).

This world breaks the hypothesis because the hidden variable is not a function of the constant initial data, so it is not fixed by the initial data. The conclusion needs that condition together with the condition that settings and hidden variables are never independent.

```lean
/-- Statistical independence of the settings from the initial data of the universe. -/
def InitIndependent {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (init : Ω → ℝ) (T : BellTest Ω μ) : Prop :=
  ∀ s : Set ℝ, MeasurableSet s → ∀ (i : Fin T.mA) (j : Fin T.mB),
    μ.real {ω | init ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} =
      μ.real {ω | init ω ∈ s} * μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- In no Bell test are the settings independent of the initial data. -/
def Result (w : World) : Prop := ∀ e : w.Exp, ¬ InitIndependent w.init (w.test e)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline sentence matches `Result`. It says that for every test some measurable S and some pair (i, j) break factorisation with `init`, which is what ¬`InitIndependent` means. The English adds a claim that is false, though. The "Why the hypothesis is needed" section says the conclusion needs FixedByInitialData *together with* ¬SettingIndependent. It doesn't. The only counter-model given (`needs`, constant `init`) breaks the fixed-by-initial-data condition and nothing else, so it says nothing about whether the setting-dependence condition is needed. The line "no cosmic Bell test whose setting choices carry no statistical information" also overstates what is proved. Only the failure of exact factorisation is proved. Nothing is shown about how big the dependence is, or about any physical quasar-photon mechanism. It just follows from the settings being a function of `init`.
- **FROM_WILD (fatal):** `Result` follows from the modelling assumptions alone, not from the wild part of the hypothesis.
  - `FixedByInitialData` already requires (a, b) = s(init) almost surely.
  - `settings_pos` with mA, mB ≥ 2 makes every setting pair have probability p ∈ (0, 1). It can't be 1 because the other pairs also have positive mass.
  - Take S = s⁻¹({(i, j)}). Then μ(init ∈ S, settings = (i, j)) = p, but μ(init ∈ S)·μ(settings = (i, j)) = p². Since p ≠ p², `InitIndependent` fails.
  - So a non-constant, almost-sure function of init is never independent of init. That is elementary probability. Locality, determinism of outcomes, quantum statistics, Bell violation and ¬SettingIndependent are all unused.
  - The authors' own proof route (λ = h(init), then pull back the dependence) is just the data-processing fact that dependence on f(X) implies dependence on X. It is also roundabout, since the settings being a function of init already gives the conclusion.
  - The physical reading is circular. "Superdeterminism, where settings are fixed by initial data, implies settings depend on initial data" restates the definition.
- **NOVELTY:** This is the defining premise of superdeterminism. Hossenfelder and Palmer define it as giving up Statistical Independence, with settings and hidden variables fixed by the initial state. The cosmic Bell test literature (Handsteiner et al. 2017, Rauch et al. 2018, arXiv:1808.05966) is about *how far back* any such dependence must reach, which is a different question. It does not ask whether the dependence exists. Search used: "superdeterminism settings determined by initial conditions statistical independence violation measurement independence Hossenfelder Palmer".
- **Verdict:** Don't keep it. It is trivial, the result does not depend on the wild hypothesis, and the English misstates what the hypothesis needs.

Sources:
- [Hossenfelder & Palmer, Rethinking Superdeterminism (arXiv:1912.06462)](https://arxiv.org/abs/1912.06462v2)
- [ar5iv HTML version](https://ar5iv.arxiv.org/html/1912.06462)
- [Frontiers in Physics version](https://www.frontiersin.org/journals/physics/articles/10.3389/fphy.2020.00139/pdf)
- [Oxford ORA record](https://ora.ox.ac.uk/objects/uuid:95fdf72b-168f-49dc-a1d2-7fec5cf51535)
