# Superdeterministic correlations must already be present in the initial data of the universe

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [002-superdeterministic-correlations-must-already-be-present-in-t-try1.lean](002-superdeterministic-correlations-must-already-be-present-in-t-try1.lean)

## Result
In every Bell test, the settings that are actually chosen are statistically correlated with the initial data of the universe. For each test there is a measurable set S of initial data and a pair of settings (i, j) such that

P(init ∈ S and a = i and b = j) ≠ P(init ∈ S) · P(a = i and b = j).

So it is not enough for the hidden variable alone to "know" the settings. The correlation has to be built into the past initial conditions, which is the cosmic conspiracy that the quasar experiments push back in time. It cannot appear at a later stage.

## How it follows from the hypothesis
1. Take any test `e`. The hypothesis gives `FixedByInitialData`: there is a measurable `h` with `lam = h ∘ init` almost surely. It also gives `¬ SettingIndependent`.
2. Suppose, for contradiction, that `init` is independent of the settings for every measurable set S and every pair (i, j).
3. Take a measurable set s of hidden-variable values and put S = h⁻¹(s), which is measurable. Since `lam = h(init)` almost surely, the events `{lam ∈ s, a = i, b = j}` and `{init ∈ S, a = i, b = j}` are equal almost everywhere, and so are `{lam ∈ s}` and `{init ∈ S}`. Sets that are equal almost everywhere have equal measure, so their probabilities agree (lemma `indep_of_init`).
4. Step 2 then gives the product rule for `lam` and the settings, which is `SettingIndependent`. This contradicts step 1.

## Why the hypothesis is needed
Take the world `w0`: the same finite ensemble and quantum test as the model in the statement, but with constant initial data (`init ≡ 0`). A constant variable is independent of everything (`const_indep`), so the Result fails there. The Result needs two parts of the hypothesis together: the hidden variable depends on the settings, and the hidden variable is fixed by the initial data. Without both, the initial data are free to be uncorrelated with the settings.

```lean
open MeasureTheory

/-- The initial data of the universe are statistically correlated with the settings of test `e`. -/
def InitCorrelatedWithSettings (w : World) (e : w.Exp) : Prop :=
  ∃ S : Set ℝ, MeasurableSet S ∧ ∃ (i : Fin (w.test e).mA) (j : Fin (w.test e).mB),
    w.μ.real {r | w.init r ∈ S ∧ (w.test e).a r = i ∧ (w.test e).b r = j} ≠
      w.μ.real {r | w.init r ∈ S} *
        w.μ.real {r | (w.test e).a r = i ∧ (w.test e).b r = j}

/-- In every Bell test the settings are correlated with the initial data of the universe. -/
def Result (w : World) : Prop := ∀ e : w.Exp, InitCorrelatedWithSettings w e
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The displayed inequality matches `Result`. The English claims more than that. It says the correlation "cannot appear at a later stage", that it is the "cosmic conspiracy that the quasar experiments push back", and, in "Why the hypothesis is needed", that both setting dependence and `lam = h(init)` are needed. `Result` contains none of this, and the necessity claim is false (see below). The proposed counterexample `w0` (init ≡ 0) does not support it either: that world already breaks `FixedByInitialData`, so it can't show that the setting dependence of the hidden variable is needed.
- **FROM_WILD.** `Result` follows from a modelling clause plus a nondegeneracy condition, with no superdeterminism needed:
  - `FixedByInitialData` says `(a,b) = s(init)` almost surely. Let `S = s⁻¹{(i,j)}` and `p = P(a=i, b=j)`. Then the joint probability is `p` but the product is `p²`.
  - `settings_pos`, with at least 2×2 setting pairs each of positive probability, forces `0 < p < 1`, so `p ≠ p²`.
  - So `InitCorrelatedWithSettings` holds in every test where the settings are a nonconstant function of `init`. That is just determinism plus genuine setting variation. It does not use measurement dependence, Bell violation, local determinism or quantum statistics.
  - Even the authors' own route is only the textbook fact that a measurable function of a variable independent of X is itself independent of X, run in reverse. Since the settings are by definition determined by the initial data, "initial data correlate with settings" is close to a tautology of the model.
- **NOVELTY.** In the superdeterminism literature it is standard that the correlation between λ and the settings comes from the initial state of the universe, which fixes both. Hossenfelder and Palmer say so explicitly, and the fine-tuning/conspiracy critiques start from the same point. Nothing here is new. Search: "superdeterminism measurement settings correlated with initial conditions of the universe statistical independence violation".
- **Verdict:** not worth keeping. The result is trivial, it rests on a modelling assumption rather than the wild hypothesis, the English overclaims, and the point is already standard.

Sources:
- [Hossenfelder & Palmer, Rethinking Superdeterminism (arXiv:1912.06462)](https://arxiv.org/pdf/1912.06462v1)
- [Superdeterminism: A Guide for the Perplexed (arXiv:2010.01324)](https://arxiv.org/pdf/2010.01324)
- [Statistical independence and superdeterminism (PhilSci)](https://philsci-archive.pitt.edu/26764/1/Statistical_independence_and_superdeterminism.pdf)
- [arXiv:2509.23047](https://arxiv.org/html/2509.23047v1)
- [Superdeterministic hidden-variables models I (arXiv:2003.11989)](https://arxiv.org/pdf/2003.11989)
