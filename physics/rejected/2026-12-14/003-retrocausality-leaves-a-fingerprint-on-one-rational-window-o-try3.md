# Retrocausality leaves a fingerprint on one rational window of the hidden variable

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [003-retrocausality-leaves-a-fingerprint-on-one-rational-window-o-try3.lean](003-retrocausality-leaves-a-fingerprint-on-one-rational-window-o-try3.lean)

## Result
Suppose a hidden-state account of a two-wing quantum experiment is retrocausal. Then some joint probability that could in principle be recorded moves when one future setting is changed. Specifically, there are:

- a measurable set A of complete pasts,
- an open window (r, s) with **rational** endpoints for the hidden variable,
- two settings that differ on one wing only.

For these, the joint probability "the past lies in A and the hidden variable lies in (r, s)" takes different values under the two settings.

So the setting dependence is more than a difference between whole conditional laws over an uncountable family of pasts. A single binary window detector with rational edges, together with one coarse-grained class of pasts, already detects it. The hidden state carries a statistical record of the setting that will be chosen later, and a countable list of finite tests is enough to find that record.

## How it follows from the hypothesis
1. The Hypothesis gives two settings differing on one wing (say A: settings a, a' with b held fixed). For these, the hidden-state kernels κ = hidden a b and η = hidden a' b are **not** equal for almost every past.
2. Argue by contradiction. Suppose every joint probability ∫_A κ(o)(r,s) dpast equals the matching one for η, for every measurable A and every pair of rationals r, s.
3. Fix a window (r, s). The maps o ↦ κ(o)(r,s) and o ↦ η(o)(r,s) are measurable, and their integrals agree over every measurable set. The past measure is a probability measure, hence σ-finite, so the two maps agree for almost every past.
4. There are only countably many rational windows, so the countably many null exceptional sets combine into one null set. Outside it, κ(o) and η(o) agree on every interval with rational endpoints.
5. A locally finite measure on ℝ is determined by its values on intervals with rational endpoints. So κ(o) = η(o) for almost every past.
6. This contradicts step 1, so some window, set of pasts and pair of settings separates the joint probabilities. The B-wing case of the Hypothesis is handled the same way.

## Why the hypothesis is needed
Consider a World whose hidden-state law ignores the settings: the constant kernel at 0, built with `mkW`. There, every joint probability is the same for every choice of settings, so no window and no set of pasts can separate them, and the Result fails. Nothing else in a `World` forces the hidden variable to correlate with the settings. In particular, agreement with quantum statistics does not force it. Only the retrocausal dependence of the hidden law on future settings does.

```lean
open MeasureTheory ProbabilityTheory

/-- Joint probability, under settings `a`, `b`, that the complete past lies in `A`
and the hidden variable lies in the rational window `(r, s)`. -/
def jointProb (w : World) (a : Fin w.sA) (b : Fin w.sB) (A : Set ℝ) (r s : ℚ) : ENNReal :=
  ∫⁻ o in A, w.hidden a b o (Set.Ioo (r : ℝ) s) ∂w.past

/-- Some measurable class of pasts and some rational window of the hidden variable
have a joint probability that changes when one future setting is changed. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB) (r s : ℚ) (A : Set ℝ), MeasurableSet A ∧
      jointProb w a b A r s ≠ jointProb w a' b A r s) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB) (r s : ℚ) (A : Set ℝ), MeasurableSet A ∧
      jointProb w a b A r s ≠ jointProb w a b' A r s)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core of the English (some measurable A, a rational window, settings differing on one wing, unequal jointProb) matches `Result`. But the English adds claims that `Result` doesn't contain:
  - It says the probability "could in principle be recorded". The hidden variable is unobservable by construction, and `jointProb` is a counterfactual law (past measure × `hidden a b`). It isn't weighted by `choose`, so where settings correlate with the past it isn't even the observed joint frequency conditional on the settings.
  - "A single binary window detector… already detects it" and "a countable list of finite tests is enough to find that record" describe operational detectability. `Result` proves nothing about that.
  - "Carries a statistical record of the setting that will be chosen later" is interpretation, not content.
- **FROM_WILD.** Hypothesis → Result is just the standard fact that two Markov kernels into ℝ are equal a.e. if and only if they agree a.e. on a countable generating π-system (rational intervals), after a set-wise integral comparison. The steps are: equal integrals over every measurable set give a.e. equality of the integrands, a countable union of null sets is null, and π–λ uniqueness finishes it. That is pure measure theory. The hypothesis enters only as "two kernels are not a.e. equal", and the physics (retrocausality, Born rule, spacelike separation, `agrees`) plays no role. `Result` is a reformulation of `Hypothesis` that is logically equivalent and only measure-theoretic. The converse also holds trivially, so it is a restatement. The "why the hypothesis is needed" counterexample only shows that a constant kernel ignores the settings, which is the definition again.
- **NOVELTY.** One web search found the π-system/countable-null-set argument for a.e. uniqueness of kernels stated as standard in several papers. I found no source stating this exact retrocausality framing, but the mathematical content is textbook. Not worth keeping.
- **Search:** "Markov kernels equal almost everywhere iff integrals over measurable sets agree on countable generating pi-system rational intervals".
  - [Transitional Conditional Independence, arXiv 2104.11547](https://arxiv.org/pdf/2104.11547)
  - [arXiv 2607.13391](https://arxiv.org/pdf/2607.13391)
  - [arXiv 2008.00318](https://arxiv.org/pdf/2008.00318)
  - [On some properties of probability kernels, arXiv 2503.20489](https://arxiv.org/pdf/2503.20489)
  - [Show that two Markov kernels almost surely agree](https://ufyukyu.blogspot.com/2019/03/show-that-two-markov-kernels-almost.html)
  - [Price, arXiv 1002.0906](https://arxiv.org/abs/1002.0906) is the hypothesis source; I didn't search it.
