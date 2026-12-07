# Retrocausal dependence always shows up in one yes/no threshold test on the hidden state

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [003-retrocausal-dependence-always-shows-up-in-one-yes-no-thresho-try1.lean](003-retrocausal-dependence-always-shows-up-in-one-yes-no-thresho-try1.lean)

## Result
Take any hidden-state account of a two-wing quantum experiment in which the hidden state depends on a future setting. Then one coarse-grained yes/no question about the hidden state detects that dependence: "is λ below q?" for a single rational threshold q. Hold the complete past and the other setting fixed. On a set of pasts with nonzero probability, the chance of a "yes" changes when that one future setting is flipped.

The hypothesis only says that the whole law of λ changes, and the change could be subtle. The result says a countable, finite-resolution measurement can always see it. You never need to resolve λ exactly or compare whole distributions.

## How it follows from the hypothesis
1. Fix the two kernels κ and η that the hypothesis says differ: one future setting is flipped and everything else is held fixed. Both are Markov kernels, so every κ(o) and every η(o) is a probability measure.
2. Suppose, for contradiction, that for every rational q the set of pasts where κ(o)(Iio q) ≠ η(o)(Iio q) has probability zero. Then for each q, κ(o)(Iio q) = η(o)(Iio q) for almost every past.
3. There are only countably many rationals, so these almost-sure statements combine into one (`ae_all_iff`). For almost every past o, κ(o) and η(o) agree on every ray Iio q with q rational.
4. The rational rays form a π-system that generates the Borel σ-algebra of ℝ. Two finite measures that agree on a generating π-system and on the whole space are equal (`ext_of_generate_finite`). Both measures give the whole space measure 1, so κ(o) = η(o) for almost every past.
5. This contradicts the hypothesis, so some rational threshold works.

## Why the hypothesis is needed
Take the world from `notAlways`. There the law of the hidden state ignores the settings. Every threshold set has the same chance under both settings, so the set of pasts where the chances differ is empty and has probability 0.

The `reverse` theorem proves the converse: a threshold witness forces the full laws to differ on a non-null set of pasts. `needs` follows from `notAlways` and `reverse`. So the Result is exactly as strong as the hypothesis, and the work is the countable-generator argument that links them.

```lean
open MeasureTheory ProbabilityTheory

/-- A single yes/no test on the hidden state, "is it below the rational threshold q?",
has chances that depend on one future setting, for a non-null set of pasts. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB) (q : ℚ),
      w.past {o | w.hidden a b o (Set.Iio (q : ℝ)) ≠ w.hidden a' b o (Set.Iio (q : ℝ))} ≠ 0) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB) (q : ℚ),
      w.past {o | w.hidden a b o (Set.Iio (q : ℝ)) ≠ w.hidden a b' o (Set.Iio (q : ℝ))} ≠ 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**On MATCH.** The English claim says Result in plain words: for one of the two wings there is a pair of settings and one rational threshold q for which the chance of "λ < q" differs on a set of pasts of nonzero probability. It also correctly says Result is equivalent to the Hypothesis (via `reverse`), not stronger. Two small quibbles:
- "Coarse-grained yes/no test" makes the threshold sound like a physical measurement. In the Lean it is only an event on the code space ℝ. Because λ is coded by an arbitrary Borel embedding, "λ < q" has no physical meaning, so the claim that "a finite-resolution measurement can always see it" is an artifact of the coding.
- The headline word "always" really means "whenever the Hypothesis holds".

Neither changes what is formally stated.

**On FROM_WILD.**
- **It is a known fact in disguise.** Result is the Hypothesis restated through a textbook fact: two probability measures on ℝ are equal if they agree on the half-lines (−∞, q) for every rational q. The proof combines countably many almost-sure statements (`ae_all_iff`) with uniqueness on a π-system (`ext_of_generate_finite`). It is the standard proof that a distribution is determined by its CDF, made almost-sure in the past. Nothing about retrocausality, spacetime, Bell correlations or quantum mechanics is used.
- **The physics fields do no work.** These are `hiddenAt`, the Precedes/Spacelike conditions, `rho`, the effects and `agrees`. The theorem would hold for any pair of Markov kernels ℝ → ℝ that differ on a non-null set of pasts.
- **Even the "future" part is decorative.** The Hypothesis only says that a kernel indexed by the settings varies with that index. Nothing in the formalization ties the settings index to events that come later in time. So the "wild" content is a label, not something the proof relies on.
- **It is a restatement.** By the authors' own `reverse` theorem, Result is equivalent to the Hypothesis. A mathematical rewording of the premise is not a physical consequence of it.

**On NOVELTY.**
- **Search:** "probability measures on R equal if they agree on (-infinity, q) for all rational q pi-system uniqueness".
- **What it found:** standard π-λ / Dynkin uniqueness, and the fact that the half-lines generate the Borel σ-algebra. Examples: [Pi-system (Wikipedia)](https://en.wikipedia.org/wiki/Pi-system), [Dynkin system (Wikipedia)](https://en.wikipedia.org/wiki/Dynkin_system), [MA40042 Measure Theory notes](https://mpaldridge.github.io/assets/pdf/ma40042-notes-08.pdf), [Probability with Measure lecture notes](https://arxiv.org/pdf/2604.01685), [Probability Tidbits 3 – Pi Systems](https://oneraynyday.github.io/math/2022/08/23/Pi-Systems).
- **The rational version:** no result came back stating the rational-q version word for word. The step from real to rational thresholds is my own routine argument (rational cutoffs approach any real one), not something a source spells out.
- **Physics angle:** applying this to retrocausal hidden-variable kernels adds nothing beyond Price's setup ([arXiv:1002.0906](https://arxiv.org/abs/1002.0906)).

**Verdict:** don't keep it. It is a correctly proved measure-theory lemma wearing the retrocausality hypothesis as a costume.
