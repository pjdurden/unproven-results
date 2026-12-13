# A retrocausal effect on the hidden variable always shows up in one rational threshold event

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [003-a-retrocausal-effect-on-the-hidden-variable-always-shows-up-try3.lean](003-a-retrocausal-effect-on-the-hidden-variable-always-shows-up-try3.lean)

## Result
Suppose that, with the complete past held fixed, changing one future measurement setting changes the law of the hidden state for a non-null set of pasts. Then the dependence can always be detected by one yes/no question about the hidden variable, "is λ < q?", where q is rational. More precisely, there are two different settings on one wing, a fixed setting on the other wing, and one rational q with this property: the probability that the hidden state lies below q differs between the two settings on a set of pasts of positive measure. The same q works for that whole set of pasts.

This is not obvious. The hypothesis only says that for many pasts o the two hidden laws differ somewhere, and the event that tells them apart could change with o. The result says one fixed, countably describable threshold event already captures a non-null share of the retrocausal influence. So the claim "the hidden state depends on the future setting" comes down to a concrete, setting-dependent probability P(λ < q | past, settings). The converse also holds, so this threshold form is equivalent to the hypothesis.

## How it follows from the hypothesis
1. Lemma `eq_of_Iio_rat`: two probability measures on ℝ that agree on every half-line (−∞, q) with q rational are equal. The rational half-lines generate the Borel σ-algebra (`Real.borel_eq_generateFrom_Iio_rat`). They form a π-system, since (−∞, p) ∩ (−∞, q) = (−∞, min p q). The measures also agree on ℝ, because both give it measure 1. The π-λ uniqueness theorem (`ext_of_generate_finite`) then finishes the proof.
2. Take the wing whose setting change alters the hidden law, say a to a' with b fixed. The settings must differ, because for a = a' the two kernels are the same and so agree everywhere.
3. Suppose, for contradiction, that for every rational q the threshold probabilities agree for almost every past. ℚ is countable, so a countable union of null sets is null (`ae_all_iff`). Hence for almost every past o the two laws agree on all rational thresholds at once.
4. Each hidden law is a probability measure, because the kernel is Markov. So step 1 applies for those pasts: the two hidden laws are equal for almost every past. This contradicts the hypothesis. Therefore some rational q fails to be almost-surely equal.
5. The other wing works the same way.
6. Converse (`reverse`): if a threshold probability differs on a non-null set of pasts, the kernels cannot agree almost everywhere.

## Why the hypothesis is needed
Take the world built from `mkW` in which every setting gives the same hidden kernel, a point mass at 0. In that world, every threshold probability is identical across settings for every past. So no pair of settings and no rational q has the required property, and Result fails (`needs`). Everything else about this world is a valid quantum-agreeing World, so the only thing missing is retrocausal dependence.

```lean
open MeasureTheory ProbabilityTheory

/-- Some change of one future setting (to a genuinely different setting) changes the
probability that the hidden variable lies below a single rational threshold `q`, on a
non-null set of pasts, with `q` the same for all those pasts. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB), a ≠ a' ∧ ∃ q : ℚ,
      ¬ ∀ᵐ o ∂w.past,
        w.hidden a b o (Set.Iio (q : ℝ)) = w.hidden a' b o (Set.Iio (q : ℝ))) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB), b ≠ b' ∧ ∃ q : ℚ,
      ¬ ∀ᵐ o ∂w.past,
        w.hidden a b o (Set.Iio (q : ℝ)) = w.hidden a b' o (Set.Iio (q : ℝ)))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The "More precisely" paragraph says the same thing as `Result`. In both, there are two different settings on one wing and a fixed setting on the other. There is one rational q. The probability of the event λ < q is *not* almost-surely equal under the past measure, which in the paper's wording means it differs "on a set of pasts of positive measure." The same q is used for all those pasts. One quibble: the headline says the dependence "can always be detected." That suggests something you could observe, but λ is hidden, and the model only fixes the joint statistics of settings and outcomes. Nothing operational is detected. The converse is a separate lemma, not part of `Result`. Neither point changes what is actually claimed, so MATCH stands.
- **FROM_WILD: NO.** This is a restatement. The proof uses only standard facts:
  - The half-lines (−∞, q) with q rational form a countable π-system that generates the Borel sets. So two probability measures on ℝ that agree on all of them are equal.
  - A countable union of null sets is null (`ae_all_iff`).
  The physics plays no part. Nothing about spacetime, the Born rule, `agrees`, `choose`, `respond`, or the locality and setting-freedom conditions is used. It works for any family of Markov kernels ℝ → ℝ, indexed by anything, whatever they mean. The hypothesis is just "two kernels are not a.e. equal," and the result is the same statement for a countable determining class. The paper itself says the two are equivalent (the `reverse` lemma). The `needs` counterexample (all kernels equal) only shows that the restatement is not trivially true. It shows nothing about retrocausality. The argument says nothing about Price's proposal: it gives no Bell explanation, no Lorentz-invariance, and no constraint linking `hidden` to `agrees`.
- **NOVELTY: KNOWN.** That a measure on ℝ is determined by its CDF (equivalently, by rational half-lines) is textbook π–λ material. Dropping to "a.e. in the parameter" by a countable union is a standard step in kernel and disintegration uniqueness proofs. I ran one search. It found the standard π-system uniqueness statement but no source on this exact retrocausal framing, and none is needed, because the content is generic measure theory.
- **Verdict: not worth keeping.** It is a correct but generic measure-theory lemma presented as a result about retrocausality.

Sources:
- [Pi-system (Wikipedia)](https://en.wikipedia.org/wiki/Pi-system)
- [Dynkin system (Wikipedia)](https://en.wikipedia.org/wiki/Dynkin_system)
- [MA40042 Measure Theory notes](https://mpaldridge.github.io/assets/pdf/ma40042-notes-08.pdf)
- [Probability Tidbits 3 – Pi Systems](https://oneraynyday.github.io/math/2022/08/23/Pi-Systems)
- [Price 2010, arXiv:1002.0906](https://arxiv.org/abs/1002.0906)
