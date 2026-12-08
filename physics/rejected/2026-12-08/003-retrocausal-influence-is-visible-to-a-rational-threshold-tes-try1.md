# Retrocausal influence is visible to a rational threshold test on the hidden variable

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [003-retrocausal-influence-is-visible-to-a-rational-threshold-tes-try1.lean](003-retrocausal-influence-is-visible-to-a-rational-threshold-tes-try1.lean)

## Result
Fix any World. Suppose the hidden state depends on a future measurement setting. Then there are two joint setting choices (a, b) and (a', b') and one rational number q with the following property: on a set of pasts of positive probability, the probability that the hidden variable lies below q differs between the two setting choices. So the dependence on the future setting can always be caught by one yes/no question of the form "is λ < q?", with q taken from a fixed countable list. The converse also holds. Any such threshold dependence gives retrocausality.

## How it follows from the hypothesis
1. The hypothesis gives settings that differ on one wing only, (a, b) versus (a', b) or (a, b) versus (a, b'). For these, the statement "the two hidden-state laws agree for almost every past" fails.
2. Suppose, for contradiction, that for every rational q the probabilities of {λ < q} agree for almost every past.
3. There are countably many rationals, so the countably many almost-sure statements combine into one (`ae_all_iff`). For almost every past, the two laws agree on every set (−∞, q) with q rational.
4. These rays form a π-system that generates the Borel σ-algebra of ℝ. Both laws are probability measures, so they also agree on ℝ. By the π-λ uniqueness theorem (`ext_of_generate_finite`), the two laws are equal for almost every past. This contradicts step 1.
5. Converse: suppose neither disjunct of the hypothesis holds. Changing one wing's setting at a time leaves the law almost surely unchanged. Chaining (a, b) → (a', b) → (a', b') shows that every threshold probability is almost surely independent of the settings. So Result fails.

## Why the hypothesis is needed
Take the world from `notAlways`, where the hidden-state law is the same point mass for every setting. Every threshold probability is then identical across settings for every past, so Result fails. Step 5 shows Result is in fact equivalent to the hypothesis. Result adds that the retrocausal dependence always shows up in a countable family of simple hidden-variable events.

```lean
open MeasureTheory ProbabilityTheory

/-- Some rational threshold test on the hidden variable has a chance that depends on the
joint measurement settings, for a non-null set of pasts. -/
def Result (w : World) : Prop :=
  ∃ (a a' : Fin w.sA) (b b' : Fin w.sB) (q : ℚ),
    ¬ ∀ᵐ o ∂w.past,
      w.hidden a b o (Set.Iio (q : ℝ)) = w.hidden a' b' o (Set.Iio (q : ℝ))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails because the English claims more than Result.** Result is a one-way statement: if the hypothesis holds, some rational threshold separates two joint setting pairs. The English also says "The converse also holds" and "Result is in fact equivalent to the hypothesis." Those are true: chaining (a,b)→(a',b)→(a',b') gives a.e. equality of the kernels. But the converse is not part of Result, and the Lean shown has no theorem stating it. Smaller overreaches: "the probability … differs on a set of pasts of positive probability" reads ¬∀ᵐ as positive measure of a possibly non-measurable set (it really means positive outer measure). And "a rational threshold test on the hidden variable" only makes sense because the model codes hidden states as reals by fiat. The "fixed countable list" comes from that encoding, not from physics.
- **FROM_WILD fails.** The proof is "two probability kernels into ℝ that differ on a non-null set differ on some rational ray (−∞,q)." That follows from countable ae_all_iff plus π-λ uniqueness (`ext_of_generate_finite`). It holds for any family of Markov kernels indexed by anything; nothing retrocausal is used. The light-cone structure, the Born rule, `agrees`, `choose` and `respond` never enter. The hypothesis only supplies "kernels differ" (and is equivalent to Result's own premise in a slightly weaker form), so the theorem is a measure-theoretic restatement of the hypothesis. Only the labels say "retrocausal." The physics content is zero: it says nothing new about Bell correlations, Lorentz invariance or testability.
- **NOVELTY: KNOWN.** This is the textbook fact that a CDF evaluated on a countable dense set determines a law on ℝ, applied to kernels via a countable union of null sets. One search ("probability measures on R equal if they agree on rays rational q π-system kernel almost everywhere") found the standard π-λ uniqueness theorem and the ray version. The rational-q reduction is my own standard reasoning, not taken from these sources:
  - [Pi-system (Wikipedia)](https://en.wikipedia.org/wiki/Pi-system)
  - [Lecture notes: Probability with Measure, arXiv:2604.01685](https://arxiv.org/pdf/2604.01685)
  - [Quasi-Measurable Spaces, arXiv:2109.11631](https://arxiv.org/pdf/2109.11631) (kernel/a.e. version on a π-system)
- **Verdict: discard.** It's a correct but trivial measure-theory lemma, dressed in retrocausal language, and the English overstates it with an equivalence the Lean shown doesn't prove.
