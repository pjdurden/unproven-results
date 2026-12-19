# Retrocausal influence always shows up in one fixed threshold question about the hidden variable

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [003-retrocausal-influence-always-shows-up-in-one-fixed-threshold-try1.lean](003-retrocausal-influence-always-shows-up-in-one-fixed-threshold-try1.lean)

## Result
Suppose a hidden-state account of a two-wing quantum experiment is retrocausal. Then a single rational threshold q is enough to reveal the influence. There are two settings that differ in only one wing such that, for a non-null set of pasts, the probability that the hidden variable lies below q is different under the two settings. So the dependence on the future setting is never spread out over infinitely many features of the hidden-state law. One fixed yes/no question, "is λ < q?", detects it, and the same q works for a set of pasts with positive probability.

The order of quantifiers is what makes this non-trivial. The hypothesis only says that for each past in a non-null set, the law of λ changes in some way. A priori, each past could need a different event to show the change, and each of those events might show it only on a null set of pasts.

## How it follows from the hypothesis
1. (`eq_of_Iio`) Two probability measures on ℝ that agree on every half-line (-∞, q) with q rational are equal. These half-lines form a π-system that generates the Borel σ-algebra, and both measures have total mass 1. This is Mathlib's `ext_of_generate_finite`, used with `Real.borel_eq_generateFrom_Iio_rat` and `Real.isPiSystem_Iio_rat`.
2. (`key`) Let K and L be Markov kernels. Suppose that for each rational q, the pasts with K o(-∞, q) ≠ L o(-∞, q) form a null set. There are only countably many q, so `ae_all_iff` combines these into one statement: for almost every past o, the two values agree for every q at once. By step 1, K o = L o for almost every o. Taking the contrapositive: if K and L differ on a non-null set of pasts, then some single q shows the difference on a non-null set.
3. (`main`) The hypothesis gives settings (a, b) and (a', b), or (a, b) and (a, b'), whose hidden-state kernels differ on a non-null set of pasts. Every `hidden a b` is a Markov kernel. Applying step 2 to that pair gives the threshold q.
4. (`reverse`) The converse also holds. If the threshold probabilities differ on a non-null set of pasts, then the laws themselves differ there. So the Result picks out exactly the retrocausal worlds, stated in terms of one countable family of fixed observables.

## Why the hypothesis is needed
Take the world from `mkW` in which the hidden state's law is the point mass at 0 for every setting. For every threshold q, the probability of lying below q is the same for all settings and all pasts, so no threshold separates any two settings. The Result fails in this world (`needs`). Nothing else in a `World` forces the hidden law to depend on the settings. The quantum agreement condition only constrains averaged statistics, and a hidden law that ignores the settings can satisfy it.

```lean
/-- Some fixed rational threshold `q` exists such that the chance that the hidden
variable lies below `q` depends on one future setting (the other held fixed),
on a non-null set of pasts. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB) (q : ℚ),
      ¬ ∀ᵐ o ∂w.past,
        (w.hidden a b o) (Set.Iio (q : ℝ)) = (w.hidden a' b o) (Set.Iio (q : ℝ))) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB) (q : ℚ),
      ¬ ∀ᵐ o ∂w.past,
        (w.hidden a b o) (Set.Iio (q : ℝ)) = (w.hidden a b' o) (Set.Iio (q : ℝ)))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says what Result says: there are settings that differ in one wing, a single rational q, and a non-null set of pasts on which P(λ < q) differs. Some lines are extra commentary rather than part of Result. "Never spread out over infinitely many features" is one. The claim that it "picks out exactly the retrocausal worlds" is the converse, `reverse`, not Result. Neither line overstates what Result says, so I count it as a match.
- **From the wild part.** The proof only uses the hypothesis as "two Markov kernels ℝ→ℝ differ on a non-null set of pasts." Nothing about retrocausality is used. That the setting lies in the future, the Minkowski structure, Bell correlations, `agrees` and Born probabilities all play no part. The step from hypothesis to Result is a standard measure-theory fact that holds for any pair of kernels. A probability measure on ℝ is fixed by its values on the countable π-system {(−∞, q) : q ∈ ℚ}. A countable union of null sets is null. So kernels that differ on a non-null set are already separated by one rational half-line on a non-null set. The result is just the contrapositive of a.e. kernel uniqueness, and Result is essentially Hypothesis restated with one countable family of test sets. The physics hypothesis does no work. Swap the word "setting" for any parameter and the same theorem holds.
- **Novelty.** This is textbook material: the π–λ uniqueness theorem, measures determined by their CDF at rationals, and `ae_all_iff` over countable index sets. Kallenberg's *Foundations of Modern Probability* covers it. Mathlib already contains every piece: `ext_of_generate_finite`, `Real.borel_eq_generateFrom_Iio_rat`, `Real.isPiSystem_Iio_rat`. My search found the standard π-system uniqueness theorem. It found nothing that treats this as a new result about retrocausality, and no such treatment is needed.
- **Verdict.** Don't keep it. It's a correct formalization of a trivial measure-theoretic contrapositive dressed up in retrocausal language. It says nothing about Price's retrocausality.

Sources:
- [Pi-system (Wikipedia)](https://en.wikipedia.org/wiki/Pi-system)
- [arXiv 1910.08933](https://arxiv.org/abs/1910.08933v2)
- [Price 2010, arXiv 1002.0906](https://arxiv.org/abs/1002.0906)
