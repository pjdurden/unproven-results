# Retrocausal dependence shows up in a single rational threshold probability of the hidden variable

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [003-retrocausal-dependence-shows-up-in-a-single-rational-thresho-try1.lean](003-retrocausal-dependence-shows-up-in-a-single-rational-thresho-try1.lean)

## Result
Suppose the hidden state's law depends on a future measurement setting. Then that wing has two genuinely different settings, a ≠ a′, and a single rational threshold q at which the dependence shows. With the other setting held fixed, the probability that the hidden variable lies below q differs between a and a′ on a non-null set of pasts. The same holds with the roles of the wings swapped.

The converse also holds: if a threshold probability depends on the setting, then the law of the hidden state depends on that future setting. So the result is equivalent to the hypothesis. It reduces "the whole law of the hidden state depends on a future setting" to one scalar test, the cumulative probability at one rational point.

## How it follows from the hypothesis
1. The hypothesis gives settings a, a′ (and a fixed b) for one wing. For these settings the kernel values `hidden a b o` and `hidden a' b o` are not almost surely equal over pasts o. The other wing is handled the same way.
2. The two settings must differ. If a = a′, the two kernels are identical, so they agree almost surely, which contradicts step 1.
3. Suppose that for every rational q, the probabilities of `Iio q` agree for almost every past. Since ℚ is countable, `ae_all_iff` turns this into one statement: for almost every past, they agree at every rational q at once.
4. Fix such a past. Both laws are probability measures, because the kernels are Markov. They agree on the π-system {(-∞, q) : q ∈ ℚ}, which generates the Borel σ-algebra of ℝ, and they agree on all of ℝ (both give 1). By `ext_of_generate_finite` the two measures are equal.
5. So the laws agree almost surely, which contradicts step 1. Some rational threshold must therefore separate them.
6. Reverse direction: if the laws agree almost surely, they give equal probabilities to every `Iio q`.

## Why the hypothesis is needed
Take the world `mkW` with a kernel that does not depend on the setting: a Dirac mass at 0 for both settings. The hidden laws for different settings are then definitionally equal. So every threshold probability is almost surely the same for every pair of settings, and the result fails.

```lean
/-- Dependence of the hidden state on a future setting, visible as a change in the
probability that the hidden variable falls below a single rational threshold. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB), a ≠ a' ∧ ∃ q : ℚ,
      ¬ ∀ᵐ o ∂w.past,
        w.hidden a b o (Set.Iio (q : ℝ)) = w.hidden a' b o (Set.Iio (q : ℝ))) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB), b ≠ b' ∧ ∃ q : ℚ,
      ¬ ∀ᵐ o ∂w.past,
        w.hidden a b o (Set.Iio (q : ℝ)) = w.hidden a b' o (Set.Iio (q : ℝ)))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The first paragraph of the English describes Result correctly. That includes the a ≠ a′ clause, the single rational q, a non-null set of pasts, and both wings. But the English then claims the converse as well, and says "the result is equivalent to the hypothesis." Result states only one direction, so the English claims more than Result does. Even if Lean also proved the converse, that would be a separate theorem, not part of Result. A strict reading gives NO.
- **From wild: no.** The proof never uses anything about retrocausality, Lorentz structure, Born agreement, spacelike separation or the `agrees` field. The only facts it needs are that `hidden a b o` is a probability measure on ℝ, that ℚ is countable (`ae_all_iff`), and the standard π-λ uniqueness theorem: probability measures on ℝ that agree on {(-∞,q) : q ∈ ℚ} are equal. Every step after that is restating the hypothesis. "Two kernels that differ on a non-null set of pasts differ at some rational CDF value" is a general fact about any family of Markov kernels into ℝ. The physics labels play no part. The a ≠ a′ clause is trivial too, since equal arguments give equal kernels. So Result is the Hypothesis with "law differs" replaced by an equivalent test from basic measure theory. Its truth rests entirely on known mathematics plus the modelling assumption that the hidden state is coded in ℝ. It says nothing new about retrocausality or Bell correlations, and I don't think it is worth keeping.
- **Novelty.** This is textbook material: a probability measure on ℝ is determined by its CDF, rational points are enough, and the π-system uniqueness lemma does the work. It's in Mathlib as `ext_of_generate_finite`, and the Iio-over-ℚ version of the generating π-system is already in Mathlib too. My search found the standard statement, but no source phrased with the exact rational-threshold, almost-everywhere-over-pasts wording. That extension follows from the countable `ae_all_iff` step and is routine.
- **Searches:** one query on probability measures on ℝ agreeing on (-∞,q) for rational q / π-system uniqueness.

Sources:
- [Pi-system (Wikipedia)](https://en.wikipedia.org/wiki/Pi-system)
- [Dynkin system (Wikipedia)](https://en.wikipedia.org/wiki/Dynkin_system)
- [MA40042 Measure Theory and Integration notes](https://mpaldridge.github.io/assets/pdf/ma40042-notes-08.pdf)
- [Lecture notes: Probability with Measure (arXiv 2604.01685)](https://arxiv.org/pdf/2604.01685)
- [Math for Non-Geeks: Uniqueness of a continuation](https://en.wikibooks.org/wiki/Math_for_Non-Geeks:_Uniqueness_of_a_continuation)
