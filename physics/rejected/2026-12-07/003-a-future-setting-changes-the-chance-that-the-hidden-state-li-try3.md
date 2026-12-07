# A future setting changes the chance that the hidden state lies below one rational threshold, in the same direction for every past in a set of positive probability

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [003-a-future-setting-changes-the-chance-that-the-hidden-state-li-try3.lean](003-a-future-setting-changes-the-chance-that-the-hidden-state-li-try3.lean)

## Result
Assume the world is retrocausal. Then there is a rational threshold q and a measurable set P of complete pasts, with P(P) > 0, such that one of these holds:

- **Wing A:** there are settings a and a' on wing A and a fixed setting b on wing B such that, for every past in P, the chance that the hidden state lies below q is strictly smaller under a than under a'.
- **Wing B:** the same statement with the two wings swapped.

So the influence of a future setting does not need the whole law of the hidden state to show up. One yes/no question about the hidden state ("is it below q?") is enough. There is also a class of pasts with positive probability on which the effect has the same sign in every run. Inside that class the effect cannot cancel, so it survives averaging over the class.

## How it follows from the hypothesis
1. **Rational thresholds fix the law.** If two probability measures on ℝ give the same mass to every half-line (-∞, q) with q rational, they are equal. These half-lines form a π-system that generates the Borel σ-algebra (`eq_of_Iio_rat`).
2. **One threshold already disagrees.** The hypothesis gives settings whose hidden-state laws differ on a non-null set of pasts. Suppose that for every rational q the masses of (-∞, q) agreed for almost every past. There are only countably many rationals, so almost every past would agree on all of them at once. By Step 1 the laws would then be equal almost everywhere, which contradicts the hypothesis. So some single rational q gives disagreement on a non-null set of pasts (`exists_rat_of_not_ae`).
3. **The disagreement has one direction on a set of positive probability.** Each hidden law is a kernel, so the map sending a past to the mass of (-∞, q) is measurable. Split the set where the two masses differ into two parts: where the first is smaller, and where the second is smaller. Both parts are measurable and their union has positive measure, so one part has positive measure. Every past in that part shows a strict inequality in one fixed direction (`exists_pos_set_lt`).
4. **Wrap up.** If the inequality runs the other way, swap a and a' (or b and b'). This gives P and q as claimed, for whichever wing the hypothesis names (`main`).

## Why the hypothesis is needed
Take the world `mkW` where the hidden law is the same point mass whatever the settings. A set of pasts with positive probability cannot be empty, so it contains some past o. At o the two masses compared by Result are the same number, so neither is strictly smaller. Result therefore fails (`needs`).

```lean
open MeasureTheory ProbabilityTheory

/-- A single rational threshold on the hidden state, and a positive-probability class of
pasts, on which changing one future setting (the other held fixed) strictly changes the
chance that the hidden state lies below the threshold, in the same direction for every
past in the class. -/
def Result (w : World) : Prop :=
  ∃ (P : Set ℝ) (q : ℚ), MeasurableSet P ∧ 0 < w.past P ∧
    ((∃ (a a' : Fin w.sA) (b : Fin w.sB),
        ∀ o ∈ P, w.hidden a b o (Set.Iio (q : ℝ)) < w.hidden a' b o (Set.Iio (q : ℝ))) ∨
     (∃ (a : Fin w.sA) (b b' : Fin w.sB),
        ∀ o ∈ P, w.hidden a b o (Set.Iio (q : ℝ)) < w.hidden a b' o (Set.Iio (q : ℝ))))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim and `Result` agree: they have the same quantifiers, the same rational threshold q, the same measurable set P with positive measure, the same strict inequality in one direction for every past in P, and the same two wings. The extra remark that the effect "survives averaging over the class" is an easy consequence: a strict inequality on a set of positive measure, with finite measures, gives a strict inequality between the integrals. It adds nothing that isn't already true.
- **FROM_WILD.** The proof uses only one fact from `Hypothesis`: two Markov kernels `hidden a b` and `hidden a' b` (or the B-wing pair) are not equal almost everywhere. It never uses `agrees`, the Born rule, the spacetime structure (`Precedes`/`Spacelike`), Bell correlations, `LocallyCausal` or `FreeSettings`. All the physics content of retrocausality is in how the index of `hidden` is read. The step from the hypothesis to `Result` is this textbook lemma: "two probability kernels on ℝ that are not a.e. equal differ on some Iio q, q ∈ ℚ, on a positive-measure set, with fixed sign." It follows from three standard facts:
  - The half-lines (-∞, q) with q rational form a countable π-system that generates the Borel σ-algebra.
  - A countable union of null sets is null.
  - Splitting a set of positive measure into {f < g} ∪ {g < f} leaves one part with positive measure.
  
  The theorem holds for any family of kernels indexed by anything. Replace "setting" with "colour of the lab coat" and it still holds. The `needs` example only shows that `Result` fails when the kernels are identical, which is trivial. So the result is a measure-theoretic restatement of "the kernels differ", not a consequence of retrocausality. It should not be kept as a physics result.
- **NOVELTY.** One search ("two Markov kernels differ on non-null set … rational q … π-system"). It found no statement of exactly this lemma, but the argument is standard: a countable π-system plus a countable union of exceptional null sets, as used for a.e. uniqueness of kernels and disintegrations, together with the basic π-λ uniqueness theorem. Sources:
  - [Pi-system (Wikipedia)](https://en.wikipedia.org/wiki/Pi-system)
  - [Dynkin system (Wikipedia)](https://en.wikipedia.org/wiki/Dynkin_system)
  - [arXiv 2601.04900](https://arxiv.org/abs/2601.04900v2)
  - [Lean Zulip: kernels agreeing on a π-system](https://leanprover-community.github.io/archive/stream/287929-mathlib4/topic/Ionescu-Tulcea.20partialTraj.20restrictions.html)
  - [Borel Kernels and their Approximation](https://arxiv.org/pdf/1803.02651)
  
  In Mathlib this is essentially `Measure.ext_of_Iic`/`ext_of_generate_finite` plus `ae_all_iff`.
- **Verdict:** discard. The result is correct but trivial, and it doesn't depend on retrocausality.
