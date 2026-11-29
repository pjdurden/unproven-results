# A finite-precision question about the hidden state already depends on a future setting

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [003-a-finite-precision-question-about-the-hidden-state-already-d-try1.lean](003-a-finite-precision-question-about-the-hidden-state-already-d-try1.lean)

## Result
Suppose a hidden-state account of a two-wing quantum experiment is retrocausal. Then there is an interval (p, q) with rational endpoints that witnesses it. Two different settings of one future measurement, with the other setting held fixed, give different probabilities to the yes/no question "is the hidden state in (p, q)?". This happens for a set of complete pasts of positive probability.

The hypothesis only says that the whole law of the hidden state changes. That change could in principle sit in arbitrarily fine structure that no finite-precision probe would detect. The result rules this out. The retrocausal influence always shows up in one fixed question about the hidden variable, and that question can be stated with finitely many digits. The two settings must also be genuinely different (a ≠ a′ or b ≠ b′), so the wing in question has at least two settings.

## How it follows from the hypothesis
1. Take the hypothesis on one wing (say A). There are settings a, a′ and b such that the kernels `hidden a b` and `hidden a' b` differ on a non-null set of pasts.
2. The settings must be distinct. If a = a′, the two kernels are literally the same, so they agree almost everywhere. That contradicts step 1.
3. Countable reduction, by contradiction. Suppose that for every pair of rationals (p, q) the two kernels give Ioo p q the same mass for almost every past. There are countably many such pairs, so `ae_all_iff` combines them into one statement: for almost every past, the two measures agree on all rational open intervals at once.
4. Uniqueness of measures. For each such past, `hidden a b o` is a probability measure, hence locally finite. A locally finite measure on ℝ is fixed by its values on rational open intervals (`Real.measure_ext_Ioo_rat`, a π-system generating the Borel sets). So the two kernels agree at almost every past, which contradicts step 1.
5. So some rational interval separates the two settings. Steps 1 to 5 work the same way for wing B.
6. Converse: if some interval's probability differs on a non-null set of pasts, then the whole laws differ there. So the two statements are equivalent.

## Why the hypothesis is needed
Take the world `mkW` in which the hidden law is the same point mass for every setting and every past. Every interval then has the same probability under every pair of settings, so Result fails. That world exists, so Result is not a consequence of the `World` axioms alone. It needs the setting dependence that the retrocausal hypothesis provides.

```lean
open MeasureTheory ProbabilityTheory

/-- Retrocausality is visible at finite precision: some interval with rational
endpoints gets a different chance, given the complete past, under two distinct
settings of one future measurement, for a non-null set of pasts. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB) (p q : ℚ), a ≠ a' ∧
      ¬ ∀ᵐ o ∂w.past,
        w.hidden a b o (Set.Ioo (p : ℝ) (q : ℝ)) = w.hidden a' b o (Set.Ioo (p : ℝ) (q : ℝ))) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB) (p q : ℚ), b ≠ b' ∧
      ¬ ∀ᵐ o ∂w.past,
        w.hidden a b o (Set.Ioo (p : ℝ) (q : ℝ)) = w.hidden a b' o (Set.Ioo (p : ℝ) (q : ℝ)))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The "Result" paragraph of the English write-up does follow the Lean `Result`: there is a rational interval (p, q), the two settings differ (a ≠ a′ or b ≠ b′), and the set of pasts where they disagree is not null. Two problems remain. First, step 6 says "the two statements are equivalent", but `Result` only states one direction. Second, the text calls this showing that "the retrocausal influence always shows up" in a finite-precision question, which overstates it. `hidden a b` is just a family of kernels indexed by settings. Nothing in `Result` (or `Hypothesis`) uses the spacetime structure, so "future setting" is only a label. Also, "no finite-precision probe would detect" suggests the result says something about operational detectability. It does not: the hidden variable is unobservable by construction, and `agrees` only fixes the setting-averaged marginals. Since I'm unsure, I answer NO.
- **FROM_WILD.** The proof uses the hypothesis only as "two Markov kernels ℝ → ℝ differ on a non-null set." From there the result is standard measure theory. Countably many rational pairs let you combine the almost-everywhere statements (`ae_all_iff`). Rational open intervals form a π-system that generates the Borel sets, so two probability measures that agree on them are equal (`Real.measure_ext_Ioo_rat`). Distinct settings follow trivially, because a = a′ gives identical kernels. None of the physical content is used. `hiddenAt` preceding `measA`/`measB`, spacelike separation, Born agreement, `LocallyCausal` and `FreeSettings` all play no role. The same argument works for any setting-indexed family of measures on any countably generated space. The "Why the hypothesis is needed" section only shows that the `World` axioms don't force kernels to differ, which is trivial. Overall this is a lemma restating the hypothesis, not a physical result. It has no bearing on Price's retrocausality or on Bell correlations.
- **NOVELTY.** That probability measures on ℝ are determined by their values on a countable π-system generating the Borel sets (such as rational intervals) is a textbook result (Dynkin π-λ theorem / Carathéodory uniqueness). Mathlib already has it as `Real.measure_ext_Ioo_rat`. Combining with `ae_all_iff` over countably many sets is routine. I ran one search ("probability measures on R determined by values on intervals with rational endpoints pi-system uniqueness"). It found no source with the rational-endpoint version stated directly, but the general theorem it covers immediately implies it.
- **Verdict:** discard. It's a correct but trivial piece of measure theory with a physics label attached.

Sources:
- [Pi-system (Wikipedia)](https://en.wikipedia.org/wiki/Pi-system)
- [Dynkin system (Wikipedia)](https://en.wikipedia.org/wiki/Dynkin_system)
- [MIT 6.436J Lecture 2 notes](https://ocw.mit.edu/courses/6-436j-fundamentals-of-probability-fall-2018/03cb805c752a7e89e52878e8e6270e34_MIT6_436JF18_lec02.pdf)
- [Harvard Math 154 lecture 4](https://abel.math.harvard.edu/~knill/teaching/math154_2026/handouts/lecture04.pdf)
- [Isotonic conditional laws (arXiv:2307.09032)](https://arxiv.org/pdf/2307.09032)
- [Price, Toy models for retrocausality (arXiv:1002.0906)](https://arxiv.org/abs/1002.0906)
