# Under retrocausality, one rational window of the hidden variable shows the dependence on a future setting

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [003-under-retrocausality-one-rational-window-of-the-hidden-varia-try1.lean](003-under-retrocausality-one-rational-window-of-the-hidden-varia-try1.lean)

## Result
Take any World where the hidden state depends on a future measurement setting, in the sense of the hypothesis. Then one wing has two distinct settings, and the other wing has a fixed setting, such that the following holds. For some rationals p and q, the past has positive probability of being one in which the chance that the hidden variable falls in the open interval (p, q) changes when that one future setting is switched.

So the retrocausal influence can never be spread out without a trace. A single yes/no question ("is λ in (p, q)?") with rational endpoints can always detect it, on a set of pasts of positive probability. The converse also holds, so this gives an exact characterisation in terms of countably many window probabilities.

## How it follows from the hypothesis
1. The hypothesis gives, say on wing A, settings a and a′, a setting b, and a non-null set of pasts on which the laws `hidden a b o` and `hidden a′ b o` differ. Wing B is handled the same way.
2. Assume the opposite: for every pair of rationals (p, q), the window probabilities agree for almost every past. There are only countably many rational windows, so their exceptional null sets together form a null set. So for almost every past, all window probabilities agree at once (`ae_all_iff`, used twice).
3. Each kernel value is a probability measure, because the kernel is Markov. A finite measure on ℝ is fixed by its values on rational open intervals (`Real.measure_ext_Ioo_rat`). So the two laws are equal for almost every past, which contradicts step 1. Hence some rational window has a non-null set of pasts where its probability differs.
4. The two settings must be different, because identical settings give identical laws at every past.
5. "Not almost everywhere equal" means the set of pasts where the window probabilities differ has nonzero measure, so its measure is positive.

## Why the hypothesis is needed
Take the World `mkW` where the hidden law is the same point mass for every setting and wing B has only one setting.
- **First case of Result:** the set of pasts where the window probabilities differ is empty, so its measure is 0, not positive.
- **Second case of Result:** it needs two distinct settings on wing B, but wing B has only one.

So Result fails in this World, which means it does not follow from the structure of a World alone. The converse (`reverse`) also holds: if a window probability differs on a non-null set of pasts, then the laws themselves differ there.

```lean
open MeasureTheory ProbabilityTheory

/-- Some single rational window of the hidden variable has a probability that shifts,
on a set of pasts of positive probability, when one future setting is changed. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB) (p q : ℚ), a ≠ a' ∧
      0 < w.past {o | (w.hidden a b o) (Set.Ioo (p : ℝ) q)
                        ≠ (w.hidden a' b o) (Set.Ioo (p : ℝ) q)}) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB) (p q : ℚ), b ≠ b' ∧
      0 < w.past {o | (w.hidden a b o) (Set.Ioo (p : ℝ) q)
                        ≠ (w.hidden a b' o) (Set.Ioo (p : ℝ) q)})
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core sentence matches the Lean `Result`. On one wing there are two distinct settings and a fixed setting on the other. For some rationals p, q, the set of pasts where the probability of (p, q) differs has positive `past`-measure. But the English claims more than that:
  - "The converse also holds, so this gives an exact characterisation…" The converse (`reverse`) is not part of `Result` and does not appear in the submitted code, so it was not checked here.
  - "The retrocausal influence can never be spread out without a trace" is physics interpretation. `Result` doesn't support it. The rational window is a test on the *law* of the hidden variable given the full past. Nobody can observe that, so it isn't a "trace" in any operational sense.
  - Under the "no more" rule, that is a NO.
- **FROM_WILD.** `Result` is the hypothesis restated through a standard measure-theory fact. Two finite (here, probability) measures on ℝ that agree on every open interval with rational endpoints are equal. Those intervals are a countable π-system that generates the Borel σ-algebra (Dynkin π-λ; Mathlib's `Real.measure_ext_Ioo_rat`). Countability plus `ae_all_iff` turns "laws differ on a non-null set" into "some rational window differs on a non-null set".
  - Nothing physical is used. Minkowski structure, Born rule, `agrees`, `LocallyCausal` and `FreeSettings` are never touched. The same proof works for any family of Markov kernels ℝ → ℝ indexed by anything.
  - The `a ≠ a'` condition is trivial, since equal indices give equal kernels.
  - The "why the hypothesis is needed" counterexample only shows that `Result` doesn't hold for every World. It doesn't show that `Result` depends on the retrocausal content: the theorem is a change of variables on the definition of `Hypothesis`.
  - It is a restatement or reformulation, so NO.
- **NOVELTY.** The underlying fact is textbook. Measures are determined by values on a generating π-system, and rational-endpoint intervals are a countable generating π-system for Borel(ℝ). Applying it to kernel values almost everywhere is a routine exercise. It does nothing for retrocausality (Price 2010, arXiv:1002.0906) or the Bell/Lorentz-invariance question. One search was run: "finite measure on R determined by values on open intervals with rational endpoints pi-system uniqueness kernels equal almost everywhere countable generator". It returned standard references:
  - [Pi-system (Wikipedia)](https://en.wikipedia.org/wiki/Pi-system)
  - [Dynkin system (Wikipedia)](https://en.wikipedia.org/wiki/Dynkin_system)
  - [PlanetMath: uniqueness of measures extended from a π-system](https://planetmath.org/UniquenessOfMeasuresExtendedFromAPiSystem)
  - [LSU notes on the Dynkin π-λ theorem](https://www.math.lsu.edu/~sengupta/7360f09/DynkinPiLambda.pdf)
  - [Lebesgue integration, detailed proofs for Coq (arXiv:2101.05678)](https://arxiv.org/pdf/2101.05678)
- **Verdict: don't keep it.** It's a correct Lean exercise in measure-theory bookkeeping, but it says nothing new about retrocausality. Even as a modelling note it adds nothing, because `World` already codes hidden states as reals.
