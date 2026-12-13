# Retrocausal influence shows up in the chance of the hidden state lying in an interval with rational endpoints

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [003-retrocausal-influence-shows-up-in-the-chance-of-the-hidden-s-try1.lean](003-retrocausal-influence-shows-up-in-the-chance-of-the-hidden-s-try1.lean)

## Result
Take any world where the hidden state depends on a future measurement setting. Then there are rational numbers p and q for which one yes/no question already shows that dependence: "does the hidden state lie in the open interval (p, q)?" Change one future setting and keep the complete past and the other setting fixed. The chance of a yes then changes, on a set of pasts with nonzero probability.

So retrocausal influence never has to hide in fine details of the hidden-state law, such as irrational thresholds or uncountably many events. A single coarse-graining with rational thresholds is enough to show it. This gives a countable list of candidate tests, and at least one of them must succeed. The converse also holds: if such an interval witness exists, the hypothesis holds.

## How it follows from the hypothesis
1. The hypothesis gives one wing and two settings for it: `a` and `a'` with `b` fixed, or `b` and `b'` with `a` fixed. For these settings, the claim that the two hidden-state laws `K o` and `L o` agree for almost every past `o` is false.
2. Suppose, for contradiction, that for every pair of rationals `p, q` the chances `K o (p,q)` and `L o (p,q)` agree for almost every past.
3. There are only countably many pairs of rationals. Applying `ae_all_iff` twice gives one full-measure set of pasts on which all the rational-interval chances agree at the same time.
4. Each `K o` is a probability measure because the kernel is Markov, so it is locally finite. A locally finite measure on ℝ is determined by its values on open intervals with rational endpoints. So for those pasts, `Real.measure_ext_Ioo_rat` gives `K o = L o`.
5. Then `K o = L o` for almost every past, which contradicts step 1. So some rational interval is a witness, and that is `Result`.
6. Converse: if the interval chances differ on a set of pasts that is not null, the laws themselves differ there. That gives `Hypothesis`.

## Why the hypothesis is needed
Take the world from `notAlways`. There the hidden law is the point mass at 0 for every setting. Every interval chance is then the same for all settings at every past, so no rational interval can be a witness and `Result` fails. In the Lean proof, `needs` follows from `reverse` together with `notAlways`.

```lean
open MeasureTheory ProbabilityTheory

/-- A countable, operational witness of retrocausality: for some rational interval,
the chance that the hidden state lies in it changes when one future setting is changed
(complete past and other setting held fixed), on a non-null set of pasts. -/
def Result (w : World) : Prop :=
  ∃ p q : ℚ,
    (∃ (a a' : Fin w.sA) (b : Fin w.sB),
      ¬ ∀ᵐ o ∂w.past,
        w.hidden a b o (Set.Ioo (p : ℝ) (q : ℝ)) = w.hidden a' b o (Set.Ioo (p : ℝ) (q : ℝ))) ∨
    (∃ (a : Fin w.sA) (b b' : Fin w.sB),
      ¬ ∀ᵐ o ∂w.past,
        w.hidden a b o (Set.Ioo (p : ℝ) (q : ℝ)) = w.hidden a b' o (Set.Ioo (p : ℝ) (q : ℝ)))
```

## Check report (separate AI call)
**Verdict:** This isn't worth keeping. Result is equivalent to Hypothesis because of a textbook fact about measures on ℝ, and none of the physics is used.

MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH**
- **Formal content agrees.** Result says some rational interval (p,q) has a different chance under two settings, on a non-null set of pasts. The English describes that correctly.
- **The English claims more than the Lean proves.** It says "This gives a countable list of candidate tests, and at least one of them must succeed." But the hidden state is unobservable by construction: the `agrees` field only constrains statistics averaged over it. So these "tests" cannot be run, and "operational" in the docstring is misleading.
- **"Interval" has no physical meaning.** Hidden states and pasts are coded by reals "via embedding" of a standard Borel space. Which sets count as intervals depends on that arbitrary encoding. "Irrational thresholds" and "coarse-graining with rational thresholds" are artefacts of the encoding, not physics.
- **The converse is not part of Result.** The English cites it (as a separate lemma, `reverse`), but Result itself is one direction only.

**2. FROM_WILD**
- **The proof is pure measure theory.** It uses only these facts:
  - the kernels are Markov, so each law is a probability measure;
  - probability measures on ℝ that agree on rational open intervals are equal (`Real.measure_ext_Ioo_rat`, the π-λ uniqueness theorem);
  - countably many "almost everywhere" statements can be combined (`ae_all_iff`).
- **Nothing physical is touched.** The proof never uses retrocausality, the Born rule, `agrees`, the spacelike separation, locality or free settings.
- **The hypothesis works only as a label.** "Two Markov kernels differ on a non-null set of pasts" is restated as "they differ on some set from a countable generating π-system". The same statement holds for any pair of kernels into ℝ, whatever they model.
- **"Why the hypothesis is needed" is empty.** Result is logically equivalent to Hypothesis, so of course it needs it.

**3. NOVELTY**
- **This is standard.** It is the uniqueness of measures that agree on a π-system, applied to the countable π-system of rational open intervals that generates the Borel sets. It appears in any graduate measure-theory course, and Mathlib already has it as `Real.measure_ext_Ioo_rat`.
- **Searched:** "probability measure on R determined by open intervals with rational endpoints … π-system". Found:
  - https://planetmath.org/UniquenessOfMeasuresExtendedFromApisystem
  - https://en.wikipedia.org/wiki/Pi-system
  - https://en.wikipedia.org/wiki/Dynkin_system
  - https://mpaldridge.github.io/assets/pdf/ma40042-notes-08.pdf
  - https://www.math.lsu.edu/~sengupta/7360f09/DynkinPiLambda.pdf
- **Nothing on the physics side.** Price's retrocausality paper (arXiv:1002.0906) and the work that followed it add no content here.

Sources:
- [PlanetMath – uniqueness of measures extended from a π-system](https://planetmath.org/UniquenessOfMeasuresExtendedFromApisystem)
- [Wikipedia – Pi-system](https://en.wikipedia.org/wiki/Pi-system)
- [Wikipedia – Dynkin system](https://en.wikipedia.org/wiki/Dynkin_system)
- [MA40042 Measure Theory notes](https://mpaldridge.github.io/assets/pdf/ma40042-notes-08.pdf)
- [LSU – Dynkin π-λ notes](https://www.math.lsu.edu/~sengupta/7360f09/DynkinPiLambda.pdf)
