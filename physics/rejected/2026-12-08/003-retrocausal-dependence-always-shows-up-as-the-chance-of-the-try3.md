# Retrocausal dependence always shows up as the chance of the hidden variable landing in one interval with rational endpoints

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [003-retrocausal-dependence-always-shows-up-as-the-chance-of-the-try3.lean](003-retrocausal-dependence-always-shows-up-as-the-chance-of-the-try3.lean)

## Result
In any World where the hidden state depends on a future measurement setting, a single coarse yes/no question about the hidden variable already carries that dependence. The question is "does the hidden variable λ lie in the open interval (r, s)?", where r and s are rational numbers. There exist such r and s, and a change of one future setting with the other setting held fixed, such that the chance of λ ∈ (r, s) given the complete past changes for a non-null set of pasts.

This is surprising because the hypothesis only says that some whole probability law over a continuum of hidden values changes. It does not say which feature changes, and the change could be spread over uncountably many events. The claim is that a countable menu of interval questions always catches it. So the retrocausal effect cannot hide in fine structure that every rational-window measurement misses.

## How it follows from the hypothesis
1. The hypothesis gives one of two cases. In the first, settings a ≠ a' and a setting b exist with hidden(a,b)(o) ≠ hidden(a',b)(o) on a non-null set of pasts. The second case is the same with the roles of the two wings swapped.
2. Suppose the conclusion fails. Then for every pair of rationals (r, s), the chance of (r, s) is almost surely the same under the two settings.
3. ℚ × ℚ is countable, so the countably many "almost surely" statements combine into one: for almost every past o, the two laws agree on every rational open interval at once (`ae_all_iff`, applied twice).
4. Each law hidden(a,b)(o) is a probability measure because the kernel is Markov. A probability measure is locally finite, and a locally finite measure on ℝ is determined by its values on rational open intervals (`Real.measure_ext_Ioo_rat`). So the two laws are equal for almost every past.
5. That contradicts step 1. The other wing's case works the same way.

## Why the hypothesis is needed
Take the World built by `mkW` where every setting gives the same hidden kernel (always the Dirac mass at 0). Then the chance of every interval is the same for all settings at every past, so Result fails. Without retrocausal dependence there is nothing for the interval questions to detect.

```lean
open MeasureTheory ProbabilityTheory

/-- Chance, given the past `o`, that the hidden variable lies in the open interval
`(r, s)` with rational endpoints, when the settings are `a` and `b`. -/
def windowChance (w : World) (a : Fin w.sA) (b : Fin w.sB) (r s : ℚ) (o : ℝ) : ENNReal :=
  w.hidden a b o (Set.Ioo (r : ℝ) (s : ℝ))

/-- Some rational window question about the hidden variable has a chance, given the
complete past, that changes with one future setting (the other held fixed), for a
non-null set of pasts. -/
def Result (w : World) : Prop :=
  ∃ r s : ℚ,
    (∃ (a a' : Fin w.sA) (b : Fin w.sB),
      ¬ ∀ᵐ o ∂w.past, windowChance w a b r s o = windowChance w a' b r s o) ∨
    (∃ (a : Fin w.sA) (b b' : Fin w.sB),
      ¬ ∀ᵐ o ∂w.past, windowChance w a b r s o = windowChance w a b' r s o)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: This is a standard fact of measure theory and it says nothing new about retrocausality. Not worth keeping.

- **MATCH.** The English headline and summary say what `Result` says: there are rationals r, s and a change of one setting, with the other setting held fixed, such that hidden(·)(o)(Ioo r s) differs on a set of pasts of positive measure. The "this is surprising" and "cannot hide in fine structure" framing is commentary, not a stronger formal claim. The statement itself does not overclaim.

- **FROM_WILD.** The proof uses only one thing from `Hypothesis`: two Markov kernels differ on a set of positive measure. The rest is the standard fact that a locally finite measure on ℝ is fixed by its values on rational open intervals (a countable π-system that generates the Borel sets). A countable union of null sets (`ae_all_iff`) then finishes it.
  - Nothing about the physics plays a role. The timing of events, the spacelike separation, the Born-rule `agrees` constraint and the fact that the settings are in the future are never used.
  - Any two kernels indexed by anything would give the same result.
  - So the retrocausal content is decorative. The result is "two probability measures on ℝ that differ also differ on some rational interval", with the hypothesis relabelled.
  - The counterexample in "Why the hypothesis is needed" only shows that the two kernels must differ. That says nothing about retrocausality.

- **NOVELTY.** The key step is already in Mathlib as `Real.measure_ext_Ioo_rat`, alongside `Real.borel_eq_generateFrom_Ioo_rat` and `Real.isPiSystem_Ioo_rat`. It is textbook uniqueness of measures (Dynkin π-λ). Price's retrocausality framework adds no new content. Search: "Real.measure_ext_Ioo_rat mathlib measure determined by rational open intervals".

Sources:
- [Mathlib docs: MeasureTheory/Constructions/BorelSpace/Real](https://florisvandoorn.com/carleson/docs/Mathlib/MeasureTheory/Constructions/BorelSpace/Real.html)
- [mathlib4 docs: Lebesgue/Basic](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/Lebesgue/Basic)
- [mathlib3 docs: Stieltjes](https://leanprover-community.github.io/mathlib_docs/measure_theory/measure/stieltjes)
- [Price 2010, arXiv:1002.0906](https://arxiv.org/abs/1002.0906)
