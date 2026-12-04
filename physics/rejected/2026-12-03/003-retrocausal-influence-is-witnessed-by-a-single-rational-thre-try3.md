# Retrocausal influence is witnessed by a single rational threshold on the hidden variable

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [003-retrocausal-influence-is-witnessed-by-a-single-rational-thre-try3.lean](003-retrocausal-influence-is-witnessed-by-a-single-rational-thre-try3.lean)

## Result
Suppose the hidden state's law depends on a future measurement setting, for a non-null set of complete pasts. Then this dependence shows up in a single yes/no property of the hidden variable with a rational cutoff. More precisely, there is one wing, two settings on that wing, a fixed setting on the other wing, and a rational number r with this property: the chance that the hidden variable is at most r, given the complete past, changes when only that one future setting is changed. This happens for a non-null set of pasts.

So an observer at the hidden-state event who knows the past would need only one finite-precision binary test to gain information about a measurement setting that has not yet been chosen. Full knowledge of the hidden state's distribution is not needed.

## How it follows from the hypothesis
1. (`ext_rat_Iic`) A probability measure on ℝ is fixed by its values on the half-lines (-∞, r] for rational r. These half-lines form a π-system that generates the Borel σ-algebra, and two probability measures also agree on all of ℝ. Uniqueness of extension (`ext_of_generate_finite`) then gives equality.
2. (`ae_eq_of_rat_Iic`) Take two Markov kernels. Suppose that for each rational r, the masses they give to (-∞, r] agree for almost every past. There are only countably many rationals, so the countable union of null sets is null (`ae_all_iff`). This lets us swap the quantifiers: for almost every past, the masses agree at every rational r at once. By step 1, the two kernels are then almost surely equal.
3. (`main`) The hypothesis gives a pair of settings that differ on one wing, with the other wing held fixed, whose hidden-state kernels are not almost surely equal. Suppose that for every rational r the threshold probabilities agreed almost surely. Step 2 would then make the kernels almost surely equal, which is a contradiction. So some rational r is a witness.

## Why the hypothesis is needed
In the world `mkW` where every setting gives the same hidden-state kernel (a point mass at 0), each threshold probability is the same for all settings and all pasts. So the Result fails there (`needs`). Without a setting-dependent hidden law there is nothing for any threshold to detect. The surprising part is not that some difference exists. It is that measure-theoretic structure (countable generation of the Borel sets on the hidden-value space) forces any retrocausal dependence to be detectable by one coarse binary question, with a rational cutoff chosen once for a whole non-null set of pasts.

```lean
open MeasureTheory ProbabilityTheory

/-- Some future setting (on one wing, other setting fixed) changes, for a non-null set
of complete pasts, the probability that the hidden variable is at most a rational
threshold `r`. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB) (r : ℚ),
      ¬ ∀ᵐ o ∂w.past,
        w.hidden a b o (Set.Iic (r : ℝ)) = w.hidden a' b o (Set.Iic (r : ℝ))) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB) (r : ℚ),
      ¬ ∀ᵐ o ∂w.past,
        w.hidden a b o (Set.Iic (r : ℝ)) = w.hidden a b' o (Set.Iic (r : ℝ)))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core of the English claim matches Result. Result says there is a rational r, fixed for all pasts, such that the kernel masses on (-∞, r] are not equal for almost every past, for some change of setting on one wing. But the English then claims more than Result says. It says "an observer at the hidden-state event who knows the past would need only one finite-precision binary test to gain information about a measurement setting that has not yet been chosen". Result says nothing about observers, about information gain, or about whether anyone can carry out such a test. In these models the hidden variable is by design not accessible, which is the usual reason retrocausal models give for not allowing signalling. The "surprising part" paragraph also presents a textbook fact as if it were a discovery. Because the English says more than the Lean does, the answer is NO.
- **FROM_WILD.** Result is just the contrapositive of a standard fact. A probability measure on ℝ is fixed by its CDF values at rational points: the half-lines (-∞, r] with r rational form a π-system that generates the Borel sets. Since there are only countably many rationals, "equal for almost every past at each r" can be swapped to "for almost every past, equal at every r". The hypothesis is used only as "two Markov kernels are not almost everywhere equal". Nothing about retrocausality matters to the argument: not time order, not spacelike separation, not Bell or the Born rule, not agreement with quantum mechanics, not free settings. Any two Markov kernels ℝ → ℝ that differ on a non-null set give the same conclusion. The "retrocausal" label comes from naming the kernel index "future setting". So the physics content is decoration, and Result restates the hypothesis through a standard measure-theory lemma.
- **NOVELTY.** The search found the standard ingredients: Borel probability measures on ℝ correspond one-to-one with their CDFs, and uniqueness follows from a generating π-system ([arXiv 2503.21576](https://arxiv.org/pdf/2503.21576), [Kemp, UCSD notes](https://mathweb.ucsd.edu/~tkemp/280A/5.1.Radon-Measures-Before.pdf), [arXiv 2604.04267](https://arxiv.org/pdf/2604.04267), [Isabelle Distribution_Functions.thy](https://isabelle.in.tum.de/repos/isabelle/file/0a9688695a1b/src/HOL/Probability/Distribution_Functions.thy)). No source states the rational-threshold, almost-everywhere-kernel version word for word. Getting there needs only a countable intersection of null sets plus right-continuity of the CDF (my reasoning, not from these sources), so it counts as known textbook material (e.g. Billingsley's *Probability and Measure*). The retrocausality framing adds nothing new.
- **Verdict:** Don't keep it.
