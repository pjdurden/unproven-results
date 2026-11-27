# Under the ×2 ×3 conjecture, every non-Lebesgue ergodic measure lives on rational points

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [096-under-the-2-3-conjecture-every-non-lebesgue-ergodic-measure-try1.lean](096-under-the-2-3-conjecture-every-non-lebesgue-ergodic-measure-try1.lean)

## Result
Let μ be a Borel probability measure on the circle ℝ/ℤ. Suppose μ is invariant under x ↦ 2x and x ↦ 3x, and is ergodic for the joint action. Then either μ is Lebesgue measure, or the set of irrational points has μ-measure zero.

Here the rational points are the points of finite additive order, meaning n·x = 0 for some n ≥ 1. The second case covers every non-Lebesgue measure, including ones that are not obviously atomic. All of them give full mass to the countable set ℚ/ℤ.

## How it follows from the hypothesis
1. Apply the hypothesis to μ. Either μ is Lebesgue, which settles the first case, or μ gives zero mass to the complement of some finite set F.
2. **Iterates.** The k-th iterate of ×2 sends x to 2^k·x (proved by induction).
3. **An atom's orbit never loses mass.** The k-th iterate of ×2 preserves μ, and x lies in the preimage of {2^k·x}. So μ{x} ≤ μ{2^k·x} for every k.
4. **Distinct orbit points.** Suppose x has infinite order and i < j. Write 2^j = 2^i + d with d > 0. If 2^i·x = 2^j·x, then cancelling gives d·x = 0, a contradiction. So the points 2^k·x are pairwise distinct.
5. **Atoms are rational.** If μ{x} > 0 and x has infinite order, the singletons {2^k·x} are pairwise disjoint. By countable additivity, μ of their union is at least the sum over k of μ{x}, which is infinite. This contradicts μ being a probability measure. So every atom of μ has finite order.
6. **Conclusion.** Every irrational point is either outside F, or is a point of F with zero mass by step 5. The first set is null by step 1. The second is a finite union of null sets. So the irrational points form a null set.

## Why the hypothesis is needed
Without the conjecture, nothing rules out an ergodic ×2 ×3-invariant measure that has no atoms and is not Lebesgue, such as a fractal measure on irrational points. Proving the Result outright would exclude every such measure. That is the open core of Furstenberg's problem, and it is not known even under positive entropy assumptions in general. The hypothesis supplies the dichotomy "Lebesgue or finite support". The argument in steps 2 to 5 then turns finite support into "concentrated on rational points".

```lean
open MeasureTheory

/-- Every jointly ergodic ×2 ×3-invariant probability measure on the circle is Lebesgue
or is concentrated on rational points (points of finite additive order). -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    (μ = volume ∨ μ {x : UnitAddCircle | ¬ IsOfFinAddOrder x} = 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean Result. "Rational point" is defined as a point of finite additive order, and "irrational points have μ-measure zero" is `μ {x | ¬IsOfFinAddOrder x} = 0`. The English adds nothing beyond what Result says.
- **Why FROM_WILD is NO.** Result is a restatement of the conjecture, not a new consequence of it. In the non-Lebesgue case it says μ lives on the countable set ℚ/ℤ, so μ is purely atomic. That excludes exactly the non-atomic, non-Lebesgue ergodic measures, which is the whole open core of Furstenberg's problem. The step from Result back to the conjecture is also routine. Step 3 of the proof gives μ{x} ≤ μ{2^k x}, which with ergodicity forces an atomic ergodic measure onto one finite orbit. So Hypothesis and Result are essentially equivalent, and the proof only turns "finite support" into "supported on rationals."
- **That conversion is standard.** A finite invariant set under ×2 consists of periodic points, and those are rational. The proof's pigeonhole argument on atoms is textbook material. The hypothesis is used once, as a direct instantiation, followed by an elementary corollary.
- **Novelty.** The literature already states the conjecture as "Lebesgue or atomic." The atomic ergodic measures are known to be uniform measures on finite orbits of rationals whose denominators are coprime to 6 (see the survey). "Concentrated on ℚ/ℤ" is a standard reformulation, not a new result.
- **Searched:** "Furstenberg ×2 ×3 conjecture ergodic invariant measure Lebesgue or finitely supported on rational points."
- **Verdict:** not worth keeping. It is a near-tautological reformulation of the hypothesis.

Sources:
- [Furstenberg's Times 2, Times 3 Conjecture (a Short Survey), arXiv 2110.05989](https://arxiv.org/html/2110.05989v16)
- [Empirical approach to the ×2,×3 conjecture, arXiv 1901.01452](https://arxiv.org/pdf/1901.01452)
- [Formulations of Furstenberg's ×2×3 conjecture, arXiv 2410.22701](https://arxiv.org/pdf/2410.22701)
- [Rudolph, ×2 and ×3 invariant measures and entropy](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/64243AD8323B37089540F911F8CC77EB/S0143385700005629a.pdf/2-and-3-invariant-measures-and-entropy.pdf)
