# Under the ×2 ×3 conjecture, every non-Lebesgue ergodic invariant measure lives on common periodic points

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [096-under-the-2-3-conjecture-every-non-lebesgue-ergodic-invarian-try1.lean](096-under-the-2-3-conjecture-every-non-lebesgue-ergodic-invarian-try1.lean)

## Result
Take any Borel probability measure μ on the circle ℝ/ℤ that is invariant under x ↦ 2x and x ↦ 3x and ergodic for the joint action. If μ is not Lebesgue measure, then μ-almost every point x is periodic under doubling and also periodic under tripling. That means 2^m x = x for some m ≥ 1 and 3^k x = x for some k ≥ 1.

These common periodic points are exactly the rationals whose denominator is coprime to 6. The Result is stated only in terms of periodicity.

## How it follows from the hypothesis
1. Fix μ as in the Result with μ ≠ Lebesgue. The hypothesis then rules out the Lebesgue case and gives a finite set F with μ(Fᶜ) = 0. So μ-almost every x lies in F.
2. For each y in F with μ{y} = 0, almost every x differs from y. Because F is finite, these finitely many almost-sure statements combine into one. So μ-almost every x is an atom, meaning μ{x} > 0.
3. A measure-preserving map of a finite measure space is conservative. This is Poincaré recurrence, which Mathlib proves as `MeasurePreserving.conservative`. Apply it to the set {x}, which has positive measure. Some point of {x} returns to {x} after m ≠ 0 steps, so T^[m] x = x.
4. Use step 3 once with T = ×2 and once with T = ×3. Together with step 2, this shows that almost every point is periodic for both maps.

## Why the hypothesis is needed
Without the hypothesis, nothing prevents a non-atomic ergodic ×2, ×3-invariant measure other than Lebesgue. Any non-atomic measure gives the countable set of periodic points measure zero, so it would violate the Result. Ruling out such measures (positive-dimensional "fractal" measures) is exactly the open part of Furstenberg's conjecture. The known partial result (Rudolph–Johnson) only covers measures of positive entropy. So the Result cannot be proved without some form of the conjecture.

```lean
open MeasureTheory

/-- `x` is periodic both for doubling and for tripling on the circle. -/
def CommonPeriodic (x : UnitAddCircle) : Prop :=
  (∃ m : ℕ, 0 < m ∧ (timesN 2)^[m] x = x) ∧ (∃ m : ℕ, 0 < m ∧ (timesN 3)^[m] x = x)

def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ → μ ≠ volume →
    ∀ᵐ x ∂μ, CommonPeriodic x
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English claim says what the Lean Result says. The Lean `volume` on `UnitAddCircle = AddCircle 1` is normalized Haar measure, which is the same as Lebesgue. `JointlyErgodic23` correctly states ergodicity for the joint action, and `CommonPeriodic` matches "2^m x = x and 3^k x = x". The English adds one remark that the Lean doesn't state: the common periodic points are exactly the rationals whose denominator is coprime to 6. That remark is true and is labelled as outside the Result, so I don't count it as overclaiming.

**From the wild part.** The Result needs the conjecture, but only as a slightly weakened restatement of its conclusion, so the answer is NO.
- **The proof is trivial bookkeeping.** The hypothesis gives finite support. On a finite support, almost every point is an atom, and Poincaré recurrence makes each atom periodic. Nothing beyond the hypothesis does any work.
- **The Result is essentially equivalent to the hypothesis.** The converse is also easy. The common periodic points are countable, so a measure living on them is atomic. Joint ergodicity then puts it on one orbit, and that orbit is finite because a rational with denominator q has only finitely many images under ×2 and ×3 (at most φ(q)). So "Result ⇔ Hypothesis" holds up to routine steps.
- **This is the standard form of the conjecture.** The literature already states it as "a non-Lebesgue ergodic measure must be the counting measure on a finite orbit of rationals with denominator coprime to 6". Tal's survey also notes that the ergodic and non-atomic formulations are equivalent. The "Why the hypothesis is needed" section in the claim is just another way of saying the Result *is* the conjecture.

**Novelty.** I ran one search, for the conjecture together with atomic measures on finite orbits of rationals with denominator coprime to 6. The sources describe the measures this Result allows, which are the normalized counting measures on finite orbits of such rationals, as the standard trivial case. Tal's survey states the conjecture as "the only atomless invariant measure is Lebesgue" and notes that the ergodic version is equivalent. Downarowicz–Huczek describe those finite orbits explicitly. The Result is a textbook reformulation, not a new consequence.

**Verdict:** not worth keeping. It is a decorative restatement of the hypothesis.

Sources:
- [Tal, Furstenberg's Times 2, Times 3 Conjecture (a Short Survey), arXiv 2110.05989](https://arxiv.org/html/2110.05989v16)
- [ar5iv version of the survey](https://ar5iv.labs.arxiv.org/html/2110.05989)
- [PDF of the survey](https://arxiv.org/pdf/2110.05989)
- [Downarowicz–Huczek, Empirical approach to the ×2,×3 conjecture, arXiv 1901.01452](https://ar5iv.labs.arxiv.org/html/1901.01452)
- [PDF of Downarowicz–Huczek](https://arxiv.org/pdf/1901.01452)
- [Formulations of Furstenberg's ×2×3 conjecture in complex analysis and operator algebras](https://arxiv.org/pdf/2410.22701)
- [Master's paper on the topic](https://atkm.github.io/projects/masters-paper.pdf)
- [Equidistribution from Fractals](https://arxiv.org/pdf/1302.5792)
- [Quantitative pyjama](https://arxiv.org/pdf/2510.17744)
- [A solution to the Pyjama Problem](https://arxiv.org/pdf/1305.1514)
