# Erdős similarity conjecture gives a compact avoiding set inside [0,1]

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [057-erd-s-similarity-conjecture-gives-a-compact-avoiding-set-ins-try1.lean](057-erd-s-similarity-conjecture-gives-a-compact-avoiding-set-ins-try1.lean)

## Result
Assume the hypothesis. Then for every infinite set A of reals there is a **compact** set K inside [0,1] with positive Lebesgue measure such that K contains no affine copy x + tA with t ≠ 0.

So no infinite pattern is forced to appear in every compact subset of the unit interval with positive measure. The hypothesis itself only gives a null-measurable set with positive measure, and that set may be unbounded and have no topological structure.

## How it follows from the hypothesis
1. Apply the hypothesis to A. This gives a null-measurable set E with positive measure that contains no affine copy of A.
2. Take a Borel measurable set F ⊆ E that is almost everywhere equal to E. Then F has the same positive measure as E.
3. The intervals [n, n+1) for n ∈ ℤ cover ℝ, because each y lies in [⌊y⌋, ⌊y⌋+1). If every slice F ∩ [n, n+1) had measure zero, then F would be a countable union of null sets and would have measure zero. So some slice S = F ∩ [n, n+1) has positive measure.
4. Shift S down to G = {y : y + n ∈ S}. G is measurable, lies in [0,1], and has the same measure as S because Lebesgue measure is translation invariant. So G has positive and finite measure.
5. Lebesgue measure is inner regular on measurable sets of finite measure. So there is a compact K ⊆ G with positive measure.
6. Suppose x + tA ⊆ K with t ≠ 0. Then for every a in A, the point (x + n) + t·a = (x + t·a) + n lies in S ⊆ F ⊆ E. So (x + n) + tA ⊆ E, which contradicts step 1.

## Why the hypothesis is needed
The Result is at least as strong as the hypothesis: a compact set is measurable, and the converse direction is immediate. So the Result is equivalent to the Erdős similarity conjecture, which is open. Unconditionally, avoiding sets are known only for special classes of A, not for every infinite A. The hypothesis gives the avoiding set, and steps 2 to 6 move it into a compact set inside [0,1] without losing the avoidance property.

```lean
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite →
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Set.Icc (0:ℝ) 1 ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) K ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ K)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: This is the conjecture restated, not a consequence of it. It's not worth keeping.

- **Match:** The English claim says exactly what Result says: for every infinite A there is a compact K inside [0,1] with positive measure that contains no copy x + tA with t ≠ 0. It claims nothing more.
- **Why it fails FROM_WILD:** The claim's own "Why the hypothesis is needed" section admits that Result is equivalent to the hypothesis, because a compact set is measurable. Steps 2–6 are standard measure theory: take a Borel version of E, cut it into unit-interval slices, translate one slice into [0,1], and use inner regularity to get a compact subset. Avoidance carries over because a copy inside K shifts to a copy inside E. The hypothesis is applied once to the same A and passed straight through. That makes Result a restatement of the conjecture.
- **Why it's known:** Saying "compact" or "closed" instead of "measurable" is the standard reduction in this literature.
  - Lemma A.1 in [arXiv 2204.12720](https://arxiv.org/pdf/2204.12720) says A is universal if and only if every compact K with positive measure contains a copy of A.
  - [arXiv 1512.05607](https://arxiv.org/pdf/1512.05607) treats measurable and closed avoiding sets as equivalent.
  - The survey [arXiv 2412.11062](https://export.arxiv.org/pdf/2412.11062) notes the same reductions, including the bounded case.
  - [MathWorld](https://mathworld.wolfram.com/ErdosSimilarityConjecture.html) and [arXiv 2001.02395](https://arxiv.org/pdf/2001.02395) both state the conjecture with a compact E. That 2020 paper claims a full proof that the survey doesn't accept.
  - [arXiv 2611.02454](https://arxiv.org/pdf/2611.02454) covers only the geometric case and is not relevant to this reduction.

Searched: "Erdős similarity conjecture equivalent formulation compact set positive measure without loss of generality closed bounded".
