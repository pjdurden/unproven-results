# No infinite planar set is unavoidable under independent axis scalings and axis swaps

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [057-no-infinite-planar-set-is-unavoidable-under-independent-axis-try2.lean](057-no-infinite-planar-set-is-unavoidable-under-independent-axis-try2.lean)

## Result
Let S be any infinite set of points in the plane ℝ². Then there is a measurable set E ⊆ ℝ² of positive area that contains no copy of S of either of these two kinds, for any reals x, y and any nonzero a, d:

1. the scaled copy {(x + a·u, y + d·v) : (u,v) ∈ S}, where the two axes are scaled independently (this includes all homothetic copies x + tS and reflections in the axes);
2. the swapped copy {(x + a·v, y + d·u) : (u,v) ∈ S}, which also exchanges the axes (this includes rotations by 90° and the reflection in the diagonal).

A single set E works for all copies of both kinds at once.

## How it follows from the hypothesis
1. **Measurable version of the hypothesis.** For every infinite B ⊆ ℝ there is a measurable F of positive measure that contains no copy x + tB with t ≠ 0. The hypothesis gives a null-measurable set E. Take a measurable F ⊆ E that agrees with E almost everywhere, so vol F = vol E > 0. Any subset of E still avoids every copy of B.
2. **One projection is infinite.** If both coordinate projections of S were finite, S would sit inside their product, which is finite. So at least one of them is infinite. Call it B.
3. **The set.** Take F for B as in step 1 and set E = F × F. It is measurable, and since planar volume is the product measure, vol E = (vol F)² > 0.
4. **Avoidance.** Suppose B is the first projection. A scaled copy inside F × F would put x + a·B inside F, through its first coordinates. A swapped copy would put y + d·B inside F, through its second coordinates. Either way this contradicts step 1. The case where B is the second projection is symmetric.

## Why the hypothesis is needed
The Result implies the hypothesis. Given an infinite A ⊆ ℝ, apply the Result to S = A × {0}. By Fubini, some horizontal slice of E has positive length, and that slice contains no copy x + tA. So the Result is exactly as hard as the open Erdős similarity conjecture. Proving it outright would settle that conjecture, including the open case A = {2⁻ⁿ}. Step 4 is where the wild content is used: a positive-measure set that avoids an infinite pattern has to be supplied for an arbitrary infinite projection B. Nothing unconditional provides that. The converse argument is not formalized below.

```lean
/-- Copy of a planar set under translation by `(x, y)` and independent axis scalings `a`, `d`. -/
def planarCopy (x y a d : ℝ) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (x + a * p.1, y + d * p.2)) '' S

/-- Copy of a planar set after swapping the axes, then scaling and translating. -/
def swappedCopy (x y a d : ℝ) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (x + a * p.2, y + d * p.1)) '' S

/-- Every infinite planar set is avoided by some measurable set of positive area, simultaneously
for all copies under translations, independent nonzero axis scalings, and axis swaps. -/
def Result : Prop :=
  ∀ S : Set (ℝ × ℝ), S.Infinite →
    ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) E ∧
      ∀ x y a d : ℝ, a ≠ 0 → d ≠ 0 →
        ¬ (planarCopy x y a d S ⊆ E) ∧ ¬ (swappedCopy x y a d S ⊆ E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim matches the Lean `Result`: one measurable E with positive planar measure that avoids every independent-axis-scaled copy and every axis-swapped copy (a, d ≠ 0). The examples it gives are correct special cases. Homotheties are a = d. Reflections in the axes come from sign choices. A 90° rotation is the swapped copy with a = −1, d = 1, and the diagonal reflection is a = d = 1. The claim that Result implies the hypothesis is commentary, not part of what `Result` states, and is flagged as not formalized. It is also correct: take S = A×{0} and use Fubini on the slices.
- **From wild: NO.** The derivation is trivial. Take the hypothesis for one infinite projection B, pass to a measurable a.e.-equal subset, use the product set F×F, and project a copy back to one coordinate. No new idea is needed. The user's own note shows that Result is equivalent to the hypothesis, so this is a two-dimensional restatement of the Erdős similarity conjecture in a product/projection wrapper. The wild part is used, but only by instantiating it on a projection. That is decorative use or a restatement, which the criteria count as NO.
- **Novelty: KNOWN.** Li–Wang–Xu (arXiv 2512.02146) state a generalized Erdős similarity conjecture for infinite sets in ℝ^d, d > 1, which avoids a broader class of copies than the axis-scaled and swapped ones here. They show by slicing that it implies the one-dimensional conjecture, the same slice argument as the converse here. The forward direction, getting d dimensions from one through products and projections, is the standard folklore move. Bourgain's sumset result and Kolountzakis's almost-everywhere version are covered in the 50-year survey (2412.11062). I found no paper that states exactly this planar version with swaps, but it is an immediate corollary of standard tricks.
- **Verdict:** not worth keeping.

Sources:
- [Li–Wang–Xu, On the Eigen-Falconer theorem in ℝ^d (arXiv 2512.02146)](https://arxiv.org/pdf/2512.02146)
- [Fifty years of the Erdős similarity conjecture (arXiv 2412.11062)](https://export.arxiv.org/pdf/2412.11062)
- [Iosevich–Yavicoli (arXiv 2604.01493)](https://arxiv.org/html/2604.01493v1)
