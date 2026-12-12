# The Erdős similarity conjecture covers any finite family of infinite sets with a single set

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [057-the-erd-s-similarity-conjecture-covers-any-finite-family-of-try1.lean](057-the-erd-s-similarity-conjecture-covers-any-finite-family-of-try1.lean)

## Result
Take any finite collection A₁, …, Aₙ of infinite sets of reals. Then there is one Borel measurable set E of positive Lebesgue measure that contains no affine copy x + t·Aᵢ (t ≠ 0) of any of the Aᵢ.

For a single set this is the conjecture itself. Handling several sets at once is a real strengthening. The conjecture gives an avoiding set separately for A₁ and for A₂, but those two sets may be disjoint. Then their intersection is empty and there is no obvious common part of positive measure.

## How it follows from the hypothesis
1. **Translating keeps avoidance.** Suppose E contains no affine copy of A. Then no translate E − s = {y : y + s ∈ E} contains one either. If x + tA ⊆ E − s, then (x + s) + tA ⊆ E, which is impossible (`avoid_shift`).
2. **Two positive-measure sets overlap after some shift.** Let E and F be measurable sets of positive measure. Consider P = {(x, s) : x ∈ E, x + s ∈ F} in the plane and compute its measure with Tonelli in two ways.
   - Slicing at fixed x: the slice is a translate of F when x ∈ E and empty otherwise. So the measure of P is vol(F)·vol(E), which is positive.
   - Slicing at fixed s: the slice is E ∩ (F − s). So the measure of P is ∫ vol(E ∩ (F − s)) ds.
   If every vol(E ∩ (F − s)) were 0, the integral would be 0, which contradicts the first computation. So some shift s gives vol(E ∩ (F − s)) > 0 (`exists_shift_pos`).
3. **From null-measurable to measurable.** The set given by the hypothesis is only null-measurable. It contains a measurable subset of the same measure, and any subset of an avoiding set still avoids every copy of A.
4. **Induction on the family.** For the empty family, take E = ℝ. Now add a set A to the family.
   - The induction hypothesis gives a measurable E₁ of positive measure that avoids copies of the old sets.
   - The hypothesis together with step 3 gives a measurable E₂ of positive measure that avoids copies of A.
   - Step 2 gives a shift s such that E₁ ∩ (E₂ − s) has positive measure.
   - This intersection lies inside E₁, so it avoids copies of the old sets. It also lies inside E₂ − s, so by step 1 it avoids copies of A.
5. **Converse.** Applying Result to a family with just one set gives back the hypothesis. So Result and Hypothesis are equivalent (`reverse`).

## Why the hypothesis is needed
A family with only one set is already the full Erdős similarity conjecture, which is open even for sets like Aᵢ = {2⁻ᵏ}. Steps 1 to 3 only combine avoiding sets that already exist. None of them creates an avoiding set from nothing, so each set in the family needs the hypothesis to supply one. Because the converse also holds, a proof of Result without the hypothesis would prove the conjecture.

```lean
/-- Simultaneous form: any finite family of infinite sets is avoided, in all its affine copies,
by a single measurable set of positive Lebesgue measure. -/
def Result : Prop :=
  ∀ S : Finset (Set ℝ), (∀ A ∈ S, A.Infinite) →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
      ∀ A ∈ S, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** On ℝ, Lean's `MeasurableSet` means Borel measurable, so "one Borel measurable set E of positive Lebesgue measure" matches Result. The finite family, the infinite sets, the `t ≠ 0` condition and the clause about no affine copies of any Aᵢ all line up too. One complaint about the prose: it calls the result "a real strengthening" and then proves it is equivalent to Hypothesis (`reverse`). The two claims contradict each other. The formal statement doesn't overclaim, so this doesn't change MATCH.
- **From wild: NO.** Result is just the Hypothesis restated. With |S| = 1 it is exactly Hypothesis (switching NullMeasurable to Measurable is trivial). Going from one set to finitely many needs only standard facts:
  - translates of an avoiding set still avoid;
  - Steinhaus/Tonelli: two sets of positive measure have a translate overlapping in positive measure, because ∫ vol(E ∩ (F − s)) ds = vol(E)·vol(F);
  - subsets of an avoiding set still avoid;
  - induction on the family.
  None of this touches the hard content of the conjecture. The hypothesis is applied once per set as a black box. So Result is equivalent to the hypothesis by a routine closure argument and adds no mathematical content. Under the rubric ("restatement or special case", "known mathematics"), that's a NO.
- **Novelty.** I ran one standard search: "Erdős similarity conjecture finitely many sets simultaneously avoid single set positive measure". It found no explicit statement of the finite-family form. What it did find:
  - Bourgain's result that S₁+S₂+S₃ is not universal. That is about sums of sets, so it is a different statement.
  - The Lebesgue-density fact that finite sets are universal.
  - The 50-year survey, Gallagher–Lai–Weber (arXiv 2412.11062).

  Not finding it in print doesn't make it new. Steinhaus intersection arguments like this are folklore in the area, and specialists would see the equivalence as obvious. One search isn't exhaustive, and I didn't read the survey's full text.
- **Verdict.** Not worth keeping. It's a correct but trivial equivalence that only repackages the open conjecture.

Sources:
- [Fifty years of the Erdős similarity conjecture (arXiv 2412.11062)](https://export.arxiv.org/pdf/2412.11062)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/2412.11062)
- [On the Erdős similarity problem (arXiv 1512.05607)](https://arxiv.org/pdf/1512.05607)
- [Erdős similarity problem via bi-Lipschitz embedding (arXiv 2312.01319)](https://arxiv.org/pdf/2312.01319)
- [Exceptional parameters in the Erdős similarity problem (arXiv 2611.15734)](https://arxiv.org/pdf/2611.15734)
- [Sets of full measure avoiding Cantor sets (arXiv 2209.10823)](https://arxiv.org/pdf/2209.10823)
- [MathWorld: Erdős Similarity Conjecture](https://mathworld.wolfram.com/ErdosSimilarityConjecture.html)
