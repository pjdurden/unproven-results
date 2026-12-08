# Finitely many infinite patterns can be avoided together inside any set of positive measure

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [057-finitely-many-infinite-patterns-can-be-avoided-together-insi-try1.lean](057-finitely-many-infinite-patterns-can-be-avoided-together-insi-try1.lean)

## Result
Let F be any Lebesgue measurable set of positive measure, and let A_1, ..., A_n be any finite family of infinite sets of reals. Then F contains a measurable subset E of positive measure that contains no affine copy x + tA_i (with t ≠ 0) of any of the A_i.

So the sets that avoid a pattern are not just somewhere on the line. One of them can be placed inside any given set of positive measure, and a single such set can avoid finitely many patterns at once.

## How it follows from the hypothesis
1. **Translation lemma (Fubini).** Let E and F be measurable sets of nonzero measure. Put S = {(x, y) : y ∈ F, y + x ∈ E} in ℝ². Taking slices in x first gives λ²(S) = ∫ λ(F ∩ (E − x)) dx. Taking slices in y, the slice at y is the translate E − y when y ∈ F and is empty otherwise. So λ²(S) = ∫ 1_F(y) λ(E) dy = λ(E)λ(F), which is nonzero. Hence some translate E − x meets F in a set of positive measure.
2. **Translating and shrinking keep avoidance.** Suppose E′ contains no affine copy of A. Then no subset of the translate E′ − x contains one either: if x′ + tA lay inside such a subset, then (x′ + x) + tA would lie inside E′.
3. **Refinement lemma.** Fix an infinite set A and a measurable set F of positive measure. The hypothesis gives a null-measurable set E′ of positive measure that avoids A. Replace E′ by a measurable subset E″ that equals it almost everywhere, so E″ has the same measure. Step 1 gives an x with λ(F ∩ (E″ − x)) > 0. By step 2, E = F ∩ (E″ − x) still avoids A, and E ⊆ F.
4. **Induction over the finite family.** Start with E = F. To handle each new set A, apply step 3 inside the current E. A subset keeps every avoidance property already gained, so the new E avoids every pattern handled so far.
5. **Converse.** Take F = ℝ and the one-element family {A}. This gives back the hypothesis exactly, so the Result is equivalent to it.

## Why the hypothesis is needed
Take n = 1 and F = ℝ. The Result then says that every infinite set A is avoided by some set of positive measure. That is the open Erdős similarity problem. The converse proved below shows the Result is equivalent to the hypothesis, so proving the Result outright would settle the conjecture.

```lean
/-- Inside every measurable set of positive measure, any finite family of infinite sets of reals
can be avoided simultaneously by a single measurable subset of positive measure. -/
def Result : Prop :=
  ∀ F : Set ℝ, MeasurableSet F → 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) F →
    ∀ S : Finset (Set ℝ), (∀ A ∈ S, A.Infinite) →
      ∃ E ⊆ F, MeasurableSet E ∧ 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
        ∀ A ∈ S, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English statement matches the Lean `Result` exactly: F is measurable with λ(F) > 0, the family A₁…Aₙ is finite and each Aᵢ is infinite, and there is a measurable E ⊆ F with λ(E) > 0 that contains no copy x + tAᵢ with t ≠ 0. The English adds nothing and leaves nothing out.
- **From wild: no.** The Result is the hypothesis restated. Taking F = ℝ and a one-element family gives back the hypothesis, and the claim's own step 5 admits the two are equivalent. The rest of the proof is routine: a Fubini/convolution argument to translate a set into F, the fact that subsets and translates still avoid the pattern, and induction over a finite family. None of that uses the deep content of the conjecture. The step from "one positive-measure set avoids A" to "a set avoiding A sits inside every positive-measure set" is standard (the usual Lebesgue-density / translation argument), and repeating it finitely many times adds nothing new. This only shows the conjecture is robust under localization and finite intersections. That is a formal corollary that holds for any single non-universal set A, not a consequence that depends on the conjecture being true.
- **Novelty.** I ran one search and found no source that states the "finitely many patterns inside any F" form word for word. It is folklore-level, close to the equivalent forms recorded in the literature: Chlebík notes the avoiding set can be taken closed, and the survey shows that for bounded sets, testing against positive-measure sets is the same as testing against sets whose complement has finite measure. Kolountzakis proved a stronger result for countable families in a related setting. So the statement is not found verbatim, but it has no research value.
- **Verdict:** not worth keeping. It is an equivalent restatement with trivial packaging.

Sources:
- [Fifty years of the Erdős similarity conjecture (arXiv 2412.11062)](https://arxiv.org/pdf/2412.11062)
- [Fifty years… (ar5iv)](https://ar5iv.labs.arxiv.org/html/2412.11062)
- [Chlebík, On the Erdős similarity problem (arXiv 1512.05607)](https://arxiv.org/pdf/1512.05607)
- [Erdős Similarity Conjecture for two-fold sumsets with a geometric summand (arXiv 2607.03584)](https://arxiv.org/pdf/2607.03584)
- [Geometric case, exposition of the OpenAI proof (arXiv 2611.02454)](https://arxiv.org/pdf/2611.02454)
- [Erdős similarity and Rajchman measures (arXiv 2609.04456)](https://arxiv.org/pdf/2609.04456)
- [Erdős similarity problem via bi-Lipschitz embedding (arXiv 2312.01319)](https://arxiv.org/pdf/2312.01319)
