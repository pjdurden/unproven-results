# Every infinite set of reals is avoided by a compact subset of [0,1] of positive measure

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [057-every-infinite-set-of-reals-is-avoided-by-a-compact-subset-o-try1.lean](057-every-infinite-set-of-reals-is-avoided-by-a-compact-subset-o-try1.lean)

## Result
For every infinite set A ⊆ ℝ there is a compact set K ⊆ [0,1] of positive Lebesgue measure that contains no affine copy x + tA with t ≠ 0. Put another way, for every x and every t ≠ 0, some point x + ta with a ∈ A lies outside K.

## How it follows from the hypothesis
1. Apply the hypothesis to A. This gives a null-measurable set E with vol(E) > 0 that contains no affine copy of A.
2. Choose a measurable set E' ⊆ E with E' = E almost everywhere. Then vol(E') = vol(E) > 0. E' still contains no affine copy of A, because any copy inside E' would also be inside E.
3. Every real y lies in [⌊y⌋, ⌊y⌋+1), so the countably many pieces E' ∩ [n, n+1) with n ∈ ℤ cover E'. If every piece had measure zero, E' would be null. So some piece F = E' ∩ [n, n+1) has positive measure, and that measure is finite.
4. Lebesgue measure is inner regular on sets of finite measure. So there is a compact K₀ ⊆ F with vol(K₀) > 0.
5. Translate: let K = K₀ − n, the preimage of K₀ under y ↦ y + n. K is compact because translation is a homeomorphism. vol(K) = vol(K₀) > 0 because Lebesgue measure is translation invariant. K ⊆ [0,1) ⊆ [0,1] because K₀ ⊆ [n, n+1).
6. Avoidance: suppose x + tA ⊆ K. Then (x+n) + tA ⊆ K₀ ⊆ E' ⊆ E. This contradicts step 1 at the point x+n with the same t.

The converse also holds, because a compact set is measurable. So the Result is equivalent to the hypothesis.

## Why the hypothesis is needed
The Result covers every infinite A, including the sequence 2⁻ⁿ, where the problem is still open. The theorem `reverse` below derives the hypothesis back from the Result. So a proof of the Result without the hypothesis would settle the Erdős similarity conjecture, which is open. Steps 2 to 6 use only standard measure theory: completion, countable decomposition, inner regularity and translation invariance. Step 1, the hypothesis itself, carries all the difficulty.

```lean
/-- Every infinite set of reals is avoided, in every affine position, by some compact
subset of `[0,1]` of positive Lebesgue measure. -/
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite →
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Set.Icc (0:ℝ) 1 ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) K ∧
      ∀ x t : ℝ, t ≠ 0 → ∃ a ∈ A, x + t * a ∉ K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text and the Lean Result say the same thing. Both say: for every infinite A ⊆ ℝ there is a compact K ⊆ [0,1] with vol(K) > 0, and for every x and every t ≠ 0 some point x + ta (a ∈ A) lies outside K. "Contains no affine copy" is just the negation of x + tA ⊆ K. The English does not claim more than the Lean.
- **FROM_WILD: NO.** The Result restates the hypothesis. The write-up itself proves the converse (`reverse`) and says the two are equivalent. Going from a null-measurable witness to a compact witness inside [0,1] uses only standard measure theory: pick a measurable version of E, cut ℝ into unit intervals, use inner regularity, then translate. The hypothesis is used whole and passed straight through. Nothing new about Erdős-type sets comes out of it. It is the conjecture with a tidier choice of witness set. Being "conditional on the hypothesis" is circular here: the Result is exactly as hard as the conjecture because it is the conjecture.
- **NOVELTY: KNOWN.** The literature already treats this reduction as routine:
  - A 2015 paper notes that the witness set can be taken to be "measurable (or, equivalently, closed)", and that its complement can be an open set of arbitrarily small measure (arXiv 1512.05607).
  - MathWorld gives the conjecture in the same "some measurable set of positive measure contains no copy x + sA" form.
  - The 50-year survey (arXiv 2412.11062) and recent geometric-case papers (arXiv 2611.02454, the exposition of the OpenAI proof, plus the Jiang–Xi results) state their theorems directly as "a compact E ⊆ [0,1] of positive measure containing no x + sA". That is exactly the Result's wording.
  - The survey also notes that unbounded sets are never measure-universal, and that the whole problem reduces to decreasing null sequences. Both are stronger standard reductions than this one.
- **Verdict: not worth keeping.** It is a known, equivalent restatement of the open conjecture, written in the standard compact-witness form.

Sources:
- [MathWorld: Erdős Similarity Conjecture](https://mathworld.wolfram.com/ErdosSimilarityConjecture.html)
- [Fifty years of the Erdős similarity conjecture (arXiv 2412.11062)](https://arxiv.org/html/2412.11062v2)
- [arXiv 1512.05607](https://arxiv.org/pdf/1512.05607)
- [The geometric case of the Erdős Similarity Conjecture: a human exposition of the OpenAI proof (arXiv 2611.02454)](https://arxiv.org/pdf/2611.02454)
- [On a topological Erdős similarity problem (arXiv 2207.03077)](https://arxiv.org/pdf/2207.03077)
