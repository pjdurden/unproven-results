# One positive-measure set can avoid finitely many infinite patterns at once

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [057-one-positive-measure-set-can-avoid-finitely-many-infinite-pa-try1.lean](057-one-positive-measure-set-can-avoid-finitely-many-infinite-pa-try1.lean)

## Result
Take any finite list A₁, …, Aₙ of infinite sets of reals. There is a single Lebesgue measurable set E ⊆ ℝ of positive measure such that, for every i, E contains no affine copy x + t·Aᵢ with t ≠ 0. The conjecture as stated gives one avoiding set for each pattern. This result says one set works for all the patterns in the list together.

## How it follows from the hypothesis
1. (`copy_translate`) Suppose x + tA lies inside the shifted set {z : c + z ∈ F}. Then (c + x) + tA lies inside F. So shifting a set that avoids every copy of A gives a set that still avoids every copy of A.
2. (`density_pt`) Let F have positive measure. Mathlib's Besicovitch density theorem says the density ratio of F tends to 1 almost everywhere for the measure restricted to F. That restricted measure is nonzero, so its almost-everywhere filter is nontrivial and some point p has density 1. For all small enough r > 0, this gives vol(F ∩ [p − r, p + r]) > r, which is half the length of the interval.
3. (`pair_inter`) Take two measurable sets F and G of positive measure. Pick density points p and q and one radius r that works for both. Move each set's piece near its density point onto [−r, r], giving S and T. Shifting keeps measure, so vol S > r and vol T > r. Both lie inside [−r, r], which has length 2r. If S ∩ T were null, then vol(S ∪ T) = vol S + vol T > 2r, which is impossible. So S ∩ T has positive measure, and it sits inside a translate of F and inside a translate of G.
4. (`main`) Induct on the list. The empty list uses E = ℝ. For A :: L, the induction hypothesis gives a measurable set E₁ that avoids every set in L. The Hypothesis gives a null-measurable set E₀ of positive measure that avoids A. Shrink E₀ to a measurable subset F with the same measure. Apply step 3 to F and E₁. By step 1, the resulting set avoids A and every set in L.
5. (`reverse`) Applying the Result to the one-element list [A] gives the Hypothesis back, so the two are equivalent.

## Why the hypothesis is needed
For a one-element list, the Result is exactly the Erdős similarity conjecture, which is open. Without the hypothesis, there is no avoiding set for some patterns (for example A = {2⁻ⁿ}), even before trying to combine several. What the Lean proof adds is the measure-theoretic step: density points and an argument that the shifted pieces must overlap. That step lets single avoiding sets be combined into one.

```lean
def Result : Prop :=
  ∀ L : List (Set ℝ), (∀ A ∈ L, A.Infinite) →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
      ∀ A ∈ L, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND (but folklore-level)
NOTES:
- **Match.** The "Result" section of the English text says what the Lean statement says: a finite list of infinite sets, one measurable set E of positive measure, and no copy x + tAᵢ with t ≠ 0 inside E for any i. The "Why the hypothesis is needed" section has a false claim: "there is no avoiding set for some patterns (for example A = {2⁻ⁿ})". That case is open, not known to fail. Since the claim is still faithful, this goes in the notes rather than changing the MATCH verdict.
- **From wild.** The Result is logically equivalent to the Hypothesis. Step 5 of the proof shows this: the list [A] gives the Hypothesis back. The only work in the forward direction is a routine Steinhaus/Lebesgue-density step: two sets of positive measure have translates whose intersection has positive measure. Avoiding an affine copy of A is preserved under translation and under passing to subsets, so the property carries over. This is a textbook argument. It adds no mathematical content on top of the open conjecture. Restated, it says the class of non-universal sets is closed under finite "joint non-universality", which anyone working on the problem would see at once. The open conjecture carries all the weight, and the Result is a near-restatement of it. Under the rules, that means NO.
- **Novelty.** My search ("Erdős similarity problem finitely many sets simultaneously non-universal intersection translates positive measure") found no paper that states the finite-family version explicitly. The related papers that came up are the 50-year survey ([arXiv 2412.11062](https://arxiv.org/pdf/2412.11062)), [arXiv 1512.05607](https://arxiv.org/pdf/1512.05607), [arXiv 2607.03584](https://arxiv.org/pdf/2607.03584), [arXiv 2611.02454](https://arxiv.org/pdf/2611.02454) (an exposition of the OpenAI proof of the geometric case), [arXiv 2311.06727](https://arxiv.org/pdf/2311.06727), [arXiv 2312.01319](https://arxiv.org/pdf/2312.01319) and [arXiv 2209.10823](https://arxiv.org/pdf/2209.10823). The density-point/intersection trick is the same standard observation these papers use to show that finite sets are universal. So the result is folklore in substance, even though I found no explicit reference.
- **Verdict.** Not worth keeping: it is an equivalent reformulation of the hypothesis, reached by a standard measure-theory step.
