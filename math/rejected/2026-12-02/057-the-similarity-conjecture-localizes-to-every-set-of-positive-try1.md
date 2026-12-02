# The similarity conjecture localizes to every set of positive measure

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [057-the-similarity-conjecture-localizes-to-every-set-of-positive-try1.lean](057-the-similarity-conjecture-localizes-to-every-set-of-positive-try1.lean)

## Result
Assume the hypothesis. Take any infinite set A of reals and any measurable set S of positive Lebesgue measure. Then S contains a measurable subset K of positive measure that contains no affine copy x + tA with t ≠ 0.

The conjecture therefore gives more than one global "A-avoiding" set of positive measure. Inside every set of positive measure, however small or scattered, there is an A-avoiding subset of positive measure.

## How it follows from the hypothesis
1. Apply the hypothesis to A. This gives a null-measurable set E₀ of positive measure that contains no copy x + tA. Replace E₀ by a measurable subset E that equals it almost everywhere. E has the same positive measure. Since E sits inside E₀, it also contains no copy of A.
2. Define F(x, y) = 1_S(y) · 1_E(y + x) on ℝ × ℝ. F is measurable, so Tonelli's theorem lets us swap the order of integration.
3. Fix y and integrate over x. Lebesgue measure is translation invariant, so ∫ 1_E(y + x) dx = vol(E). Integrating over y then gives ∫∫ F dx dy = vol(S) · vol(E). This is nonzero.
4. Suppose that for every x the set S ∩ (E − x) = {y ∈ S : y + x ∈ E} had measure 0. Pointwise, F(x, ·) ≤ 1_{S ∩ (E − x)}, so the inner integral ∫ F(x, y) dy would be 0 for every x. The double integral would then be 0, which contradicts step 3. So some x gives vol(S ∩ (E − x)) > 0.
5. Let K = S ∩ (E − x). K is measurable and lies in S. If c + tA ⊆ K with t ≠ 0, then (c + x) + tA ⊆ E, which step 1 rules out.

## Why the hypothesis is needed
Taking S = ℝ in the Result gives back the hypothesis, and the `reverse` theorem proves this in Lean. So the Result is equivalent to the Erdős similarity conjecture, which is open, and it cannot be proved without the hypothesis. The real content is in the forward direction: averaging over translations (steps 2 to 4) turns one global avoiding set into avoiding sets inside every set of positive measure.

```lean
/-- Every measurable set of positive measure contains a measurable subset of positive measure
containing no affine copy `x + t A` (`t ≠ 0`) of a given infinite set `A`. -/
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite → ∀ S : Set ℝ, MeasurableSet S →
    0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) S →
    ∃ K : Set ℝ, K ⊆ S ∧ MeasurableSet K ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) K ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ K)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as the Lean `Result`: for every infinite A and every measurable S of positive measure, there is a measurable K ⊆ S of positive measure that contains no copy x + tA with t ≠ 0. The extra remarks ("equivalent to the conjecture", the S = ℝ reverse direction) describe the result accurately and don't overclaim.
- **From the wild part.** No. The Result is the conjecture itself, made local by a standard step, and is logically equivalent to it (taking S = ℝ gives the hypothesis back, as the authors admit). The forward direction applies the hypothesis to A once. After that, the argument is the routine translation-averaging (Fubini/Steinhaus) trick: some translate E − x meets S in positive measure, and translates keep the no-copy property. The hard part of the conjecture never comes into the proof; the hypothesis is passed through unchanged. This is a restatement in an equivalent form, not a consequence.
- **Novelty.** The fact that A-avoiding sets can be taken inside any set of positive measure is folklore in this area. Standard formulations treat "some set of positive measure avoids A" and "sets avoiding A exist inside any interval or positive-measure set" as interchangeable, because translation and density arguments make them so. Chlebík's paper and the 2024 survey state related equivalences (for bounded sets, being universal for positive-measure sets versus finding one positive-measure set with no similar copy). I found no paper that states this exact localization as a theorem, but it is too routine to count as new.
- **Verdict.** Not worth keeping. It is an equivalent reformulation reached by a textbook Fubini argument and does not use what is unusual about the hypothesis.
- **Searches.** One query: "Erdős similarity conjecture equivalent formulation every set of positive measure contains subset avoiding affine copy".

Sources:
- [Fifty years of the Erdős similarity conjecture (arXiv 2412.11062)](https://ar5iv.labs.arxiv.org/html/2412.11062)
- [On the Erdős similarity problem (arXiv 1512.05607)](https://arxiv.org/pdf/1512.05607)
- [MathWorld: Erdős Similarity Conjecture](https://mathworld.wolfram.com/ErdosSimilarityConjecture.html)
- [Erdős similarity problem via bi-Lipschitz embedding (arXiv 2312.01319)](https://arxiv.org/pdf/2312.01319)
- [A resolution of the Erdős similarity problem in the large (arXiv 2611.14056)](https://arxiv.org/pdf/2611.14056)
- [The Erdős similarity problem for polynomials and analytic maps (arXiv 2611.19824)](https://arxiv.org/pdf/2611.19824)
