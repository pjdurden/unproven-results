# The Erdős similarity conjecture implies that avoiding sets can be found inside any interval

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [057-the-erd-s-similarity-conjecture-implies-that-avoiding-sets-c-try1.lean](057-the-erd-s-similarity-conjecture-implies-that-avoiding-sets-c-try1.lean)

## Result
Take any infinite set A of reals and any nondegenerate interval [a, b], however short. Then [a, b] contains a Lebesgue measurable set E of positive measure that contains no affine copy x + tA with t ≠ 0. So if the conjecture holds, an avoiding set does not need room: one exists inside every interval, at every scale and position.

## How it follows from the hypothesis
1. The hypothesis gives a null-measurable set E₀ with vol(E₀) > 0 that contains no copy x + tA. Inside E₀ there is a Borel set E that agrees with E₀ almost everywhere. So vol(E) = vol(E₀) > 0. Every copy that fits in E would also fit in E₀, so E also contains no copy.
2. The unit intervals [n, n+1], for n ∈ ℤ, cover ℝ (take n = ⌊x⌋). By countable subadditivity, some piece G = E ∩ [n, n+1] has positive measure. G is a subset of E, so it contains no copy.
3. Let s = b − a > 0 and c = a − s·n. Define F = {z : s⁻¹(z − c) ∈ G}, which is the image of G under y ↦ c + s·y. F is measurable because it is the preimage of a Borel set under a continuous map.
4. Lebesgue measure is unchanged by translation and is scaled by |s| under y ↦ s·y. So vol(F) = |s|·vol(G) > 0.
5. Suppose z ∈ F and y = s⁻¹(z − c). Then y ∈ [n, n+1], and z = c + s·y lies between c + s·n = a and c + s·n + s = b. So F ⊆ [a, b].
6. Suppose x + tA ⊆ F with t ≠ 0. For each α ∈ A, s⁻¹(x + tα − c) = s⁻¹(x − c) + (s⁻¹t)α. That puts the copy s⁻¹(x − c) + (s⁻¹t)A inside G ⊆ E, and s⁻¹t ≠ 0. This contradicts step 2.

## Why the hypothesis is needed
Setting [a, b] = [0, 1] in the Result gives back the Erdős similarity conjecture exactly. The `reverse` theorem below proves this. So the Result is equivalent to the open conjecture and cannot be proved without it. For example, it would settle the open case A = {2⁻ⁿ}. The argument only shows that the conjecture forces avoiding sets to appear inside every interval, by combining affine invariance of the avoidance property with countable additivity and how Lebesgue measure scales.

```lean
/-- Localized Erdos similarity: inside every nondegenerate interval there is a measurable set
of positive measure containing no affine copy of a given infinite set. -/
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite → ∀ a b : ℝ, a < b →
    ∃ E ⊆ Set.Icc a b,
      MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English text says what Result says, no more. The claim "inside every interval [a,b], a measurable E ⊆ [a,b] with vol(E) > 0 and no copy x + tA, t ≠ 0" matches the Lean statement. The added remark that the Result is equivalent to the conjecture is backed by the `reverse` direction.

The Result is a restatement of the hypothesis, not a consequence of its wild part. Two facts make it so:
- Avoiding affine copies of A is unchanged by affine maps.
- Lebesgue measure is countably additive and scales predictably under y ↦ c + s·y.

Together these turn "some avoiding set of positive measure exists" into "one exists inside every interval". This is a routine normalization. The writeup admits the Result is equivalent to the hypothesis, since the case [a,b] = [0,1] gives back the conjecture exactly. So the hypothesis is not used to prove anything new: it is the conjecture restated in a localized form. That is a NO under the restatement criterion.

The localized form is already standard. The literature routinely states the conjecture with the avoiding set inside [0,1]:
- The 50-year survey states it as "E ⊂ [0,1], |E| > 0, avoiding nontrivial affine copies of A".
- Chlebík's paper treats equivalent reformulations: measurable or closed sets, bounded versions, and rescaling around density points.

Kolountzakis's theorem and Yip's "in the large" result also use localized versions. Searched: "Erdős similarity problem equivalent formulation measurable subset of [0,1] … affine copy … scaling". Not worth keeping.

Sources:
- [Fifty years of the Erdős similarity conjecture (arXiv 2412.11062)](https://arxiv.org/html/2412.11062v2)
- [Chlebík, On the Erdős similarity problem (arXiv 1512.05607)](https://arxiv.org/pdf/1512.05607)
- [A resolution of the Erdős similarity problem in the large (arXiv 2611.14056)](https://arxiv.org/pdf/2611.14056)
- [Erdős similarity problem via bi-Lipschitz embedding (arXiv 2312.01319)](https://arxiv.org/pdf/2312.01319)
- [Sets of full measure avoiding Cantor sets (arXiv 2209.10823)](https://arxiv.org/pdf/2209.10823)
