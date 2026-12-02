# One set of nearly full measure in [0,1] avoids affine copies of countably many infinite sets

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [057-one-set-of-nearly-full-measure-in-0-1-avoids-affine-copies-o-try2.lean](057-one-set-of-nearly-full-measure-in-0-1-avoids-affine-copies-o-try2.lean)

## Result
Take any countable family A₀, A₁, A₂, … of infinite sets of reals and any ε > 0. Then there is one measurable set E ⊆ [0,1] whose complement in [0,1] has measure less than ε, so E has measure more than 1 − ε. For every k, E contains no affine copy x + t·A_k with t ≠ 0.

The hypothesis only gives a set of some positive measure for one pattern at a time, and that measure may be very small. The Result gives one set of nearly full measure that avoids countably many patterns at the same time.

## How it follows from the hypothesis
1. **Getting a measurable set.** For an infinite set A, the hypothesis gives a null-measurable set E of positive measure with no copy of A. Choose a measurable S ⊆ E that equals E almost everywhere. S has the same positive measure. It has no copy of A because it is a subset of E.
2. **A density point.** By the Lebesgue density theorem (the Besicovitch form in Mathlib), almost every x satisfies vol(S ∩ B(x,r)) / vol(B(x,r)) → 1_S(x) as r → 0⁺. Almost every point of S is in S, and S has positive measure. So there is a point x ∈ S where this ratio tends to 1, and some r > 0 where the ratio is above 1 − δ.
3. **Complement estimate.** The ball B = B(x,r) splits into B ∩ S and B \ S. The two ratios therefore add up to 1, which gives vol(B \ S)/vol(B) < δ.
4. **Rescaling the ball onto [0,1].** Let ψ(u) = x − r + 2r·u and F = [0,1] ∩ ψ⁻¹(S). Every point of [0,1] \ F is mapped by ψ into B \ S. Pulling back along ψ divides measure by 2r = vol(B), so vol([0,1] \ F) < δ.
5. **Affine maps keep avoidance.** Suppose F contained a copy v + s·A with s ≠ 0. Applying ψ would put (x − r + 2rv) + (2rs)·A inside S, which step 1 rules out. So for each infinite A and each δ > 0 there is a measurable F ⊆ [0,1] with no copy of A and vol([0,1] \ F) < δ.
6. **Countable intersection.** Choose positive numbers ε_k whose sum is less than ε. For each A_k take F_k from step 5 with δ = ε_k, and let E be the intersection of all the F_k. E is measurable and lies in [0,1]. The measure of [0,1] \ E is at most the sum of the measures of the sets [0,1] \ F_k, and that sum is less than ε. Since E ⊆ F_k for every k, E contains no copy of any A_k.

## Why the hypothesis is needed
Set every A_k equal to one set A and take ε = 1. The Result then gives a set of positive measure with no affine copy of A, which is the Erdős similarity conjecture for A. The `reverse` theorem below proves this. So the Result cannot be proved without settling the open conjecture.

The step from "some set of positive measure" to "one set of nearly full measure that avoids countably many patterns" uses two facts: rescaling keeps an affine copy affine, and the density theorem. Neither fact can produce an avoiding set on its own. Only the hypothesis does that.

```lean
/-- A single measurable set of nearly full measure in `[0,1]` avoids affine copies
`x + t A_k` (`t ≠ 0`) of every member of a countable family of infinite sets. -/
def Result : Prop :=
  ∀ A : ℕ → Set ℝ, (∀ k, (A k).Infinite) → ∀ ε : ENNReal, 0 < ε →
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (0:ℝ) 1 ∧
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc (0:ℝ) 1 \ E) < ε ∧
      ∀ k, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t (A k) ⊆ E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English text says what `Result` says: a countable family of infinite sets, any ε > 0, and one measurable E ⊆ [0,1] with vol([0,1] \ E) < ε that contains no copy x + t·A_k with t ≠ 0, for every k. It claims nothing extra. The phrase "measure more than 1 − ε" follows directly from the complement bound.
- **FROM_WILD.** The Result is the conjecture itself with a routine upgrade, not something new that follows from it. The write-up's own `reverse` theorem shows Result ⇒ Hypothesis: set every A_k = A and ε = 1. The forward direction uses only standard tools:
  - The null-measurable set is swapped for a measurable one.
  - A Lebesgue density point plus rescaling gives a set of nearly full measure in [0,1]. Affine maps send affine copies to affine copies.
  - A countable intersection with ε_k summing to less than ε handles the whole family.

  So Result ⟺ Hypothesis by textbook arguments. The hypothesis is used in full, but nothing beyond it is gained. Researchers in this area treat "positive measure" and "measure close to 1 in an interval" as the same thing. Under the rule that a restatement counts as NO, this is NO.
- **NOVELTY.** I found no source that states this exact countable-family, measure-near-1 version as a theorem. The closest are:
  - Kolountzakis, Thm 1.6 in the survey: for every infinite A there is E₁ ⊂ [0,1] of measure arbitrarily close to 1 that avoids copies x + yA for almost every dilation y.
  - Gao–Mooroogen–Yip, Lemma 6.2: p-large sets that avoid a countable set of dilations.
  - Burgin–Goldberg–Keleti–MacMahon–Wang, Lemma 7.3: upgrading p-large avoiding sets to F with m(F ∩ [k, k+1]) → 1.

  These show the density-plus-intersection argument is standard in the area, even if this exact statement isn't written down. Searches: one web search on the equivalent formulation with countable unions and near-full measure, and a read of the Jung–Lai–Mooroogen survey. Not worth keeping: it is an equivalent restatement of the open conjecture proved by standard methods.

Sources:
- [Fifty years of the Erdős similarity conjecture (arXiv 2412.11062)](https://arxiv.org/pdf/2412.11062)
- [ar5iv HTML of the survey](https://ar5iv.labs.arxiv.org/html/2412.11062)
- [On the Erdős similarity problem (arXiv 1512.05607)](https://arxiv.org/pdf/1512.05607)
- [Erdős similarity problem via bi-Lipschitz embedding (arXiv 2312.01319)](https://arxiv.org/pdf/2312.01319)
- [MathWorld: Erdős Similarity Conjecture](https://mathworld.wolfram.com/ErdosSimilarityConjecture.html)
