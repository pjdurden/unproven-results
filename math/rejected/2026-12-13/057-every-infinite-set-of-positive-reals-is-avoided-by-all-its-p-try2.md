# Every infinite set of positive reals is avoided by all its power-similar copies x·A^t

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [057-every-infinite-set-of-positive-reals-is-avoided-by-all-its-p-try2.lean](057-every-infinite-set-of-positive-reals-is-avoided-by-all-its-p-try2.lean)

## Result
Let A be an infinite set of positive reals. Then there is a measurable set E of positive Lebesgue measure inside (0, ∞) with the following property. For every x > 0 and every real t ≠ 0, the "power copy" x·A^t = { x·a^t : a ∈ A } is not contained in E.

This is a multiplicative form of the conjecture. The allowed distortions are rescaling together with raising to any nonzero real power, including negative powers, which invert the set. These maps are not affine, and they are far from linear on (0, ∞). Even so, no infinite set of positive reals can be forced into every set of positive measure by them.

## How it follows from the hypothesis
1. log is injective on (0, ∞), so B = log(A) is an infinite set of reals.
2. Applying the hypothesis to B gives a null-measurable set F with vol(F) > 0 that contains no affine copy log x + t·B with t ≠ 0. Replace F by a measurable subset T ⊆ F that agrees with F almost everywhere. Then vol(T) = vol(F) > 0, and T still contains no affine copy of B, because T is a subset of F.
3. Define E = (0, ∞) ∩ log⁻¹(T). This set is measurable because log is measurable.
4. E has positive measure. Every y ∈ T satisfies exp(y) ∈ E, so T ⊆ log(E). log is differentiable on E ⊆ (0, ∞), and a differentiable map sends Lebesgue-null sets to null sets. So if vol(E) were 0, then vol(T) = 0, which is a contradiction.
5. E avoids power copies. Suppose x·a^t ∈ E for every a ∈ A. Then log(x·a^t) = log x + t·log a ∈ T ⊆ F for every a. That says the affine copy log x + t·B lies inside F, which contradicts step 2.

## Why the hypothesis is needed
The whole avoidance property comes from the set F that the hypothesis supplies for the infinite set log(A). The remaining steps (the log change of variables, the measurable version, and the Lusin-N property of differentiable maps) only move that avoiding set from the additive picture to the multiplicative one. A direct proof of the Result for all infinite A would, through the same log/exp correspondence, settle the conjecture for every infinite set log(A). No unconditional method for that is available.

```lean
/-- For every infinite set `A` of positive reals there is a measurable set `E ⊆ (0,∞)` of
positive measure containing no power-similar copy `{x * a ^ t : a ∈ A}` with `x > 0`, `t ≠ 0`. -/
def Result : Prop :=
  ∀ A : Set ℝ, A ⊆ Set.Ioi 0 → A.Infinite →
    ∃ E : Set ℝ, E ⊆ Set.Ioi 0 ∧ MeasurableSet E ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
      ∀ x t : ℝ, 0 < x → t ≠ 0 → ∃ a ∈ A, x * a ^ t ∉ E
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The "Result" section of the English matches the Lean `Result` exactly. It takes A ⊆ (0,∞) infinite and gives a measurable E ⊆ (0,∞) with vol(E) > 0. For every x > 0 and t ≠ 0, some a ∈ A has x·a^t ∉ E. The English adds nothing beyond this. One defect: the title, "Every infinite set of positive reals is avoided by all its power-similar copies", is garbled. It would mean A is avoided by its own copies. The body states the claim correctly, so I count the title as sloppy wording, not an overclaim.
- **FROM_WILD.** The Result is the hypothesis moved to the multiplicative group by the isomorphism log: ((0,∞), ·) → (ℝ, +). Under this map, x·A^t corresponds exactly to the affine copy log x + t·log A. The reverse direction also holds. Given any infinite B ⊆ ℝ, apply the Result to A = exp(B) and take log(E). This settles the Erdős similarity conjecture for B. So Result ⇔ Hypothesis, and the Result is a restatement in new coordinates, not a consequence. The submission's own "Why the hypothesis is needed" section admits this. All other steps are routine bookkeeping: a measurable version of a null-measurable set, measurability of log, and the Lusin N property of the diffeomorphism exp/log. The "far from linear" framing is cosmetic, because the maps x·a^t are exactly the affine maps conjugated by log. Nothing about them is new.
- **NOVELTY.** I found no paper that states this exact multiplicative form. It is still known in substance: invariance of the problem under bi-Lipschitz and smooth changes of coordinates is standard in the literature. The survey (arXiv 2412.11062) shows how routinely such reductions are made, for example the reduction to sequences decreasing to 0. The bi-Lipschitz embedding paper (arXiv 2312.01319) and the polynomial/analytic-copies variant (arXiv 2611.19824) both treat the problem under non-affine maps. A log change of variables is a folklore-level reformulation.
- **Verdict:** not worth keeping. It is a restatement of the hypothesis.

Search: "Erdos similarity conjecture multiplicative version x A^t power copies logarithm equivalent" (standard mode). It returned only results on the standard affine setting.

Sources:
- [Fifty years of the Erdős similarity conjecture (arXiv 2412.11062)](https://arxiv.org/pdf/2412.11062)
- [Erdős similarity problem via bi-Lipschitz embedding (arXiv 2312.01319)](https://arxiv.org/pdf/2312.01319)
- [The Erdős similarity problem for polynomials and analytic maps (arXiv 2611.19824)](https://arxiv.org/pdf/2611.19824)
- [A resolution of the Erdős similarity problem in the large (arXiv 2611.14056)](https://arxiv.org/pdf/2611.14056)
- [The geometric case of the Erdős Similarity Conjecture: OpenAI proof exposition (arXiv 2611.02454)](https://arxiv.org/pdf/2611.02454)
- [MathWorld: Erdős Similarity Conjecture](https://mathworld.wolfram.com/ErdosSimilarityConjecture.html)
