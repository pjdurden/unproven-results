# The Erdős similarity conjecture implies a planar version that holds on every line direction

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [057-the-erd-s-similarity-conjecture-implies-a-planar-version-tha-try1.lean](057-the-erd-s-similarity-conjecture-implies-a-planar-version-tha-try1.lean)

## Result
For every infinite set A of reals there is a Lebesgue null-measurable set E in the plane ℝ² with positive area that contains no collinear similar copy of A. A collinear similar copy is a set {p + a·v : a ∈ A}, where p is any point and v is any nonzero vector. So E avoids every scaled, translated and reflected copy of A placed along a line of any direction.

## How it follows from the hypothesis
1. Apply the hypothesis to A. This gives a null-measurable set E ⊆ ℝ with positive measure that contains no copy x + tA with t ≠ 0.
2. Take the planar set E × E. Planar Lebesgue measure is the product measure, so E × E is null-measurable for it.
3. Its area is vol(E)·vol(E). This is positive because both factors are nonzero.
4. Suppose the line copy {p + a·v} lies in E × E and v ≠ 0. If the first coordinate v₁ is nonzero, the first coordinates p₁ + v₁·a form the affine copy p₁ + v₁A, and it lies in E. That contradicts step 1.
5. Otherwise v₁ = 0. Then v₂ ≠ 0, because v ≠ 0. The second coordinates form p₂ + v₂A, which also lies in E. That gives the same contradiction.

## Why the hypothesis is needed
The planar statement implies the original conjecture. If a planar set of positive area avoids every horizontal copy of A, Fubini gives a horizontal slice of positive length, and that slice avoids every copy x + tA. So the Result is as strong as the Erdős similarity conjecture, which is open. In particular it is open for A = {2⁻ⁿ}. Without the hypothesis there is no positive-measure set in ℝ that avoids all copies of A, and so nothing to build on.

```lean
/-- For every infinite `A ⊆ ℝ` there is a planar set of positive area containing no
collinear similar copy `{p + a • v : a ∈ A}` of `A`, for any point `p` and nonzero `v`. -/
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite →
    ∃ E : Set (ℝ × ℝ),
      MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) E ∧
      ∀ p v : ℝ × ℝ, v ≠ 0 → ¬ ((fun a : ℝ => p + a • v) '' A ⊆ E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result. "Collinear similar copy {p + a·v : a ∈ A}, v ≠ 0" is exactly the Lean statement. The phrases "positive area" and "null-measurable for planar volume" also match it, and "reflected" is right because v may point either way. One sentence in the commentary is wrong: "Without the hypothesis there is no positive-measure set in ℝ that avoids all copies of A." What is true is that no such set is *known*, not that none exists. The sentence is outside the claimed result, so it doesn't change the match.
- **From the wild part.** No. The derivation applies the hypothesis to A and takes the product E × E, which is a one-line construction. The write-up then says the planar statement implies the 1D conjecture by Fubini. So the Result is the hypothesis restated in ℝ² along lines, provably equivalent to it. It adds nothing about the conjecture and makes no real use of what is wild about it. This is a trivial reformulation, not a consequence.
- **Novelty.** Going up a dimension is standard. arXiv 2512.02146 (Eigen-Falconer in ℝ^d) states the generalized ℝ^d similarity conjecture and notes that it implies the 1D conjecture. The collinear-copies version is weaker than the full ℝ^d affine-copies version, and the product/slicing argument that ties it back to 1D is routine. I found no paper that states this exact collinear form, but it is a folklore-level equivalence. Searched: "Erdős similarity conjecture higher dimensions equivalent product set collinear copies".
- **Verdict:** Not worth keeping. It is the hypothesis restated with E × E.

Sources:
- [On the Eigen-Falconer theorem in ℝ^d (arXiv 2512.02146)](https://arxiv.org/pdf/2512.02146)
- [On the Erdős similarity problem (arXiv 1512.05607)](https://arxiv.org/pdf/1512.05607)
- [Topological Erdős similarity conjecture (arXiv 2502.10204)](https://arxiv.org/pdf/2502.10204)
