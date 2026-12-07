# Erdős similarity implies a collinear version in every dimension

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [057-erd-s-similarity-implies-a-collinear-version-in-every-dimens-try2.lean](057-erd-s-similarity-implies-a-collinear-version-in-every-dimens-try2.lean)

## Result
Fix a dimension n and an infinite set A of reals. Then there is a Lebesgue measurable set E in ℝⁿ with positive volume that contains no copy of A placed along a line. In other words, for every base point p and every nonzero direction vector v, the set {p + a·v : a ∈ A} is not contained in E. Copies may point in any direction, have any scale and sit at any position, so this covers every similarity of ℝⁿ and more. The result holds for every n at once. For n = 0 it is vacuous.

## How it follows from the hypothesis
1. Apply the Hypothesis to A. This gives a null-measurable set E₀ ⊆ ℝ with positive measure and no affine copy x + tA (t ≠ 0) inside it.
2. Shrink E₀ to a measurable set F ⊆ E₀ that agrees with it almost everywhere. F has the same positive measure. Since F ⊆ E₀, F contains no affine copy of A either.
3. Let E = Fⁿ, the product of F with itself in every coordinate. It is measurable, and its volume is the product of n copies of vol(F). Each factor is a nonzero extended real, so the product is positive.
4. Take p and a direction v ≠ 0, and suppose p + a·v ∈ E for every a ∈ A. Some coordinate v_i is nonzero. Reading off coordinate i gives p_i + v_i·a ∈ F for all a ∈ A. So the affine copy p_i + v_i·A, with v_i ≠ 0, lies inside F. This contradicts step 2.

## Why the hypothesis is needed
For n = 1 the Result says that every infinite A has a set of positive measure that avoids all affine copies of A. That is exactly the Erdős similarity conjecture, which is open. So a proof of the Result that does not use the Hypothesis would settle the conjecture. For example, it is not known whether such an avoiding set exists for A = {2⁻ᵏ}. The Hypothesis supplies the avoiding set in one dimension. The product construction and the projection to one coordinate then turn it into a set that avoids all collinear copies, in every direction and every dimension.

```lean
/-- In every dimension `n`, for every infinite `A ⊆ ℝ` there is a measurable set of positive
volume in `ℝⁿ` containing no collinear copy `{p + a • v : a ∈ A}` with `v ≠ 0`. -/
def Result : Prop :=
  ∀ n : ℕ, ∀ A : Set ℝ, A.Infinite →
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) E ∧
      ∀ p v : Fin n → ℝ, v ≠ 0 → ¬ (∀ a ∈ A, p + a • v ∈ E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches the Lean `Result`. It covers every n, an infinite A ⊆ ℝ, a measurable E ⊆ ℝⁿ with positive volume, and no copy {p + a·v : a ∈ A} with v ≠ 0. The n = 0 remark is right: the volume of the single point is 1 and no v ≠ 0 exists. "Covers every similarity" is accurate because any similarity of ℝⁿ sends a collinear copy of A to another collinear copy.
- **FROM_WILD: NO.** This result is a restatement of the hypothesis with a trivial wrapper. For n = 1, `Result` is the Hypothesis itself; the only change is upgrading a null-measurable set to a measurable one, which is routine. For n > 1 it adds one step: take the product set Fⁿ and project onto a coordinate where vᵢ ≠ 0. That is a textbook move with no new content. The write-up admits this when it says the n = 1 case "is exactly the Erdős similarity conjecture." All of the result's strength comes from the hypothesis, used as a black box. It is a special case or repackaging, not a consequence.
- **NOVELTY: KNOWN.** The connection between the ℝ^d and 1D versions is in the literature. Li, Wang and Xu (arXiv:2512.02146) state a d-dimensional form for infinite A ⊆ ℝ^d and show it implies the 1D conjecture by slicing. The direction proved here (1D implies collinear copies in ℝⁿ, via products) is the easy converse for collinear A. No source states it explicitly, but it is folklore-level. The survey "Fifty years of the Erdős similarity conjecture" also covers the higher-dimensional setting.
- **Verdict:** Not worth keeping.

Sources:
- [On the Eigen-Falconer theorem in ℝ^d (arXiv:2512.02146)](https://arxiv.org/pdf/2512.02146)
- [Fifty years of the Erdős similarity conjecture (arXiv:2412.11062)](https://export.arxiv.org/pdf/2412.11062)
- [ar5iv version of the survey](https://ar5iv.labs.arxiv.org/html/2412.11062)
