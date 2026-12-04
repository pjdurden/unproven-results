# Every infinite set of reals, placed on any line in ℝⁿ, can be avoided by a set of positive measure

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [057-every-infinite-set-of-reals-placed-on-any-line-in-can-be-avo-try2.lean](057-every-infinite-set-of-reals-placed-on-any-line-in-can-be-avo-try2.lean)

## Result
Fix a dimension n and an infinite set A ⊆ ℝ. Then there is a Borel set F ⊆ ℝⁿ of positive Lebesgue measure that contains no collinear affine image of A. A collinear affine image is a set {p + a·v : a ∈ A} with p ∈ ℝⁿ and a direction v ≠ 0.

So F avoids every copy of A that has been translated, scaled, rotated, sheared or squashed onto any line in ℝⁿ. The direction of that line can be anything. Rotations mix the coordinates, so a single one-dimensional set does not obviously handle every direction at once.

## How it follows from the hypothesis
1. Apply the Hypothesis to A. This gives a null-measurable E ⊆ ℝ with vol(E) > 0 that contains no copy x + tA with t ≠ 0.
2. Replace E by a Borel subset T ⊆ E that is almost-everywhere equal to E. Then vol(T) = vol(E) > 0. Since T ⊆ E, T also contains no copy x + tA.
3. Let F = Tⁿ, the product of n copies of T. F is Borel, and vol(F) = vol(T)ⁿ. This is a product of nonzero factors in [0, ∞], so it is positive. For n = 0 the empty product equals 1.
4. Suppose p + a·v ∈ F for every a ∈ A, with v ≠ 0. Pick a coordinate i with vᵢ ≠ 0. For each a ∈ A, coordinate i of p + a·v is pᵢ + vᵢ·a, and it lies in T. So the one-dimensional copy pᵢ + vᵢ·A lies inside T ⊆ E, with vᵢ ≠ 0. That contradicts step 1.

## Why the hypothesis is needed
When n = 1, ℝ¹ is ℝ and the copies p + a·v are exactly the affine copies x + tA. So the Result for n = 1 is exactly the Erdos similarity conjecture, and the Result implies the Hypothesis. A proof of the Result that does not use the Hypothesis would therefore settle an open conjecture. The argument also needs the full strength of the Hypothesis. Step 4 rules out every direction v using one fixed set T. That only works because T avoids copies at every nonzero scale vᵢ and every offset pᵢ, which is exactly what the conjecture provides.

```lean
/-- The image of `A ⊆ ℝ` placed on the line through `p` with direction `v` in `ℝⁿ`. -/
def lineCopy {n : ℕ} (p v : Fin n → ℝ) (A : Set ℝ) : Set (Fin n → ℝ) :=
  (fun a : ℝ => p + a • v) '' A

/-- In every dimension `n`, every infinite set of reals is avoided, along every line and at
every nonzero scale, by some Borel set of positive Lebesgue measure. -/
def Result : Prop :=
  ∀ n : ℕ, ∀ A : Set ℝ, A.Infinite →
    ∃ F : Set (Fin n → ℝ), MeasurableSet F ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) F ∧
      ∀ p v : Fin n → ℝ, v ≠ 0 → ¬ (lineCopy p v A ⊆ F)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result` exactly. It names a Borel set F (`MeasurableSet`) with positive volume in `Fin n → ℝ` that contains no set {p + a·v : a ∈ A} with v ≠ 0. The case n = 0 is vacuous because v ≠ 0 cannot hold, and the volume of a single point is 1. It is consistent, not overstated.
- **From wild: no, because the Result is a restatement plus a trivial extension.** At n = 1, `Result` is exactly `Hypothesis` (with null-measurable strengthened to Borel, which is routine). The English admits this ("the Result for n = 1 is exactly the Erdos similarity conjecture"). The step from 1 to n is a single move: take F = Tⁿ and project onto one coordinate where vᵢ ≠ 0. Any analyst would see this right away. The hypothesis is passed through instantiated at a single coordinate, so nothing new is gained. The claim that "rotations mix coordinates, so it's not obvious" is inflated, since a product set beats every direction just by projecting to one coordinate. This is the "restatement or special case" failure.
- **Novelty: known.** Li, Wang and Xu (arXiv 2512.02146) study the Erdős similarity conjecture in ℝ^d, with general infinite sets in ℝ^d, not just collinear ones. They discuss how it relates to the 1D conjecture. The collinear case with a product set is the obvious folklore reduction and is weaker than their formulation. Searched: "Erdős similarity problem higher dimensions R^n reduction to one dimension product set collinear". I found no paper that states this exact product-set lemma, but it is too trivial to count as new.
- **Verdict:** not worth keeping.

Sources:
- [Li–Wang–Xu, On the Eigen-Falconer theorem in ℝ^d (arXiv 2512.02146)](https://arxiv.org/pdf/2512.02146)
- [Gallagher–Lai–Weber (arXiv 2207.03077)](https://pdf.arxiv.org/pdf/2207.03077)
- [arXiv 2412.11062](https://export.arxiv.org/pdf/2412.11062)
