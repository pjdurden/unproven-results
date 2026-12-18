# The Erdős similarity conjecture implies its planar version for axis-parallel affine copies

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [057-the-erd-s-similarity-conjecture-implies-its-planar-version-f-try2.lean](057-the-erd-s-similarity-conjecture-implies-its-planar-version-f-try2.lean)

## Result
Take any infinite set A in the plane. Then some Borel set E ⊆ ℝ² has positive Lebesgue measure and contains no image of A under any map (a₁, a₂) ↦ (x₁ + s·a₁, x₂ + t·a₂) with s ≠ 0 and t ≠ 0. These maps are translations combined with independent nonzero stretches or reflections along the two axes. They include all homothetic copies x + tA.

## How it follows from the hypothesis
1. (`proj_infinite`) A sits inside the product of its two coordinate projections, π₁A × π₂A. If both projections were finite, A would be finite. So at least one of them is an infinite set of reals.
2. (`measurable_core`) Apply the hypothesis to that infinite projection, say π₁A. This gives a null-measurable set E ⊆ ℝ of positive measure that contains no copy x + s·π₁A with s ≠ 0. Shrink E to a Borel subset F with the same measure. F still avoids every such copy.
3. (`vol_prod`, `icc_ne`, `mul_ne`) Set E₂ = F × [0,1], or [0,1] × F when the second projection is the infinite one. E₂ is Borel, and the product formula for planar Lebesgue measure gives vol(E₂) = vol(F)·1 > 0.
4. (avoidance in `main`) Suppose some map (a₁, a₂) ↦ (x₁ + s·a₁, x₂ + t·a₂) with s, t ≠ 0 sent A into E₂. Taking the relevant coordinate would place x₁ + s·π₁A inside F, which contradicts step 2. The other case uses the second coordinate and t.

## Why the hypothesis is needed
Result in turn implies the hypothesis. Given an infinite set A₀ ⊆ ℝ, put A = A₀ × {0} in Result. By Fubini, some horizontal slice of the resulting planar set has positive linear measure. Any affine copy x + s·A₀ inside that slice would lift to an axis-parallel copy of A inside the planar set. So proving Result outright would settle the open Erdős similarity conjecture. Proving it requires the full conjecture for arbitrary infinite sets, because the projection that turns out to be infinite can be any infinite subset of ℝ.

```lean
/-- The image of a planar set `A` under the axis-parallel affine map
`(a₁, a₂) ↦ (x₁ + s a₁, x₂ + t a₂)`. -/
def axisAffineCopy (x₁ x₂ s t : ℝ) (A : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (x₁ + s * p.1, x₂ + t * p.2)) '' A

/-- Planar Erdős similarity statement for axis-parallel affine copies: every infinite planar
set is avoided by some Borel set of positive area. -/
def Result : Prop :=
  ∀ A : Set (ℝ × ℝ), A.Infinite →
    ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) E ∧
      ∀ x₁ x₂ s t : ℝ, s ≠ 0 → t ≠ 0 → ¬ (axisAffineCopy x₁ x₂ s t A ⊆ E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English text says what Result says: a Borel set E ⊆ ℝ² of positive measure that contains no image of A under any map (a₁,a₂) ↦ (x₁+s·a₁, x₂+t·a₂) with s,t ≠ 0. The extra remark that these maps include the homothetic copies (the case s = t) is correct and does not widen the claim.
- **Why FROM_WILD is NO.** The hypothesis is used in a trivial way:
  - One coordinate projection of A is infinite. Apply the hypothesis to it, shrink the result to a Borel set F, and take F × [0,1].
  - Every step outside the hypothesis is routine measure theory: projections, a Borel subset of a null-measurable set, and product measure.
  - The write-up itself shows that Result implies Hypothesis (embed A₀ as A₀ × {0} and slice with Fubini). So Result is just the 1-D conjecture restated in ℝ². It adds nothing beyond the conjecture itself, and nothing it proves needs the "wild" content in a new way.
- **Why NOVELTY is KNOWN.** Lifting between ℝ and ℝ^d by slicing and products is standard folklore. Li–Wang–Xu (arXiv 2512.02146) state the d-dimensional affine-copy conjecture and note that it is linked to the 1-D conjecture by exactly this kind of slicing. The survey by Jung–Lai–Mooroogen covers higher-dimensional variants. I found no paper that states this exact axis-parallel version, but it is a direct corollary of known reductions.
- **Verdict:** not worth keeping. It is a restatement of the conjecture with a cosmetic product construction.

Searches: "Erdős similarity conjecture higher dimensions implies product sets axis-parallel affine copies"

Sources:
- [On the Eigen-Falconer theorem in ℝ^d (Li–Wang–Xu)](https://arxiv.org/abs/2512.02146)
- [Fifty years of the Erdős similarity conjecture](https://arxiv.org/pdf/2412.11062)
- [Large sets containing no copies of a given infinite sequence](https://arxiv.org/pdf/2208.02637)
- [A resolution of the Erdős similarity problem in the large](https://arxiv.org/pdf/2611.14056)
