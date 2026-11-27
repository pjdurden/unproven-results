# A worst packer exists and is strictly convex and invariant under every rotation

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [049-a-worst-packer-exists-and-is-strictly-convex-and-invariant-u-try1.lean](049-a-worst-packer-exists-and-is-strictly-convex-and-invariant-u-try1.lean)

## Result
Some convex body K in three-space packs worst of all: no convex body L has a smaller maximal packing density than K. K can also be chosen strictly convex and fixed by every linear isometry of ℝ³, so every rotation and every reflection maps K onto itself.

## How it follows from the hypothesis
1. The closed unit ball B is convex (`convex_closedBall`). It is compact because Euclidean space is proper. Its interior contains the open unit ball, so the interior contains 0 and is nonempty. So B is a convex body.
2. B is strictly convex, because Euclidean space is a strictly convex normed space.
3. Every linear isometry A keeps norms the same, so it maps B into B. Since A⁻¹ is also a linear isometry, every point of B is the image of a point of B. So A '' B = B.
4. Apply the hypothesis to any convex body L. It gives packingDensity B ≤ packingDensity L, so B is a minimizer.
5. Steps 1 to 4 give a convex body with all the stated properties, which proves the existence claim.

## Why the hypothesis is needed
It is not known whether any convex body minimizes packing density at all. The usual compactness argument does not work here. Packing by congruent copies is not invariant under affine maps, so the family of convex bodies taken up to similarity is not compact: bodies can become long and thin. Also, no lower semicontinuity of `packingDensity` in the Hausdorff metric is available for this definition. So even the bare existence of a minimizer is open without Ulam's claim, and so is the existence of a strictly convex, fully symmetric minimizer. Under the hypothesis the ball itself is such a minimizer, and that is what the proof uses.

```lean
/-- `K` is a worst packer: a convex body whose maximal packing density is no
larger than that of any other convex body. -/
def IsWorstPacker (K : Set E3) : Prop :=
  IsConvexBody K ∧ ∀ L : Set E3, IsConvexBody L → packingDensity K ≤ packingDensity L

/-- There is a worst packer among convex bodies in ℝ³ that is strictly convex
and is mapped onto itself by every linear isometry of ℝ³. -/
def Result : Prop :=
  ∃ K : Set E3, IsWorstPacker K ∧ StrictConvex ℝ K ∧
    ∀ A : E3 ≃ₗᵢ[ℝ] E3, A '' K = K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH: yes.** The English body matches `Result`. It claims there is a convex body K with three properties: packingDensity K ≤ packingDensity L for every convex body L, K is `StrictConvex`, and `A '' K = K` for every linear isometry A. The body says plainly that reflections are included. The title says "invariant under every rotation", which is weaker than what `Result` states, but it is not wrong. The English claims nothing beyond what the Lean says.

**2. FROM_WILD: no.** The Result is a weakened restatement of the hypothesis, with the ball plugged in as the witness:
- The witness is the closed unit ball. That it is a convex body, strictly convex and invariant under every linear isometry is standard textbook fact.
- The only property that needs the hypothesis is that the ball is a minimizer, and that is the hypothesis word for word. `IsWorstPacker B` is just `Hypothesis` plus "B is a convex body".
- Moving from "the ball is the minimizer" to "some minimizer exists with properties the ball obviously has" throws information away. It adds no mathematics.

The argument that "existence of a minimizer is open" shows only that the Result is not known unconditionally. It does not show that the conclusion draws anything non-trivial out of the wild part. The hypothesis is used in an instantiated, near-decorative way, which is one of the listed reasons to answer NO.

**3. NOVELTY: known.** Ulam's conjecture says outright that the ball is the worst packer in ℝ³. "A worst packer exists, and it is strictly convex and fully symmetric" is an immediate corollary. Any statement of the conjecture implicitly contains it, including Kallus–Nazarov's terms "absolutely worst packing body" and "relatively worst packing body". I found no separate paper that states this weakening, because there is nothing to write up.

**Verdict:** don't keep it. It is a tautological repackaging of the hypothesis.

Sources:
- [Ulam's packing conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture)
- [Kallus–Nazarov, arXiv:1212.2551](https://arxiv.org/abs/1212.2551v1)
- [n-Category Café, "A packing pessimization problem"](https://golem.ph.utexas.edu/category/2014/09/a_packing_pessimization_proble.html)
- [Packing density (Wikipedia)](https://Www.Wikipedia.org/wiki/Packing_density)
