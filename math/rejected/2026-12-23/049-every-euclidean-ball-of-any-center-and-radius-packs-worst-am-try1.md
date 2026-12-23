# Every Euclidean ball, of any center and radius, packs worst among convex bodies, so a worst packer exists

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [049-every-euclidean-ball-of-any-center-and-radius-packs-worst-am-try1.lean](049-every-euclidean-ball-of-any-center-and-radius-packs-worst-am-try1.lean)

## Result
Assume Ulam's conjecture, stated in the frozen form for the closed unit ball centered at the origin. Then two things follow:

1. **A worst packer exists.** Some convex body has the smallest maximal packing density among all convex bodies in three-space.
2. **Every ball is one.** Take any closed Euclidean ball, with any center c and any radius r > 0. No convex body has a smaller maximal packing density than that ball.

## How it follows from the hypothesis
1. **Comparison principle.** Suppose every packing of K can be matched with a packing of L whose union has at least the same upper density. Then packingDensity K ≤ packingDensity L. This is a direct supremum argument.
2. **Scaling does not change upper density.** Let r > 0 and let rU be the set U scaled by r. Then (rU) ∩ B(0,R) = r(U ∩ B(0,R/r)) and B(0,R) = r·B(0,R/r). Lebesgue measure is a Haar measure, so scaling multiplies both volumes by the same nonzero finite factor |r³|, which cancels in the ratio. The density ratio of rU at radius R therefore equals the ratio of U at radius R/r. Since R/r → ∞ as R → ∞, the limsup for rU is at most the limsup for U.
3. **Conjugating rigid motions.** Let f(x) = r x + c. The copy of f(K) under x ↦ A x + v equals r times the copy of K under x ↦ A x + r⁻¹(A c + v).
4. **Packings transfer.** Apply (A, v) ↦ (A, r⁻¹(A c + v)) to every motion of a packing P of f(K). The determinant condition is kept because A does not change. Interiors stay disjoint: x ↦ r x is an open injective map, so a point shared by two interiors of K-copies would give a point shared by the two interiors of the scaled copies. Distinct image pairs come from distinct original pairs. The union of the f(K) packing is r times the union of the new packing. By step 2 and step 1, packingDensity f(K) ≤ packingDensity K.
5. **Invertibility.** The map x ↦ r⁻¹x − r⁻¹c undoes f. So the reverse inequality also holds, and packingDensity f(K) = packingDensity K.
6. **Balls are similar images of the unit ball.** closedBall c r = f(closedBall 0 1), so every ball has the same packing density as the unit ball. The unit ball is a convex body: it is convex, compact, and contains the open ball, so its interior is nonempty. Combining this with the hypothesis gives both parts of the Result.

## Why the hypothesis is needed
The second part, at c = 0 and r = 1, gives back the Hypothesis exactly (`reverse` below). So Result and Hypothesis are equivalent and the Result is as hard as Ulam's conjecture, which is open. What the proof adds is that the frozen statement, which names only one specific ball, carries over to every ball, and that the infimum of packing densities over convex bodies is attained. Nothing is known unconditionally about whether that infimum is attained.

```lean
/-- Ulam's packing conjecture, lifted to every ball: the minimum of the maximal packing
density over convex bodies is attained, and every Euclidean ball (any center, any
radius) attains it. -/
def Result : Prop :=
  (∃ K₀ : Set E3, IsConvexBody K₀ ∧
      ∀ K : Set E3, IsConvexBody K → packingDensity K₀ ≤ packingDensity K) ∧
  ∀ (c : E3) (r : ℝ), 0 < r → ∀ K : Set E3, IsConvexBody K →
    packingDensity (Metric.closedBall c r) ≤ packingDensity K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says two things: every ball, with any center and any radius r > 0, has packing density no larger than any convex body's, and so a worst packer exists. The Result's two conjuncts say exactly this. The "worst packer exists" part only takes K₀ to be the unit ball.
- **FROM_WILD.** The Result is a trivial reformulation of the Hypothesis, and the write-up says so itself: set c = 0 and r = 1 and you get the Hypothesis back, so the two are equivalent. The only thing added is that packing density doesn't change under translations and dilations. That is standard, known mathematics and has nothing to do with the open conjecture. The "attained minimum" part is just the conjecture restated with K₀ set to the ball. So the hypothesis is only used by restating it and plugging in a value, with nothing new derived from it. Not worth keeping.
- **NOVELTY.** Kallus's survey states outright that packing density δ(K) is unchanged by isometries and dilations, and that is the whole of the added content. Ulam's conjecture is usually stated for "the ball", with no center or radius singled out, because of this invariance.
- **Search:** "Ulam's packing conjecture ball pessimal packing density convex body scaling invariant".
- **Sources:** [Wikipedia: Ulam's packing conjecture](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture); [Kallus, Pessimal packing shapes (arXiv:1305.0289)](https://arxiv.org/pdf/1305.0289); [Kallus, The 3-ball is a local pessimum for packing (arXiv:1212.2551)](https://arxiv.org/abs/1212.2551v1).
