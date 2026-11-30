# Ulam's conjecture extends to every set between a convex body and its interior

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [049-ulam-s-conjecture-extends-to-every-set-between-a-convex-body-try1.lean](049-ulam-s-conjecture-extends-to-every-set-between-a-convex-body-try1.lean)

## Result
Call a set S ⊆ ℝ³ a *rough convex body* if some convex body K satisfies int K ⊆ S ⊆ K. Such an S can be badly non-convex and non-closed. For example, take an open ball and add any set of boundary points, even a non-measurable one. The Result says that no rough convex body has a smaller maximal packing density under rigid motions than the closed unit ball.

## How it follows from the hypothesis
1. Each rigid motion x ↦ Ax + v is a homeomorphism of ℝ³. So the interior of a rigid copy of a set is the rigid copy of that set's interior (`interior_rigidCopy`).
2. If int K ⊆ S ⊆ K, then int S = int K. By step 1, every rigid copy of S has the same interior as the matching copy of K (`interior_rigidCopy_squeeze`). So every packing of K is also a packing of S, using the same motions.
3. The interiors in a packing are disjoint, open and nonempty, and ℝ³ is separable. So every packing is countable (`packing_countable`).
4. A rigid image of a convex set is convex (`convex_rigidCopy`), so its frontier has Lebesgue measure zero (Mathlib's `Convex.addHaar_frontier`). By step 3, the union N of the frontiers of all copies of K in a packing is a countable union of null sets, so N is null.
5. Any point of a copy of K lies either in that copy's interior or on its frontier. By step 2, the interior lies inside the matching copy of S. So ⋃ copies of K ⊆ (⋃ copies of S) ∪ N. Since N is null, inside every ball of radius R the volume ratio for K is at most the ratio for S, and the same holds for the limsup (`upperDensity_mono_ae`, `density_le`).
6. Steps 2 and 5 together give packingDensity K ≤ packingDensity S (`packingDensity_squeeze`). The hypothesis gives packingDensity(ball) ≤ packingDensity K. Chaining the two inequalities proves the Result.

## Why the hypothesis is needed
Every convex body is a rough convex body (take S = K), so the Result implies the Hypothesis (`reverse`). The two are therefore equivalent, and proving the Result without the hypothesis would settle Ulam's packing conjecture, which is open. What the Result adds is that the conjecture does not depend on boundary behaviour: a minimality statement about compact convex bodies automatically covers non-closed and non-convex sets squeezed between a body and its interior.

```lean
/-- A rough convex body: any set squeezed between a convex body and its interior. -/
def IsRoughConvexBody (S : Set E3) : Prop :=
  ∃ K : Set E3, IsConvexBody K ∧ interior K ⊆ S ∧ S ⊆ K

/-- No rough convex body has smaller maximal packing density than the unit ball. -/
def Result : Prop :=
  ∀ S : Set E3, IsRoughConvexBody S →
    packingDensity (Metric.closedBall (0 : E3) 1) ≤ packingDensity S
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES: Not worth keeping.

- **Match:** The English description matches the Lean Result. "Rough convex body" means a set S with int K ⊆ S ⊆ K, and the claim compares packingDensity of the closed unit ball with that of S, which is what Result says. One side note: the "If true" line about density ≥ π/√18 is not part of the Result, but it isn't claimed there either, so it doesn't break the match. Because `volume` is an outer measure, non-measurable S is handled without trouble.

- **Why it isn't from the wild part:** The claim itself says Result ⇔ Hypothesis (`reverse`, with S = K). So the Result is the conjecture restated in slightly more general form. The only new content is the step from K to S, and that uses standard facts: S and K have the same interior; packings with disjoint open interiors are countable; and the boundary of a convex body has measure zero (Mathlib's `Convex.addHaar_frontier`). The conjecture itself is used just once, at the end, to chain packingDensity(ball) ≤ packingDensity K ≤ packingDensity S. It plays no part in the actual argument. The point that "the conjecture doesn't depend on boundary behaviour" is routine measure-theory bookkeeping that any packing-theory text takes for granted (packings are defined only up to null sets / interiors). It is not a consequence of Ulam's conjecture.

- **Novelty:** I ran one search, "Ulam packing conjecture packing density non-closed convex body boundary measure zero interior". It found no paper stating this exact extension. That is because it's too trivial to state, not because it's new. The standard definitions already only look at interiors and measurable sets, as the Wikipedia packing-density article shows. The results were general background: the Wikipedia conjecture page, and Kallus's result that the ball is a local pessimum among nearly round symmetric bodies (arXiv 1212.2551).

Sources:
- [Ulam's packing conjecture – Wikipedia](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture)
- [Packing density – Wikipedia](https://en.wikipedia.org/wiki/Packing_density)
- [Kallus, The 3-ball is a local pessimum for packing (arXiv 1212.2551)](https://arxiv.org/pdf/1212.2551)
