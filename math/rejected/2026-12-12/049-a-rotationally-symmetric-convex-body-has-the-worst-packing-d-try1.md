# A rotationally symmetric convex body has the worst packing density

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [049-a-rotationally-symmetric-convex-body-has-the-worst-packing-d-try1.lean](049-a-rotationally-symmetric-convex-body-has-the-worst-packing-d-try1.lean)

## Result
Some convex body K₀ in ℝ³ has both of these properties:

1. Every linear isometry of ℝ³ maps K₀ onto itself (proper and improper rotations alike).
2. K₀ has the smallest maximal packing density of all convex bodies: for every convex body K, the packing density of K₀ is at most the packing density of K.

In other words, the infimum of packing densities over all convex bodies is attained, and a body with full rotational symmetry attains it.

## How it follows from the hypothesis
1. The closed unit ball B = closedBall 0 1 is a convex body. It is convex, it is compact because Euclidean 3-space is proper, and its interior contains the origin, since the open unit ball is an open subset of B that contains 0.
2. Every linear isometry A maps B onto B. Since ‖A y‖ = ‖y‖, the image of B lies in B. Conversely, every x in B equals A(A⁻¹x), and A⁻¹x is also in B.
3. Assume the Hypothesis. Then packingDensity B ≤ packingDensity K for every convex body K.
4. So K₀ = B satisfies both properties.

## Why the hypothesis is needed
Without the conjecture, nothing guarantees that the infimum of packing densities over convex bodies is attained at all. Convex bodies taken up to scaling and congruence do not form a compact family, because bodies can flatten or stretch out like needles, so the infimum could be approached along such a sequence without being reached. Even if a minimizer existed, nothing says it would be symmetric. For example, a minimizer that is only centrally symmetric, or one with no symmetry at all, would be consistent with everything proved so far. The claim that the worst packer exists and is fully rotation-invariant is the content of Ulam's conjecture. Proving the Result outright would mean showing that a minimizer exists and that it is a ball centred at the origin, which is open.

```lean
/-- Some convex body with full rotational symmetry minimizes the maximal packing
density among all convex bodies in three-space. -/
def Result : Prop :=
  ∃ K₀ : Set E3, IsConvexBody K₀ ∧
    (∀ A : E3 ≃ₗᵢ[ℝ] E3, (fun x => A x) '' K₀ = K₀) ∧
    ∀ K : Set E3, IsConvexBody K → packingDensity K₀ ≤ packingDensity K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches the Lean statement. It asks for a convex body K₀ that is mapped onto itself by every linear isometry, proper and improper, and that minimizes packingDensity over all convex bodies. It claims nothing beyond that.
- **FROM_WILD:** This is a restatement of the hypothesis, not a consequence of it. The proof just plugs in K₀ = closedBall 0 1, so the conjecture is used in a trivial, instantiated way. The converse direction makes it worse:
  - A compact convex set with nonempty interior that is mapped onto itself by all of O(3) has to be a closed ball centred at 0 with radius r > 0. Each orbit is a sphere, so the set is a union of concentric spheres, and convexity plus compactness give a ball.
  - packingDensity is unchanged by scaling. Dilating a packing scales the limsup density ratio by nothing.
  - So Result says exactly "the ball minimizes packing density", which is Ulam's conjecture itself.
  - The "Why the hypothesis is needed" section presents existence and symmetry of a minimizer as extra content. They aren't extra: the symmetry condition forces K₀ to be a ball, so this is the conjecture reworded, not a new consequence.
- **NOVELTY:** Result is Ulam's packing conjecture, which is known and open. The best partial result is Kallus (2014): the ball is a local pessimum among lattice packings in 3D, and the same paper shows this fails in dimensions 4–8 and 24. One standard search found nothing beyond the known conjecture.
- **Verdict:** Not worth keeping. It is a tautological rewording of the hypothesis.
- **Sources:**
  - [Wikipedia: Ulam's packing conjecture](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture)
  - [Kallus, "The 3-ball is a local pessimum for packing", arXiv:1212.2551](https://arxiv.org/abs/1212.2551v3)
