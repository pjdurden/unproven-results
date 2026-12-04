# Ulam's conjecture implies some fully rotation-symmetric convex body is a worst packer

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [049-ulam-s-conjecture-implies-some-fully-rotation-symmetric-conv-try1.lean](049-ulam-s-conjecture-implies-some-fully-rotation-symmetric-conv-try1.lean)

## Result
Some convex body in three-space packs worse than or equal to every other convex body. In other words, the smallest maximal packing density over all convex bodies is actually reached by some body, not just approached as a limit. That body can also be chosen so that every linear isometry maps it onto itself. This covers every rotation and reflection about the origin, and in particular x ↦ -x, so the body is centrally symmetric.

## How it follows from the hypothesis
1. The closed unit ball B = closedBall 0 1 is a convex body. It is convex because balls in a normed space are convex. It is compact because Euclidean three-space is a proper space. Its interior is nonempty because the origin lies in the open ball, which is open and sits inside B.
2. Every linear isometry A maps B onto B. If ‖x‖ ≤ 1 then ‖A x‖ = ‖x‖ ≤ 1. In the other direction, any y in B equals A(A⁻¹ y), and ‖A⁻¹ y‖ = ‖y‖ ≤ 1.
3. The hypothesis says that packingDensity B ≤ packingDensity K for every convex body K. Taking K₀ = B satisfies all three parts of Result.

## Why the hypothesis is needed
Without the hypothesis, it is not known that the infimum of packing densities over three-dimensional convex bodies is attained. Two things block a compactness argument. First, the space of shapes up to similarity is not compact, because long thin bodies degenerate. Second, packing density by congruent copies is a supremum over infinite packings, and no one has shown it is continuous in the shape. The symmetry requirement adds a further restriction. Any compact convex body that every linear isometry maps to itself must be a ball centered at the origin, so Result in effect says that a ball is a worst packer. Only the hypothesis provides that. The ball is also the body where the claim is most surprising, since it is the most symmetric shape of all.

```lean
/-- There is a convex body, invariant under every linear isometry of three-space,
whose maximal packing density is no larger than that of any convex body. -/
def Result : Prop :=
  ∃ K₀ : Set E3, IsConvexBody K₀ ∧
    (∀ A : E3 ≃ₗᵢ[ℝ] E3, (⇑A) '' K₀ = K₀) ∧
    ∀ K : Set E3, IsConvexBody K → packingDensity K₀ ≤ packingDensity K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. Result is a restatement of the hypothesis with K₀ set to the unit ball.

- **Match.** The English describes Result correctly: some body is a worst packer, the minimum is reached, and the body is invariant under every linear isometry. It does not claim more than that. One small point: "rotation-symmetric" in the title undersells the condition. The Lean statement requires invariance under all of O(3), reflections included, and the English body does say so.
- **From the wild part: no, it is trivial.** The proof sets K₀ = closedBall 0 1, checks two routine facts (the ball is a convex body, and every isometry maps it onto itself), and then applies the hypothesis word for word. The English text itself says why this is empty. A compact convex body with nonempty interior that every linear isometry maps onto itself must be a closed ball centred at the origin. Rescaling a body does not change its packing density, so every such ball packs exactly as densely as the unit ball. That makes Result equivalent to the Hypothesis, not just a consequence of it. It is the conjecture again with a ∃ added in front.
- **The "attained minimum" angle is not new.** Writing Result as "the infimum is attained" makes it look like a separate finding. It is not: the ball attaining the infimum is exactly what Ulam's conjecture says. Kallus does list "is the infimum achieved by some body?" as an open problem (Problem 3 in arXiv 1305.0289). But answering it by conjecturing that the ball is the minimiser is the obvious, already-known route.
- **Lean modelling (minor).** `IsPacking` requires det = 1, so it only allows rotations, not reflections. The symmetry condition in Result ranges over all linear isometries. This mismatch does not affect the verdict.
- **Search.** Query: "Ulam packing conjecture ball worst packing convex body minimum density attained". It found the conjecture still open, Kallus's result that the 3-ball is a local pessimum, and Kallus's pessimal-shapes problem asking whether the minimum is attained. Result is the conjecture's own statement, so it counts as known.

Sources:
- [Ulam's packing conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture)
- [Kallus, The 3-ball is a local pessimum for packing (arXiv 1212.2551)](https://arxiv.org/pdf/1212.2551)
- [Kallus, Pessimal packing shapes (arXiv 1305.0289)](https://arxiv.org/pdf/1305.0289)
