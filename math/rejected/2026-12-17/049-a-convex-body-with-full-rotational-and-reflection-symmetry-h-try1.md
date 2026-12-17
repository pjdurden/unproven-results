# A convex body with full rotational and reflection symmetry has the smallest packing density

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [049-a-convex-body-with-full-rotational-and-reflection-symmetry-h-try1.lean](049-a-convex-body-with-full-rotational-and-reflection-symmetry-h-try1.lean)

## Result
Some convex body K₀ in ℝ³ has the smallest maximal packing density of all convex bodies. In other words, the infimum of packing density over convex bodies is actually reached. This K₀ can also be chosen so that it is unchanged by every linear isometry of ℝ³, including every rotation, the reflections and the map x ↦ −x.

## How it follows from the hypothesis
1. The closed unit ball B centered at the origin is a convex body. It is convex and compact, and the open unit ball is an open subset of B that contains 0, so the interior of B is nonempty.
2. Every linear isometry A of ℝ³ maps B onto B. A preserves norms, so ‖Ax‖ ≤ 1 exactly when ‖x‖ ≤ 1. Every point x of B equals A(A⁻¹x), and A⁻¹x is also in B.
3. The hypothesis says that packingDensity B ≤ packingDensity K for every convex body K.
4. Taking K₀ = B and combining steps 1 to 3 gives the Result.

## Why the hypothesis is needed
Without the hypothesis, nobody knows whether any convex body reaches the infimum of packing density. The class of convex bodies is not compact: bodies can be scaled up or down without limit, and they can degenerate. The density is a supremum of limsups over infinite packings, and no known semicontinuity property of it would let a compactness argument produce a minimizer. Ulam's conjecture fills this gap by naming the minimizer as the ball. That one choice gives both properties at once: the infimum is reached, and the body that reaches it has the full symmetry group of space.

```lean
/-- The minimal packing density among convex bodies in three-space is attained,
by a convex body invariant under every linear isometry of space. -/
def Result : Prop :=
  ∃ K₀ : Set E3, IsConvexBody K₀ ∧
    (∀ A : E3 ≃ₗᵢ[ℝ] E3, ⇑A '' K₀ = K₀) ∧
    ∀ K : Set E3, IsConvexBody K → packingDensity K₀ ≤ packingDensity K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Verdict: not worth keeping.** The Result is Ulam's conjecture said a different way, not something new that follows from it.

- **MATCH.** The English accurately states what the Lean says: some convex body minimizes `packingDensity` over all convex bodies, and that body is unchanged by every linear isometry of ℝ³. The wording claims no more than that. It is misleading, though. "A convex body with full rotational and reflection symmetry" sounds like a new kind of body. The only such body is a ball.
- **FROM_WILD.** The derivation simply takes K₀ = the closed unit ball and turns the hypothesis into an existence statement, which is decorative use. The two statements are in fact equivalent:
  - A convex body that every element of O(3) maps onto itself must be a closed ball of some radius r > 0 centred at 0. Every orbit of O(3) is a sphere centred at 0, so the body is a union of such spheres. Convexity and a nonempty interior then force a single closed ball.
  - Packing density does not change under scaling.
  - So the Result says exactly "the ball has the smallest packing density", which is the Hypothesis. This is a restatement, so the answer is NO.
- **The "why the hypothesis is needed" section is wrong.** It says nobody knows whether any body reaches the infimum. The literature says a minimizer exists by a compactness argument. Kallus–Elser–Gravel (arXiv 1212.2551) state that the space of convex bodies, taken up to scaling, is compact. So there is a body with the lowest optimal packing density, which they call a "global pessimum". The only open question is which body it is, and that is Ulam's conjecture itself. The symmetry clause of the Result is just Ulam's conjecture again.
- **NOVELTY.** The "minimum is attained" part is known; the rest is a restatement of the open conjecture. A Zenodo preprint from April 2026 claims a proof of Ulam's conjecture, but I found no peer-reviewed confirmation.
- **Search:** "Ulam packing conjecture existence of convex body minimizing packing density attained".

Sources:
- [Wikipedia: Ulam's packing conjecture](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture)
- [Kallus–Elser–Gravel, arXiv 1212.2551](https://arxiv.org/abs/1212.2551v3)
- [Zenodo preprint, April 2026 (unverified proof claim)](https://zenodo.org/records/19863521)
