# Ulam's conjecture implies a fully rotation-invariant worst packer exists

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [049-ulam-s-conjecture-implies-a-fully-rotation-invariant-worst-p-try1.lean](049-ulam-s-conjecture-implies-a-fully-rotation-invariant-worst-p-try1.lean)

## Result
Some convex body in ℝ³ has the smallest maximal packing density of all convex bodies, and that body is unchanged by every linear isometry of ℝ³. In particular it is centrally symmetric. Put plainly, the infimum of packing densities over all convex bodies is attained, and it is attained by a body with full orthogonal symmetry.

Without extra input, neither part is known. The space of convex bodies taken up to congruence is not compact, because bodies can be arbitrarily long and thin, so a compactness argument does not show the infimum is attained. It is also not known that a minimizer, if one exists, must be symmetric.

## How it follows from the hypothesis
1. The closed unit ball `closedBall 0 1` is a convex body. It is convex, it is compact because ℝ³ is a proper space, and its interior is nonempty because the open unit ball is an open subset of it that contains `0`.
2. Every linear isometry `A` maps the unit ball onto itself. If `‖y‖ ≤ 1` then `‖A y‖ = ‖y‖ ≤ 1`. Conversely, any `x` with `‖x‖ ≤ 1` equals `A (A⁻¹ x)`, and `‖A⁻¹ x‖ ≤ 1`.
3. By the hypothesis, the ball's packing density is at most that of every convex body. So the ball serves as the witness `K₀`.

## Why the hypothesis is needed
The minimality clause is the hard part, and only the hypothesis provides it. Without it, nothing shows that some convex body reaches the infimum of packing densities. The space of bodies is non-compact, so the infimum could in principle be approached only along a sequence of increasingly elongated bodies. Nothing unconditional shows either that a minimizer would have full rotational symmetry. The hypothesis supplies both at once by naming the most symmetric body as the minimizer.

```lean
/-- There is a convex body, invariant under every linear isometry of ℝ³,
whose maximal packing density is the smallest among all convex bodies. -/
def Result : Prop :=
  ∃ K₀ : Set E3, IsConvexBody K₀ ∧
    (∀ A : E3 ≃ₗᵢ[ℝ] E3, A '' K₀ = K₀) ∧
    ∀ K : Set E3, IsConvexBody K → packingDensity K₀ ≤ packingDensity K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English correctly states what Result says: some convex body is invariant under all of O(3) and has minimal packing density. The "centrally symmetric" remark follows because −I is in O(3), and "infimum attained" is just a restatement of the minimality clause. Nothing extra is claimed.
- **FROM_WILD: NO, because Result is the Hypothesis restated.** Suppose a convex body K₀ is compact, convex, has nonempty interior and is invariant under every linear isometry. Then it is a union of origin-centred spheres. Averaging over O(3) shows 0 ∈ K₀, and convexity plus closedness then force K₀ = closedBall 0 r with r > 0. Packing density is unchanged by scaling, which holds for the Lean `upperDensity` too because dilating a packing preserves the limsup ratio. So Result says exactly "the ball has minimal packing density", which is the Hypothesis. The proof just plugs in the unit ball as the witness, which is the "trivial / instantiated / restatement" case that should be rejected. The write-up's selling point, that it gives both "existence of a minimizer" and "symmetry of the minimizer", is the content of the conjecture under another name, not a consequence of it.
- Other points against it: the two sub-claims presented as open ("attainment", "symmetry of minimizer") are open only because the conjecture itself is open. Kallus already lists whether the infimum is attained as an open problem. The implication "Ulam ⇒ the ball is an attained, symmetric minimizer" is trivial and implicit in every statement of the conjecture.
- **Searches:** "Ulam packing conjecture ball minimizer existence symmetric convex body pessimal packing density". Relevant results: the [Wikipedia entry on Ulam's packing conjecture](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture); [Kallus, "The 3-ball is a local pessimum for packing"](https://arxiv.org/abs/1212.2551v3), which proves the local 3D result and gets existence of a minimizer in the lattice/symmetric setting by compactness; and [Kallus, "Pessimal packing shapes"](https://arxiv.org/pdf/1305.0289), which lists whether the infimum over all bodies is attained as an open problem.
- **Verdict:** not worth keeping. It is the hypothesis repackaged.
