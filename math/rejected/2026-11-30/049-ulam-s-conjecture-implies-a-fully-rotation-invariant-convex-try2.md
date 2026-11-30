# Ulam's conjecture implies a fully rotation-invariant convex body has the lowest packing density

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [049-ulam-s-conjecture-implies-a-fully-rotation-invariant-convex-try2.lean](049-ulam-s-conjecture-implies-a-fully-rotation-invariant-convex-try2.lean)

## Result
Some convex body K₀ in three-space has these two properties:
1. Every linear isometry of ℝ³ (every rotation and every reflection) maps K₀ onto itself.
2. K₀'s maximal packing density is at most that of every other convex body.

Put differently, the "pessimal packing" problem over all convex bodies in ℝ³ has a solution, and one solution has full orthogonal symmetry. Nobody knows unconditionally whether the infimum of packing densities over convex bodies is attained at all. Bodies with large symmetry groups are also not obvious candidates for the minimum.

## How it follows from the hypothesis
1. The closed unit ball B is a convex body. It is convex. It is compact because E3 is a proper space. Its interior contains the open unit ball, which is open and lies inside B, so the interior contains the origin and is nonempty.
2. Every linear isometry A of E3 maps B onto B. If ‖y‖ ≤ 1 then ‖A y‖ = ‖y‖ ≤ 1. In the other direction, every x with ‖x‖ ≤ 1 equals A(A⁻¹x), and ‖A⁻¹x‖ = ‖x‖ ≤ 1.
3. Take K₀ = B. Steps 1 and 2 give the body and its symmetry. The hypothesis says packingDensity B ≤ packingDensity K for every convex body K, so B attains the minimum.

## Why the hypothesis is needed
Without the hypothesis, nothing known guarantees that the infimum of maximal packing densities over convex bodies in ℝ³ is attained. That infimum is a lower bound over a non-compact family, and packing density is a supremum over infinite packings. Nothing known even rules out a minimizing sequence of bodies that degenerates. Even if some minimizer exists, nothing unconditional says one has full rotational and reflectional symmetry. Steps 1 and 2 only show that the ball is an admissible, symmetric body. The minimality in step 3 comes only from the hypothesis.

```lean
/-- The pessimal packing problem has a fully symmetric solution: some convex body,
invariant under every linear isometry of three-space, has maximal packing density
no larger than that of any convex body. -/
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
- **MATCH.** The English claim says the same thing as `Result`: there is a convex body K₀ that every linear isometry maps onto itself, and packingDensity K₀ ≤ packingDensity K for every convex body K. The claim adds nothing beyond that. The commentary around it is not part of the claim, but one line in it is suspect (see below).
- **FROM_WILD.** `Result` is a direct weakening of the hypothesis, obtained by plugging in one witness. The hypothesis says the closed unit ball is a minimizer. `Result` says some minimizer is invariant under every linear isometry. With K₀ = closed unit ball, the only extra work is two standard facts: the ball is a convex body, and isometries map it onto itself. The hypothesis is used once, as written, with K₀ fixed to the ball. "Some fully symmetric body is optimal" is a special case of "the ball is optimal", with nothing new coming from the wild part.
- **"Why needed" section.** It says nothing unconditional guarantees the infimum is attained. That is doubtful. Kallus's "Pessimal packing shapes" (arXiv:1305.0289) argues from compactness that some body has the lowest possible optimal packing fraction among all n-dimensional bodies, and calls such a body a global pessimum. If that holds, half of the stated motivation is gone. The symmetry half is just the ball itself.
- **Novelty.** Ulam's conjecture is stated as "the ball is the pessimal convex body in ℝ³". The corollary "some O(3)-invariant body is pessimal" is a trivial restatement of it, so it is known and not worth keeping.
- **Search.** I ran one web search: "Ulam packing conjecture ball pessimal convex body packing density minimum attained".

Sources:
- [Ulam's packing conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture)
- [Kallus, Pessimal packing shapes (arXiv:1305.0289)](https://arxiv.org/pdf/1305.0289)
- [Kallus, The 3-ball is a local pessimum for packing (arXiv:1212.2551)](https://arxiv.org/abs/1212.2551v3)
- [Packing density (Wikipedia)](https://Www.Wikipedia.org/wiki/Packing_density)
