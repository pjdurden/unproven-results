# Ulam's conjecture implies that some fully rotation-invariant convex body is a worst packer

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [049-ulam-s-conjecture-implies-that-some-fully-rotation-invariant-try1.lean](049-ulam-s-conjecture-implies-that-some-fully-rotation-invariant-try1.lean)

## Result
Some convex body K₀ in ℝ³ attains the smallest maximal packing density among all convex bodies, and K₀ is unchanged by every linear isometry of ℝ³. Every linear isometry includes reflections and the point reflection x ↦ -x, so K₀ is also centrally symmetric.

Without the hypothesis it is not clear that the infimum of packing densities over convex bodies is attained at all. Packing by congruent copies is not affine invariant, so the usual compactness argument does not apply: arbitrarily long, thin bodies escape any compact family. If a minimizer does exist, nothing forces it to have any symmetry.

## How it follows from the hypothesis
1. The closed unit ball is a convex body. It is convex. It is compact because ℝ³ is a proper space. Its interior contains the open unit ball, which is open and contains 0, so the interior is nonempty.
2. Every linear isometry A maps the closed unit ball onto itself. If ‖y‖ ≤ 1 then ‖A y‖ = ‖y‖ ≤ 1. Conversely, any x with ‖x‖ ≤ 1 equals A(A⁻¹x), where ‖A⁻¹x‖ = ‖x‖ ≤ 1.
3. The hypothesis says the ball's packing density is at most that of every convex body. So take K₀ to be the closed unit ball: steps 1 and 2 give the other two properties.

## Why the hypothesis is needed
The Result says the minimum over convex bodies is attained. That is a statement about the whole class of convex bodies, and the only thing that provides it here is Ulam's claim that the ball is the minimizer. The only bodies invariant under all rotations are balls about the origin, and all radii give the same density because density does not change under scaling. So the Result says, in effect, that the minimizer must be the round ball, which is the open content of the conjecture. Proving it outright would mean showing the infimum is attained and that a ball attains it, and neither is known.

```lean
/-- Some convex body that is invariant under every linear isometry of ℝ³
has the smallest maximal packing density among all convex bodies. -/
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
- **Match:** The English says the same thing as Result: some convex body K₀ is invariant under every linear isometry of ℝ³ and has the smallest packing density. The extra remark that K₀ is centrally symmetric follows from that. The comments about whether a minimizer exists are context, not extra claims.
- **From wild:** No. The proof just plugs the closed unit ball in as K₀. The only other facts it needs, that the ball is a convex body and that isometries map it to itself, are routine. Result is basically a reworded weakening of the hypothesis, and the write-up says so itself. A convex body with nonempty interior that every linear isometry fixes must be a ball centered at the origin. Density doesn't change when you rescale. So Result says almost exactly "the ball is the worst packer," which is Ulam's conjecture again. This is a restatement, not a consequence that rests on the wild part.
- **Weak argument:** The "why the hypothesis is needed" section argues that a minimizer is hard to get because long, thin bodies escape compactness. Kallus (arXiv:1212.2551) gives a compactness argument that a global pessimum exists, but only for centrally symmetric bodies and lattice packings. That does not settle the general case modelled here. So the section is partly speculative, and it doesn't change the verdict.
- **Novelty:** The statement that "the minimizer is the ball" is Ulam's conjecture itself and is well known. Kallus shows the ball is a local pessimum in dimension 3, and also shows a global pessimum exists in the lattice/symmetric setting.
- **Verdict:** Not worth keeping. This is a tautological restatement.

Sources:
- [Ulam's packing conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture)
- [Kallus, "The 3-ball is a local pessimum for packing" (arXiv:1212.2551)](https://arxiv.org/abs/1212.2551v3)
- [n-Category Café, "A packing pessimization problem"](https://golem.ph.utexas.edu/category/2014/09/a_packing_pessimization_proble.html)
