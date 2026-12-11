# Under Ulam's conjecture, some centrally symmetric convex body packs worst of all

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [049-under-ulam-s-conjecture-some-centrally-symmetric-convex-body-try2.lean](049-under-ulam-s-conjecture-some-centrally-symmetric-convex-body-try2.lean)

## Result
Assume Ulam's conjecture. Then the smallest maximal packing density over all convex bodies in ℝ³ is actually reached by some convex body, and that body can be chosen centrally symmetric. More precisely, there is a convex body K₀ with K₀ = -K₀ whose maximal packing density (packing by rigid motions) is at most that of every convex body in ℝ³.

Without the conjecture, two questions are unsettled:
1. Is the infimum of packing densities over all convex bodies a minimum? A minimizing sequence could flatten or stretch toward a lower-dimensional set. Rigid-motion packing density is not affine invariant, so compactness arguments based on Blaschke selection after affine normalization do not work.
2. Even if a minimizer exists, can it be taken centrally symmetric? In the plane, the Reinhardt problem is limited to symmetric bodies from the outset. Whether symmetry costs nothing in the general three-dimensional problem is not known.

The result settles both under the conjecture.

## How it follows from the hypothesis
1. The closed unit ball B is convex, compact (ℝ³ is a proper space) and has nonempty interior, because the open unit ball is an open subset of B that contains 0. So B is a convex body.
2. B is centrally symmetric: ‖-x‖ = ‖x‖, so x ∈ B implies -x ∈ B.
3. The hypothesis says packingDensity B ≤ packingDensity K for every convex body K.
4. So K₀ = B is a centrally symmetric convex body that attains the minimum packing density over all convex bodies.

## Why the hypothesis is needed
The statement claims that a global minimizer of a functional over the non-compact space of all convex bodies exists, and that it has a symmetry. The only route to existence here is to name a specific body and compare it with every convex body. The comparison inequality for the ball is exactly the content of Ulam's conjecture. No unconditional argument is known that rules out minimizing sequences that degenerate, or minimizers that are all asymmetric. So the existence and symmetry claims rest on the conjectured pessimality of the ball.

```lean
/-- The minimal maximal packing density among convex bodies in ℝ³ is attained,
and attained by a centrally symmetric convex body. -/
def Result : Prop :=
  ∃ K₀ : Set E3, IsConvexBody K₀ ∧ (∀ x ∈ K₀, -x ∈ K₀) ∧
    ∀ K : Set E3, IsConvexBody K → packingDensity K₀ ≤ packingDensity K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result: under the conjecture, there is a convex body K₀ with K₀ = −K₀ whose rigid-motion packing density is at most that of every convex body. The background in the English (the two open questions without the conjecture) is context, not part of the claim.
- **From wild: no.** Result is just the hypothesis with K₀ = closed unit ball. The only work left is checking that the ball is a convex body and is centrally symmetric, which is trivial. Result is strictly weaker than the hypothesis: it is the existential consequence of "the ball is a minimizer." So the hypothesis is used only in an instantiated way. Any corollary of the form "some body with property X attains the minimum," where the ball has property X, would follow just as easily. The write-up's section on why the hypothesis is needed oversells this. The hypothesis does not "settle" existence and symmetry in any deep sense; it names the minimizer outright.
- **Novelty: known.** The fact that Ulam's conjecture makes the ball the pessimal body, and so gives a minimizer, is immediate and implicit throughout the literature. Kallus explicitly raises the unconditional versions as open: "what is the infimum of δ? Is this infimum achieved by some body?" For the centrally symmetric lattice version, he notes that compactness gives a minimizer unconditionally. The conditional statement adds nothing beyond the conjecture itself.
- **Searches.** One query: "Ulam packing conjecture ball pessimal convex body centrally symmetric minimizer existence."
- **Sources:**
  - [Kallus, Pessimal packing shapes (arXiv 1305.0289)](https://arxiv.org/pdf/1305.0289)
  - [Kallus, The 3-ball is a local pessimum for packing (arXiv 1212.2551)](https://arxiv.org/abs/1212.2551v3)
  - [n-Category Café, "A packing pessimization problem"](https://golem.ph.utexas.edu/category/2014/09/a_packing_pessimization_proble.html)
- **Verdict:** not worth keeping. It is a trivial instantiation of the hypothesis.
