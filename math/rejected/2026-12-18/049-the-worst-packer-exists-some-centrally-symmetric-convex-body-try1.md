# The worst packer exists: some centrally symmetric convex body attains the minimum packing density

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [049-the-worst-packer-exists-some-centrally-symmetric-convex-body-try1.lean](049-the-worst-packer-exists-some-centrally-symmetric-convex-body-try1.lean)

## Result
Some convex body in three-space attains the minimum maximal packing density. That is, there is a compact convex set $K_0 \subset \mathbb{R}^3$ with nonempty interior, symmetric under $x \mapsto -x$, such that every convex body $L$ satisfies $\delta(K_0) \le \delta(L)$. Here $\delta$ is the maximal packing density by congruent copies, using orientation-preserving rigid motions.

Without the hypothesis it is not known that this infimum is attained. Long, thin bodies leave every compact family of shapes up to similarity, so no compactness argument gives a minimiser. The hypothesis also says the minimiser can be taken centrally symmetric.

## How it follows from the hypothesis
1. Take the closed unit ball $K_0 = \bar B(0,1)$ as the candidate.
2. $K_0$ is convex (`convex_closedBall`).
3. $K_0$ is compact, because closed balls are compact in the finite-dimensional, hence proper, space $\mathbb{R}^3$ (`isCompact_closedBall`).
4. $K_0$ has nonempty interior. The open ball $B(0,1)$ is open and lies inside $K_0$, so it lies inside the interior of $K_0$, and it contains $0$.
5. $K_0$ is centrally symmetric, because $\|-x\| = \|x\|$.
6. By the hypothesis, $\delta(K_0) \le \delta(L)$ for every convex body $L$. So $K_0$ is a minimiser.

## Why the hypothesis is needed
The statement claims that the infimum of $\delta$ over all convex bodies is attained. Proving this without the hypothesis would need two things:
- a compactness argument over the space of convex bodies up to congruence, which fails because bodies can degenerate (become arbitrarily long and thin);
- continuity of the packing density along such sequences, which is not established.

Neither is available. The only route used here is that the hypothesis names an explicit minimiser, the ball, and then the remaining steps check that the ball really is a centrally symmetric convex body.

```lean
/-- Some centrally symmetric convex body has the smallest maximal packing density
among all convex bodies in three-space: the infimum is attained. -/
def Result : Prop :=
  ∃ K0 : Set E3, IsConvexBody K0 ∧ (∀ x ∈ K0, -x ∈ K0) ∧
    ∀ L : Set E3, IsConvexBody L → packingDensity K0 ≤ packingDensity L
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping.

**Match.** The English claim says the same thing as Result: some centrally symmetric convex body K0 satisfies δ(K0) ≤ δ(L) for every convex body L. The surrounding remarks (that attainment is open without the hypothesis, and that degenerate bodies block compactness) are commentary and add nothing to the claim.

**From the wild part.** Result is a direct weakening of the Hypothesis. The Hypothesis says "the ball is a global minimiser." Result throws away which body it is and keeps "some minimiser exists, and it is symmetric." The proof plugs in K0 = closed unit ball, checks that the ball is a symmetric convex body (convex, compact, nonempty interior, symmetric under x ↦ −x), and then applies the hypothesis as stated. That is instantiation followed by existential generalisation. The only content is the dull fact that the ball is a symmetric convex body. The "wild" conclusion, that the minimum is attained at all, is the hypothesis with information removed, not a consequence of it. Result says strictly less than the Hypothesis, so it is a restatement, not a new theorem.

**Novelty.** The question of whether the infimum is attained is a known open question. Kallus asks it explicitly in "Pessimal packing shapes" ("Is this infimum achieved by some body?"). It is also known and immediate that Ulam's conjecture would answer it, since the conjecture names the ball as the minimiser. Kallus proves the ball is a local minimum of the lattice packing density among centrally symmetric bodies in 3D; that is a local result and does not touch global attainment. I found nothing that settles attainment unconditionally in 3D. Either way, "Ulam ⇒ the minimum is attained by a symmetric body" is folklore-trivial.

Sources: [Kallus, Pessimal packing shapes (arXiv:1305.0289)](https://arxiv.org/abs/1305.0289), [ar5iv version](https://ar5iv.arxiv.org/html/1305.0289), [Wikipedia: Ulam's packing conjecture](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture), [n-Category Café: a packing pessimization problem](https://golem.ph.utexas.edu/category/2014/09/a_packing_pessimization_proble.html)
