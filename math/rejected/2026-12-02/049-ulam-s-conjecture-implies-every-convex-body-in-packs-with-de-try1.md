# Ulam's conjecture implies every convex body in ℝ³ packs with density at least 1/8

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [049-ulam-s-conjecture-implies-every-convex-body-in-packs-with-de-try1.lean](049-ulam-s-conjecture-implies-every-convex-body-in-packs-with-de-try1.lean)

## Result
Assume Ulam's packing conjecture. Then every convex body K in three-space has maximal packing density at least 1/8. In other words, some packing of congruent copies of K covers at least one eighth of space in the upper-density sense. The bound is uniform: it does not depend on how long, thin or flat K is.

## How it follows from the hypothesis
1. **Lattice points.** For z ∈ ℤ³, let `lat z` be the point with coordinates 2z. This point has norm √(Σ(2zᵢ)²), and `lat z - lat z' = lat (z - z')` (lemmas `lat_apply`, `lat_sub`, `norm_lat`).
2. **Moving the unit ball.** A pure translation of the closed unit ball by v is the closed ball of radius 1 around v (`rigidCopy_refl`).
3. **The balls do not overlap.** If z ≠ z', some coordinate of z - z' is a nonzero integer. So the distance between `lat z` and `lat z'` is at least 2, and the open unit balls around them are disjoint (`ball_disj`). Since the interior of a closed unit ball is the open ball, the translates by 2ℤ³ form a packing (`Pcub_isPacking`). Translations have determinant 1.
4. **Volume inside a large ball.** Fix n and take the (2n+1)³ points z with every |zᵢ| ≤ n. Each `lat z` has norm at most 2√3·n ≤ 4n+1 (`norm_lat_le`). So the open unit ball around each of them lies in the packing and inside the ball of radius R = 4n+2. These balls are pairwise disjoint, so the covered volume in the ball of radius R is at least (2n+1)³·vol(B₁). The ball of radius R itself has volume R³·vol(B₁) = 8(2n+1)³·vol(B₁) (scaling of Haar measure, with dimension 3). So the covered fraction is at least 1/8 (`key`).
5. **Upper density.** The radii 4n+2 are unbounded, so the bound holds frequently as R → ∞. Hence the limsup is at least 1/8, and the packing density of the unit ball is at least 1/8 (`ball_density`).
6. **Apply the hypothesis.** The hypothesis says the ball's packing density is at most that of any convex body K. So packingDensity K ≥ 1/8.

## Why the hypothesis is needed
Without it, a lower bound for an arbitrary convex body must work for every shape at once. The naive approach puts copies of K on a lattice spaced by K's diameter. That gives a density of about (inradius/circumradius)³, which tends to 0 for long, thin or flat bodies. A uniform constant needs real convex geometry, such as John-ellipsoid normalisation or Rogers–Shephard-type volume bounds, and none of this is in Mathlib. The hypothesis replaces all of that with a single computation for the most symmetric body: the ball, packed on a cubic lattice.

```lean
/-- Every convex body in three-space admits packings by congruent copies
whose upper density is at least one eighth. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K → (1 / 8 : ENNReal) ≤ packingDensity K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what Result says: every convex body K in ℝ³ has packingDensity K ≥ 1/8, where packing density is the supremum of the upper densities of packings by rigid motions. The English adds nothing beyond that. One caveat: the section "Why the hypothesis is needed" suggests a uniform bound needs heavy convex geometry. That is misleading, as the next point shows. It does not change what Result states.
- **From the wild part: no.**
  - **The hypothesis does only decorative work.** All the math is the trivial bound for the ball: put unit balls on 2ℤ³ (cube side 2) and you cover π/6 ≈ 0.52 of space, and the proof settles for 1/8 of it. Hales's theorem already gives the ball's density exactly, π/√18. Ulam's conjecture is then used in one instantiated step to pass this number to every K.
  - **It is a weaker form of the stated consequence.** The entry's own "If true" line already says every convex body would pack with density at least π/√18 ≈ 0.7405. Result is that statement with the constant cut from 0.74 to 0.125.
  - **Result is already true without the hypothesis.** A bound of √3/6 ≈ 0.288 for all convex bodies in ℝ³ is cited in the literature, and it is larger than 1/8. You can also get roughly 0.12–0.16 by applying Rogers–Shephard, vol(K−K) ≤ 20·vol K, together with Minkowski–Hlawka on the difference body. So the conclusion is known mathematics, and the hypothesis does no work in the truth of Result.
- **Novelty: known.** Searched for "lower bound packing density every convex body three dimensions Smith 0.538 lattice packing":
  - Smith (2005) proves every centrally symmetric convex body in ℝ³ has a lattice packing of density ≥ 0.53835: [DCG 2005](https://link.springer.com/article/10.1007/s00454-005-1178-y). Aliev improves this to 0.54755: [arXiv 2212.14839](https://arxiv.org/abs/2212.14839).
  - The survey [arXiv 1008.2398](https://arxiv.org/pdf/1008.2398) gives the simple bound √3/6 ≈ 0.288 for all convex bodies in 3D and calls it "insignificant". That bound is above 1/8 and covers Result.
  - Wikipedia's article on the conjecture already lists the π/√18 consequence: [Ulam's packing conjecture](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture).

  Verdict: not worth keeping. It is a weaker, known, unconditional fact presented as a conditional result.
