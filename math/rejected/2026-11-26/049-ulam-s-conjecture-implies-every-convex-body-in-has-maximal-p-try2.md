# Ulam's conjecture implies every convex body in ℝ³ has maximal packing density at least 1/2

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [049-ulam-s-conjecture-implies-every-convex-body-in-has-maximal-p-try2.lean](049-ulam-s-conjecture-implies-every-convex-body-in-has-maximal-p-try2.lean)

## Result

If Ulam's conjecture holds, then every convex body K in ℝ³ has maximal packing density at least 1/2. Packing density here means the supremum, over packings by rigid motions, of the upper density measured on balls centred at the origin. So every convex body has packings by congruent copies that cover at least about half of space.

The bound is the same for every shape. K need not be centrally symmetric, smooth or polyhedral, and the bound holds however thin or lopsided K is.

## How it follows from the hypothesis

1. **A lattice.** Fix an orthonormal basis `b` of ℝ³ and set `latPt z = Σ 2 z_j b_j` for `z ∈ ℤ³`. If `z ≠ z'`, then some coordinate `⟪b_i, latPt z − latPt z'⟫ = 2(z_i − z'_i)` has absolute value at least 2. So distinct lattice points are at distance at least 2 (`two_le_norm_sub`).
2. **The cubic ball packing.** Put an unrotated unit ball at every lattice point. Each motion has determinant 1. Each copy lies inside `closedBall (latPt z) 1`, whose interior is the open unit ball. By step 1 these open balls are pairwise disjoint, so the arrangement is a packing (`cubic_isPacking`).
3. **Cells.** Take `z` to be the floors of the coordinates of `y/2`. Then every point `y` lies in `latPt z + 2·(parallelepiped b)`, and `‖y − latPt z‖ ≤ 6` (`cover`). Each cell has volume `|2|³·1 = 8` (`vol_C`).
4. **Volume comparison.** Fix S ≥ 1000. Let `A = {z : ‖latPt z‖ ≤ S − 1}` and let `N` be the number of points in A.
   - The disjoint unit balls centred at the points of A lie inside the packing's union intersected with `B(0,S)`. So that set has volume at least `(4π/3)·N`.
   - The cells of A cover `B(0, S−7)`, so `(S−7)³·4π/3 ≤ 8N`.
   - The ball volume formula comes from `EuclideanSpace.volume_ball` and `Γ(5/2) = 3√π/4`.
5. **Arithmetic.** Since π > 3.14 and S ≥ 1000, `4S³ ≤ (S−7)³·4π/3`. Cancelling the factor 8 in ENNReal gives `N ≥ S³/2`. So for every S ≥ 1000 the packing covers at least half of `B(0,S)` (`ball_density_ge`).
6. **The ball's packing density.** The bound holds for all large R, so it holds frequently, and the limsup (the upper density) is at least 1/2. So the unit ball's packing density is at least 1/2.
7. **Transfer by the hypothesis.** Ulam's conjecture gives `packingDensity(ball) ≤ packingDensity K` for every convex body K. So `1/2 ≤ packingDensity K`.

## Why the hypothesis is needed

Steps 1 to 6 hold without any assumption, but they only concern balls. Step 7 carries the bound from the ball to an arbitrary convex body, and only the hypothesis does that.

The usual unconditional method for a general convex body packs translates and works through the difference body K − K. This matters most when K is not centrally symmetric. The Rogers–Shephard inequality bounds the volume of K − K only by 20 times the volume of K, so this method loses a large constant factor. It does not give a lower bound of 1/2 that holds for every shape.

The hypothesis says the ball is the hardest body to pack. So a single explicit, elementary ball packing (the cubic one, not the Kepler arrangement) gives the same floor for every convex body.

```lean
/-- Every convex body in three-space has maximal packing density at least one half. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K → (1 / 2 : ENNReal) ≤ packingDensity K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says the same thing as `Result`: every convex body in ℝ³ has maximal packing density at least 1/2. Packing density is the supremum, over packings by orientation-preserving rigid motions, of the upper density on balls centred at the origin. The claim does not overstate. (Using `det = 1` excludes reflections. That matches "congruent copies" under the usual convention.)
- **FROM_WILD fails because the hypothesis is used only by plugging in one value.** Every step that takes real work (lattice spacing, cubic packing, cells covering space, volume comparison, limsup) shows that the unit ball has packing density ≥ 1/2. That is a textbook fact: the simple cubic packing has density π/6 ≈ 0.524. The hypothesis is then used once, in step 7, to move this bound from the ball to K. The whole conjecture is "ball density ≤ density of every K". Swapping the ball's density for a smaller known number gives a weaker special case of the conjecture's own direct consequence.
- **The hypothesis text already says more.** It states "If true: Every convex body could be packed with density at least π/√18 ≈ 0.7405" (marked "conditional result known"). The Result is that consequence with 0.7405 replaced by 1/2. It even drops Kepler/Hales in favour of the weaker cubic packing. Nothing new comes out of the hypothesis.
- **The claim about the unconditional state of the art is roughly right, but it doesn't save the result.** The Bezdek–Langi survey (arXiv 1008.2398) says no good general lower bound is known for all convex bodies in 3D. The only general bound it gives is √3/6 ≈ 0.288. Smith (2005) proved ≥ 0.53835 only for centrally symmetric bodies, and Aliev (2022) proved ≥ 0.5475 for lattice packings of those bodies. So the 1/2 bound for non-symmetric bodies is not known unconditionally. That is because it is a trivial weakening of the conjecture, not a new consequence of it.
- **NOVELTY: KNOWN.** The stronger conditional statement (≥ π/√18) is the standard reading of Ulam's conjecture. The Wikipedia page says the conjecture is equivalent to "no other convex solid forces that much space [≈25.95%] to be left empty".
- **Verdict:** not worth keeping. It is a decorative use of the hypothesis that gives a strictly weaker form of the conjecture's best-known consequence.

Sources:
- [Ulam's packing conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Ulam's_packing_conjecture)
- [Bezdek–Langi survey, arXiv 1008.2398](https://arxiv.org/pdf/1008.2398)
- [Smith 2005, Discrete Comput. Geom.](https://link.springer.com/article/10.1007/s00454-005-1178-y)
- [Aliev, On the Packing Density Bound in 3-Space, arXiv 2212.14839](https://arxiv.org/pdf/2212.14839)
