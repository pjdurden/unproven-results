# Ulam's conjecture implies every convex body packs at least as densely as cubically stacked balls (π/6)

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [049-ulam-s-conjecture-implies-every-convex-body-packs-at-least-a-try2.lean](049-ulam-s-conjecture-implies-every-convex-body-packs-at-least-a-try2.lean)

## Result
Assume Ulam's packing conjecture. Then every convex body K in ℝ³ has maximal packing density at least vol(B)/8, where B is the unit ball. Since vol(B) = 4π/3, this bound is π/6 ≈ 0.5236. So copies of any convex body in ℝ³ can be packed to fill more than half of space.

## How it follows from the hypothesis
1. **Simple cubic ball packing.** Put a closed unit ball at the point 2k for each k ∈ ℤ³. Every placement uses the identity rotation, which has determinant 1. Two different lattice points differ by at least 2 in some coordinate, so they are at distance at least 2 (`two_le_dist`, `coord_le_norm`). The interiors are open unit balls, so they are pairwise disjoint. This gives a valid packing (`cubic_isPacking`).
2. **Disjoint balls inside B_R.** Let S_R be the set of lattice points with ‖2k‖ < R − 1. The open unit balls around the points of S_R are pairwise disjoint and lie in U ∩ B_R, where U is the union of the packing. Countable additivity gives vol(U ∩ B_R) ≥ Σ_{S_R} vol(B).
3. **Cubes cover a slightly smaller ball.** Each x with ‖x‖ < R − 3 lies in the side-2 cube centred at 2·round(x/2). That centre is within distance 2 of x, so it belongs to S_R. Each cube has volume 8: pull it back to ℝ^{Fin 3} along `ofLp`, which preserves measure, and compute a product of intervals (`volume_cell`). Countable subadditivity gives vol(B_{R−3}) ≤ Σ_{S_R} 8.
4. **Combining the two sums.** Steps 2 and 3 give vol(B_{R−3}) · vol(B)/8 ≤ vol(U ∩ B_R) (`cubic_key`).
5. **The density limit.** By scaling, vol(B_r) = r³ vol(B). Take a < 1 and R ≥ max(4, 9/(1 − a)). Then a·R³ ≤ (R − 3)³, so for all large R the ratio vol(U ∩ B_R)/vol(B_R) is at least a·vol(B)/8. The limsup is therefore at least a·vol(B)/8 for every a < 1, so it is at least vol(B)/8 (`cubic_density`).
6. **Lower bound for the ball.** packingDensity(ball) is at least vol(B)/8, because the supremum is at least its value at this one packing.
7. **Applying the hypothesis.** Ulam's conjecture gives packingDensity(ball) ≤ packingDensity(K), so vol(B)/8 ≤ packingDensity(K).

## Why the hypothesis is needed
Steps 1 to 6 are only about balls. They say nothing about how well an arbitrary convex body, such as a tetrahedron, a thin wedge or a lopsided blob, packs space. The general lower bounds known without the conjecture come from lattice and difference-body arguments, and they are much weaker than 1/2. The Result claims that every convex body, however irregular, can fill more than half of space, and the cubic construction gives nothing like that for an arbitrary K. The only link from the ball to every other body is the claim that the ball packs worst, which is Ulam's conjecture itself.

```lean
/-- Every convex body in three-space can be packed by congruent copies with
density at least `vol(unit ball)/8 = π/6`, i.e. more than half of space. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K →
    MeasureTheory.volume (Metric.ball (0 : E3) 1) / 8 ≤ packingDensity K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** In the Lean, `volume (ball 0 1) / 8` is (4π/3)/8 = π/6 ≈ 0.5236. That is the density of the simple cubic ball packing, and it is more than 1/2, so "fill more than half of space" is correct. The Result uses the open unit ball and the Hypothesis uses the closed one, but they have the same volume. The English claims nothing beyond the Lean statement.
- **From the wild part.** Without the conjecture, the Result appears to be open. Smith (2005) proved lattice packing density ≥ 0.53835 for every centrally symmetric convex body in ℝ³, and Aliev (2022) raised this to 0.54755. That covers the symmetric case, but it does not reach non-symmetric bodies like tetrahedra or wedges. The Torquato–Jiao survey says no good lower bound is known for all convex 3D bodies; the only bound it gives is √3/6 ≈ 0.288. So the Result really does depend on Ulam's conjecture, and the hypothesis is used in full, not decoratively.
- **Why it is not worth keeping.**
  - All the depth comes from the hypothesis. The derived part is only an elementary lower bound for one ball packing.
  - The Result is a strictly weaker version of the standard corollary. Ulam's conjecture plus Hales's Kepler theorem gives density ≥ π/√18 ≈ 0.7405 for every convex body. That consequence is already on the Wikipedia page and in the hypothesis's own "If true" line.
  - Replacing the Kepler density with π/6 is a weakening chosen to avoid formalizing Hales's theorem. It adds no mathematical content.
  - So it is a weakened restatement of a known conditional corollary: novelty is KNOWN. As a referee I would reject it.
- **Searches.** One web search: lower bounds on packing density for convex bodies in ℝ³, centrally symmetric and not, including Smith's 0.538 bound. Sources: [Smith 2005, DCG](https://link.springer.com/article/10.1007/s00454-005-1178-y); [Aliev 2022, arXiv:2212.14839](https://arxiv.org/abs/2212.14839v1); [Torquato–Jiao survey, arXiv:1008.2398](https://arxiv.org/pdf/1008.2398); [Wikipedia: Ulam's packing conjecture](https://en.wikipedia.org/wiki/Ulam's_packing_conjecture).
