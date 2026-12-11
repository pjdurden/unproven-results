# Under Ulam's conjecture, no non-overlapping arrangement of equal balls is denser than the best packing of any convex body

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [049-under-ulam-s-conjecture-no-non-overlapping-arrangement-of-eq-try1.lean](049-under-ulam-s-conjecture-no-non-overlapping-arrangement-of-eq-try1.lean)

## Result
Fix a convex body K in ℝ³, a radius r > 0, and a set C of centers whose pairwise distances are all at least 2r. Then the upper density of the union of the closed balls of radius r centered at C is at most the maximal packing density of K.

In words: no arrangement of non-overlapping equal balls, at any size, is denser than the best packing of any convex body, however flat or elongated the body is. The statement does not mention the packing density of the ball, rotations or rigid motions. It is only about ball arrangements at an arbitrary scale.

## How it follows from the hypothesis
1. **Scaling the density.** For r > 0, the upper density of r • U is at most the upper density of U.
   - Since r • ball(0, R r⁻¹) = ball(0, R), the Haar scaling law cancels the common factor |r|³. So the density ratio of r • U at radius R equals the ratio of U at radius R r⁻¹.
   - The map R ↦ R r⁻¹ tends to infinity. So the limsup along the reparametrized filter is at most the original limsup.
2. **Rescaling the arrangement.** The union of the closed r-balls centered at C equals r • (union of the closed unit balls centered at r⁻¹C). The rescaled centers r⁻¹C are pairwise at distance at least 2.
3. **A unit-ball arrangement is a packing.** For each center d, the identity isometry (determinant 1) with translation d sends the closed unit ball at 0 to the closed unit ball at d. The interior of that copy is the open unit ball at d. Centers at distance at least 2 give disjoint open balls, so these motions form an `IsPacking` of the unit ball, and the union of the copies is exactly the union of the unit balls.
4. **The ball's packing density.** `packingDensity` is defined as a supremum, so the upper density of that union is at most the packing density of the closed unit ball.
5. **Applying the hypothesis.** Applied to K, the hypothesis says the packing density of the closed unit ball is at most that of K. Chaining steps 1 to 5 gives the Result.

## Why the hypothesis is needed
The Result says every convex body packs at least as densely as every equal-ball arrangement. A direct proof would need, for every convex body K, packings of K at least as dense as every ball arrangement, including the densest ones. Mathlib has no upper bound on the density of ball arrangements: Kepler's bound π/√18 is not available, and neither is any weaker one. Without a theorem comparing the ball to arbitrary bodies, the inequality cannot be reached, and Ulam's conjecture is exactly that comparison. The rest of the argument handles the change of scale, turns arbitrary center sets into packings, and identifies interiors and unions.

```lean
/-- For every convex body `K`, every radius `r > 0` and every set `C` of centers
pairwise at distance at least `2r`, the union of the closed `r`-balls around `C`
has upper density at most the maximal packing density of `K`. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K → ∀ r : ℝ, 0 < r → ∀ C : Set E3,
    C.Pairwise (fun c d => 2 * r ≤ dist c d) →
    upperDensity (⋃ c ∈ C, Metric.closedBall c r) ≤ packingDensity K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as Result: for every convex body K, every r > 0 and every set of centers at pairwise distance at least 2r, the upper density of the union of closed r-balls is at most packingDensity K. It doesn't add anything beyond that.
- **From wild: no, it's a restatement.** For the ball, rotations don't matter, so the packing density of the closed unit ball is the supremum over translated arrangements of unit balls with disjoint interiors. With the scaling lemma that is the same as the supremum over equal-ball arrangements at any radius. So "every equal-ball arrangement has density ≤ packingDensity K for every K" is Hypothesis written out. The two are equivalent; the reverse direction is the supremum over arrangements plus scaling. The proof adds only bookkeeping: change of scale, turning center sets into identity-motion packings, and matching interiors and unions. None of this uses the conjecture in a non-trivial way.
- **The "why the hypothesis is needed" section supports this.** It says the Result can't be reached without comparing the ball to every body, which is just admitting that Result is Ulam's comparison. Also, the reason it gives (Mathlib lacks Kepler's bound) is a library limitation, not a mathematical one. Mathematically, Result is "every convex body packs at least as densely as π/√18": Hales gives the supremum over ball arrangements as π/√18, so this is the conjecture's own standard "if true" consequence. Wikipedia describes Ulam's conjecture as equivalent to that statement.
- **Novelty: known.** It is the textbook reformulation, Ulam combined with Kepler–Hales, listed in the entry's own "If true" line. There's nothing new here; not worth keeping.

Sources:
- [Ulam's packing conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture)
- [Packing density (Wikipedia)](https://en.wikipedia.org/wiki/Packing_density)
- [Basic Understanding of Condensed Phases of Matter via Packing Models (arXiv 1805.04468)](https://arxiv.org/pdf/1805.04468)
- [A packing pessimization problem (n-Category Café)](https://golem.ph.utexas.edu/category/2014/09/a_packing_pessimization_proble.html)
