# Ulam's conjecture extends to measurable pieces of convex bodies, including non-convex ones

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [049-ulam-s-conjecture-extends-to-measurable-pieces-of-convex-bod-try2.lean](049-ulam-s-conjecture-extends-to-measurable-pieces-of-convex-bod-try2.lean)

## Result
Let K be a convex body in ℝ³ and let L ⊆ K be any measurable subset. L does not have to be convex, connected or symmetric. If the hypothesis holds, L can be packed by congruent copies with density at least

  δ(ball) · vol(L) / vol(K),

where δ(ball) is the maximal packing density of the ball. The Lean statement avoids division and reads δ(ball) · vol L ≤ δ(L) · vol K.

So if the ball is the worst packer among convex shapes, every shape that fills a fixed fraction of some convex body also gets a lower bound. Examples include a cube with tunnels drilled through it, a solid torus inside its convex hull, and a body with cavities. Compared with the ball, the bound loses exactly the fraction of the body that is missing. Setting L = K gives back the hypothesis, so the result is equivalent to Ulam's conjecture (`reverse` below).

## How it follows from the hypothesis
1. **Same motions, smaller sets.** Each copy of L lies inside the matching copy of K (`copy_mono`). So any packing P of K is also a packing of L, with the same det = 1 condition (`packing_mono`).
2. **Volume and convexity of copies.** A rigid motion with det = 1 keeps volume, so every copy of a set S has volume vol S (`vol_rigidCopy`). Each copy of K is convex (`copy_convex`), so its boundary has measure zero (`frontier_null`).
3. **Packings are countable.** Each copy of K has a nonempty open interior, and these interiors are pairwise disjoint. Since ℝ³ is separable, P is countable (`packing_countable`).
4. **Comparison inside one window (`stepA`).** Choose D with K ⊆ closedBall 0 D. For a radius R, let Q be the set of K-copies that meet ball(0, R).
   - The part of the K-packing inside ball(0, R) is covered by the copies in Q, so its volume is at most Σ over Q of vol K.
   - The L-copies in Q can only overlap on boundaries of K-copies, which have measure zero by step 2. So their union has volume exactly Σ over Q of vol L.
   - That union lies inside the L-packing intersected with ball(0, R + 2D).
   - Together this gives vol(U_K ∩ B_R) · vol L ≤ vol(U_L ∩ B_{R+2D}) · vol K.
5. **Passing to the limsup (`limsup_transfer`).** Divide by vol B_R and use vol B_r = r³ · vol B_1 together with ((R+2D)/R)³ → 1. For every q > 1 the inequality then holds eventually, with an extra factor q on the right. Shifting R by 2D does not increase a limsup (`limsup_shift_le`). Letting q → 1 gives upperDensity(U_K) · vol L ≤ upperDensity(U_L) · vol K (`ud_transfer`).
6. **Supremum over packings (`density_transfer`).** Taking the supremum over all packings of K gives δ(K) · vol L ≤ δ(L) · vol K.
7. **Using the hypothesis (`main`).** The hypothesis gives δ(ball) ≤ δ(K). Combining this with step 6 proves the result.
8. **Converse (`reverse`).** Set L = K. Since 0 < vol K < ∞, vol K cancels, which leaves the hypothesis.

## Why the hypothesis is needed
Steps 1 to 6 need no assumption, but they only compare L with K: they give δ(L) ≥ δ(K) · vol L / vol K. For a general convex body K, no lower bound on δ(K) near δ(ball) is known.

The only link to the ball is step 7, and that step is the conjecture itself. Setting L = K turns the result back into Ulam's conjecture (`reverse`), so proving the result without the hypothesis would settle an open problem. For non-convex L the bound covers shapes the conjecture never mentions, but only because the conjecture is assumed for the convex body that contains them.

```lean
/-- Every measurable piece `L` of a convex body `K` in three-space packs by congruent copies
with density at least the ball's maximal packing density times `vol L / vol K`
(stated without division). -/
def Result : Prop :=
  ∀ K L : Set E3, IsConvexBody K → L ⊆ K → MeasurableSet L →
    packingDensity (Metric.closedBall (0 : E3) 1) * MeasureTheory.volume L ≤
      packingDensity L * MeasureTheory.volume K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English matches the Lean `Result`. For a convex body K and a measurable L ⊆ K, it says δ(ball)·vol L ≤ δ(L)·vol K, with no convexity assumed for L. The extra statements (L = K gives back the hypothesis, the examples with tunnels, a torus or cavities) are commentary, not added claims.
- **Not from the wild part.**
  - The proof uses the hypothesis exactly once, as the single inequality δ(ball) ≤ δ(K) in step 7.
  - Everything else (steps 1–6) is the ordinary comparison δ(L) ≥ δ(K)·vol L/vol K. It just says a smaller set inherits every packing of the larger one: same motions, boundaries of convex sets have measure zero, and a window-shift limsup argument. That is routine and needs no assumption.
  - So the Result is "the hypothesis plus an elementary lemma." It does not learn anything new from the conjecture.
  - The write-up itself says the Result is equivalent to the hypothesis (`reverse`, by setting L = K). That makes it a restatement under the rubric.
  - The "new shapes" (non-convex L) get a bound only because the conjecture is assumed for the convex body containing them. The lower bound also gets weaker in proportion to vol L/vol K, so for shapes much smaller than their hull it says little. For example, a thin solid torus inside its convex hull gets a near-trivial bound.
- **Novelty.**
  - One standard search found no paper that states this exact inequality as a corollary of Ulam's conjecture. The closest hits were about lattice packing minima and lower bounds on lattice densities, not this statement.
  - Even so, "a subset gets at least the hull's packing density times the volume ratio" is a well-known observation from packing-density arguments. Combining it with an assumed conjecture adds nothing.
- **Verdict:** not worth keeping. It is a decorative wrapper around the hypothesis, equivalent to it, plus a routine monotonicity lemma.

Sources:
- [Packing minima of convex bodies (arXiv 2601.13937)](https://arxiv.org/html/2601.13937v1)
- [Rush, A lower bound on packing density (Inventiones)](https://dx.doi.org/10.1007/BF01393834)
- [Bezdek–Connelly (Cornell PDF)](https://pi.math.cornell.edu/~connelly/pdf/10.1007_BF01903681.pdf)
- [Wikipedia: Ulam's packing conjecture](https://en.wikipedia.org/wiki/Ulam's_packing_conjecture)
