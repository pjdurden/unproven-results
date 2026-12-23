# Under Ulam's conjecture, no sphere packing beats the best packing of any bounded convex set

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [049-under-ulam-s-conjecture-no-sphere-packing-beats-the-best-pac-try2.lean](049-under-ulam-s-conjecture-no-sphere-packing-beats-the-best-pac-try2.lean)

## Result
Take any arrangement of closed unit balls in ℝ³ whose centers are pairwise at least 2 apart. Take any bounded convex set L with nonempty interior. L does not have to be closed, so open and half-open convex sets are allowed. Then the upper density of the arrangement is at most the maximal packing density of L.

## How it follows from the hypothesis
1. **Sphere arrangements are packings of the unit ball.** Let C be the set of centers. Pair each center c with the identity rotation to get the motion (id, c).
   - The copy of the unit ball under (id, c) is the closed unit ball around c (`rigidCopy_refl_ball`).
   - The identity has determinant 1.
   - The interior of a closed ball is the open ball. Open unit balls whose centers are at least 2 apart are disjoint, by the triangle inequality (`disjoint_interior_closedBall`).
   
   So these motions form a packing of the unit ball, and their union is exactly the arrangement. The arrangement's upper density is therefore at most the packing density of the unit ball (`upperDensity_ballUnion_le`).
2. **The closure of L is a convex body.** It is convex. It is compact, because L is bounded and ℝ³ is proper. Its interior contains the interior of L, so it is nonempty.
3. **Apply the hypothesis to the closure of L.** This bounds the ball's packing density by the packing density of the closure of L.
4. **Dropping the boundary costs nothing** (`packingDensity_closure_le`). Fix a packing P of the closure of L.
   - The same motions pack L, because each copy of L sits inside the matching copy of its closure.
   - The copies' interiors are open, nonempty and pairwise disjoint. Since ℝ³ is separable, P is countable.
   - Each motion is a homeomorphism. So each copy of the closure of L is the closure of the matching copy of L, and it lies inside that copy of L together with its frontier.
   - The frontier of a convex set has Lebesgue measure zero, and P is countable, so the union of all these frontiers has measure zero.
   - So inside every ball B(0,R), the closure's copies cover no more volume than L's copies. Divide by the volume of the ball, take the limsup, then take the supremum over packings.
5. Chain steps 1, 3 and 4.

## Why the hypothesis is needed
Without it, nothing connects sphere arrangements to the packings of an arbitrary convex shape. Apply the Result to a closed L and to sphere arrangements whose density comes close to the ball's packing density. What comes out is exactly the statement that no convex body packs worse than the ball. That is Ulam's open conjecture, so the Result cannot be proved without it.

Step 4 is what extends the conjecture from compact bodies to sets that are not closed. Step 1 is what turns it into a bound on every sphere arrangement, not just the optimal one.

```lean
/-- The union of the closed unit balls centred at the points of `C`. -/
def ballUnion (C : Set E3) : Set E3 := ⋃ c ∈ C, Metric.closedBall c 1

/-- Every arrangement of unit balls with centres at mutual distance at least 2 has upper
density at most the maximal packing density of any bounded convex set with nonempty
interior (closed or not). -/
def Result : Prop :=
  ∀ C : Set E3, C.Pairwise (fun x y => 2 ≤ dist x y) →
  ∀ L : Set E3, Convex ℝ L → Bornology.IsBounded L → (interior L).Nonempty →
    upperDensity (ballUnion C) ≤ packingDensity L
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says what `Result` says. Centres pairwise ≥ 2 apart, closed unit balls, any bounded convex L with nonempty interior, closed or not: the upper density of the ball union is at most packingDensity L. The headline "no sphere packing beats the best packing of any bounded convex set" fits that, and nothing extra is claimed.
- **FROM_WILD = NO: Result restates the hypothesis.**
  - Result implies Hypothesis directly. Every convex body is a valid L. And every packing of the closed unit ball is just a family of unit balls with centres ≥ 2 apart, because rotating a ball centred at the origin changes nothing. Pairwise disjoint open unit balls force centres ≥ 2 apart (apart from repeated motions with the same centre, which give the same union). So the supremum over ball arrangements is exactly packingDensity(closedBall 0 1).
  - Hypothesis implies Result through three standard steps: rewrite sphere arrangements as packings of the ball (definitional), take the closure of L, and drop the boundary because the frontier of a convex set has measure zero.
  - So Result is equivalent to Hypothesis plus routine measure theory. The "Why the hypothesis is needed" section admits this: applying Result to a closed L gives back exactly Ulam's conjecture.
  - The only additions are allowing non-closed L and stating the bound for each arrangement rather than for the supremum. Both are bookkeeping, not consequences of the wild part. This is a reformulation, not a downstream result.
- **NOVELTY = KNOWN, as a trivial reformulation.** Wikipedia already states the conjecture as "the ball has the lowest optimal packing density of any convex solid." Together with the Kepler density π/√18, that is exactly this statement. The non-closed extension does not show up in any source because it is a routine measure-zero-boundary remark, not because it is new.
- **Search:** "Ulam's packing conjecture convex body packing density ball pi/sqrt(18) non-closed convex sets". Main hits were Wikipedia and Kallus, "The 3-ball is a local pessimum for packing" (arXiv:1212.2551), which proves only a local version. The search tool's summary also claimed π/√18 is the lattice density "not the same as" the Kepler optimum. That is wrong: in 3D the optimal lattice and general packing densities are both π/√18.
- **Verdict: don't keep.** It is a definitional repackaging of the open conjecture with no mathematical content of its own.

Sources:
- [Ulam's packing conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture)
- [Kallus, The 3-ball is a local pessimum for packing (arXiv:1212.2551)](https://arxiv.org/abs/1212.2551v3)
- [Packing density (Wikipedia)](https://en.wikipedia.org/wiki/Packing_density)
