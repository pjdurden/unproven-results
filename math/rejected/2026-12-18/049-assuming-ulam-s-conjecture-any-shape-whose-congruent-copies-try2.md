# Assuming Ulam's conjecture, any shape whose congruent copies assemble into a convex body packs at least as densely as the ball

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [049-assuming-ulam-s-conjecture-any-shape-whose-congruent-copies-try2.lean](049-assuming-ulam-s-conjecture-any-shape-whose-congruent-copies-try2.lean)

## Result
Let S be any subset of three-space, convex or not. Suppose some packing of congruent copies of S (orientation-preserving rigid motions, pairwise disjoint interiors) has a convex body K as its exact union. Then the maximal packing density of S is at least that of the unit ball.

So the conjecture also covers non-convex shapes, for example an L-shaped or twisted block, provided enough congruent copies of it fill out some convex solid exactly.

## How it follows from the hypothesis
1. (`rigidCopy_comp`, `rigidCopy_compPair`) First apply the motion q = (A, w) and then p = (B, v). The result is the single rigid motion `compPair p q = (A.trans B, B w + v)`. (`det_trans`) Its determinant is det B · det A, so composing two orientation-preserving motions gives another one.
2. (`disjoint_interior_rigidCopy`) A rigid motion is a homeomorphism. It therefore sends interiors to interiors and keeps disjoint interiors disjoint.
3. (`packingDensity_le_of_assembles`) Let Q be a packing of S whose union is K, and let P be any packing of K. Then P' = {compPair p q : p ∈ P, q ∈ Q} is a packing of S:
   - Two pieces that share the same p are images of disjoint-interior pieces of Q under one motion, so step 2 applies.
   - Two pieces with different p lie inside different copies of K, and those copies have disjoint interiors.
4. The union of P' equals the union of P, because each copy of K is exactly the union of its pieces. So every packing density reachable with K is also reachable with S, and δ(K) ≤ δ(S).
5. (`main`) The hypothesis gives δ(ball) ≤ δ(K). Combined with step 4, δ(ball) ≤ δ(S).
6. (`reverse`) The converse also holds. A convex body K assembles into itself using the identity motion alone, so the Result implies the Hypothesis.

## Why the hypothesis is needed
The Result includes the case where S is itself a convex body, using the identity motion. In that case it says the ball is the worst packer among all convex bodies, which is Ulam's open conjecture; `reverse` proves this formally. Without the hypothesis there is no known way to bound δ(S) from below by δ(ball) for a general S. The dissection argument only moves the bound from K to S. It cannot produce the bound for K, and that bound is exactly what the conjecture supplies.

```lean
/-- `S` assembles into `K`: some packing by congruent copies of `S` has union exactly `K`. -/
def AssemblesInto (S K : Set E3) : Prop :=
  ∃ Q : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3), IsPacking S Q ∧ (⋃ q ∈ Q, rigidCopy S q.1 q.2) = K

/-- Any shape whose congruent copies assemble exactly into some convex body
packs at least as densely as the unit ball. -/
def Result : Prop :=
  ∀ S K : Set E3, IsConvexBody K → AssemblesInto S K →
    packingDensity (Metric.closedBall (0 : E3) 1) ≤ packingDensity S
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES: **Match.** The English claim and the Lean Result agree. S can be any subset of three-space. The assumption is an orientation-preserving packing of S whose union is exactly a convex body K. The conclusion is δ(ball) ≤ δ(S). The English adds nothing beyond that.

**From wild: NO, because the Result is just the hypothesis restated.** The proof itself shows the Result is equivalent to the Hypothesis: `reverse` derives Ulam's conjecture back from the Result by taking S = K with the identity motion. So the Result is Ulam's conjecture plus one routine fact: if copies of S assemble into K, then δ(S) ≥ δ(K). You get that by refining any packing of K into a packing of S. That fact is folklore. Packing density can only go up when a tile is cut into pieces that reassemble it. The only extra content is that the conjecture's bound passes to non-convex pieces of a convex body. That is a cosmetic widening, not a real use of the wild hypothesis. The equivalence makes it a restatement, and the rules say to answer NO in that case.

There is also a modelling detail. The Lean `upperDensity` is a limsup over balls around the origin, and `packingDensity` is a supremum over packings. With those definitions the refinement inequality is immediate. Nothing in the proof touches what makes Ulam's conjecture hard.

**Novelty.** I ran one search, for Ulam's conjecture together with non-convex shapes that assemble into a convex body. It found no explicit statement of this extension. It did find the standard material: the Wikipedia page, Kallus's papers on pessimal packing shapes and on the ball being a local pessimum, and work on packing non-convex particles. Because the dissection argument is so routine, the fact that it isn't written down anywhere doesn't make it worth anything.

**Verdict:** not worth keeping. It is Ulam's conjecture restated with a trivial dissection lemma added.

Sources:
- [Ulam's packing conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture)
- [Kallus, Pessimal packing shapes (arXiv:1305.0289)](https://arxiv.org/pdf/1305.0289)
- [Kallus, The 3-ball is a local pessimum for packing (arXiv:1212.2551)](https://arxiv.org/pdf/1212.2551)
- [Dense Regular Packings of Irregular Non-Convex Particles (arXiv:1107.0603)](https://arxiv.org/pdf/1107.0603)
