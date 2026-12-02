# Ulam's conjecture implies large balls hold congruent copies of any convex body at the ball's packing density

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [049-ulam-s-conjecture-implies-large-balls-hold-congruent-copies-try2.lean](049-ulam-s-conjecture-implies-large-balls-hold-congruent-copies-try2.lean)

## Result
Let K be any convex body in ℝ³, let D be its diameter, and let c be any number below the maximal packing density of the unit ball. Then for arbitrarily large R there is a family F of congruent copies of K such that:
- each copy is placed by an orientation-preserving rigid motion;
- the copies have pairwise disjoint interiors;
- every copy lies in the closed ball of radius R + D about the origin;
- the copies together have volume at least c · vol(B_R).

So a large ball can be filled with copies of K at the ball's own packing density, apart from a boundary layer of width diam K. This holds for every K, including irregular and non-symmetric bodies.

## How it follows from the hypothesis
1. Apply Ulam's conjecture to K. This gives c < δ(ball) ≤ δ(K).
2. δ(K) is a supremum over packings, so unfolding it gives a packing P of K with upper density greater than c.
3. Upper density is a limsup. Because c is below it, the ratio vol(U ∩ B_R)/vol(B_R) is greater than c for arbitrarily large R, where U is the union of the copies in P. Fix one such R ≥ R₀.
4. In ENNReal, c < a/b implies c·b ≤ a. So c·vol(B_R) ≤ vol(U ∩ B_R).
5. Let F be the members of P whose copy meets the open ball B_R. F is still a packing: it keeps the determinant condition, and pairwise disjointness carries over to subsets.
6. Each copy in F lies in the closed ball of radius R + diam K. To see this, take a point y of the copy inside B_R and any point x of the copy. The motion is an isometry, so dist(x, y) ≤ diam K, and the triangle inequality bounds |x|.
7. U ∩ B_R is contained in the union of the copies in F. By monotonicity of volume, c·vol(B_R) ≤ vol(⋃F).

## Why the hypothesis is needed
Without the hypothesis, nothing guarantees that an arbitrary convex body, in particular a non-centrally-symmetric one, packs nearly as densely as balls do. The lower bounds proven for every convex body in ℝ³ are far below the ball's density. Result asks, for every K at once, for local configurations with c arbitrarily close to δ(ball) ≈ 0.74. Ulam's conjecture is what supplies a global packing of K at that density (step 1). The remaining steps turn that limsup statement into concrete configurations inside bounded containers.

```lean
/-- For every convex body `K` and every `c` below the packing density of the
unit ball, arbitrarily large balls `B_R` contain a family of congruent copies of
`K` with disjoint interiors, all inside the ball of radius `R + diam K`, filling
volume at least `c · vol(B_R)`. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K →
    ∀ c : ENNReal, c < packingDensity (Metric.closedBall (0 : E3) 1) →
    ∀ R₀ : ℝ, ∃ R : ℝ, R₀ ≤ R ∧ ∃ F : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3),
      IsPacking K F ∧
      (∀ p ∈ F, rigidCopy K p.1 p.2 ⊆ Metric.closedBall (0 : E3) (R + Metric.diam K)) ∧
      c * MeasureTheory.volume (Metric.ball (0 : E3) R) ≤
        MeasureTheory.volume (⋃ p ∈ F, rigidCopy K p.1 p.2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. Match.** The English body matches Result clause for clause:
- orientation-preserving motions (det = 1);
- pairwise disjoint interiors;
- every copy inside the closed ball of radius R + diam K;
- c·vol(B_R) ≤ vol(⋃F), for every c < δ(ball) and arbitrarily large R.

The title overstates slightly ("at the ball's packing density" when the result only gives c below it), but the body is exact. The "Why the hypothesis is needed" section is commentary, not a claim.

**2. From the wild part.** Result is the conjecture itself, restated as finite configurations. The derivation only unfolds a supremum and a limsup and then restricts to the copies that meet B_R. The reverse direction is the standard argument that local densities in large containers equal the packing density:
- the boundary shell of width D vanishes in relative volume as R → ∞;
- copies of a finite configuration inside B_{R+D} can be translated periodically to give a packing of all of space with density about c·(R/(R+D))³;
- that density tends to c as R grows.

So Result, for all K and all c < δ(ball), implies δ(K) ≥ δ(ball). In other words, Result is equivalent to Ulam's conjecture, so it adds no new mathematics. That makes it a restatement, which is a NO by the stated rule. Nothing about the ball beyond the value δ(ball) is used, and the open conjecture does all the work in one instantiated step.

**3. Novelty.** The content is Ulam's conjecture. The equivalence between local and global packing density is classical (Groemer; Fejes Tóth's finite-packing and container framework; Rogers, *Packing and Covering*). A search turned up nothing presenting this exact finite form as a separate result, which is expected because it is a textbook unfolding of the definition. Known sources:
- [Wikipedia: Ulam's packing conjecture](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture), which also states an equivalent "no solid leaves more empty space than balls" form
- [n-Category Café: a packing pessimization problem](https://golem.ph.utexas.edu/category/2014/09/a_packing_pessimization_proble.html)
- [Torquato, arXiv 1805.04468](https://arxiv.org/pdf/1805.04468), which says the conjecture is unproven
- [arXiv 2207.09552](https://arxiv.org/pdf/2207.09552) (lattice version)
- [arXiv 1008.2982](https://arxiv.org/pdf/1008.2982)

**Verdict:** not worth keeping. It is the hypothesis in different packaging.
