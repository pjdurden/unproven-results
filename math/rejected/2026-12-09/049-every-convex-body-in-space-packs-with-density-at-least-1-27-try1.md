# Every convex body in space packs with density at least 1/27

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [049-every-convex-body-in-space-packs-with-density-at-least-1-27-try1.lean](049-every-convex-body-in-space-packs-with-density-at-least-1-27-try1.lean)

## Result
Assume Ulam's conjecture. Then every convex body in ℝ³ (a compact convex set with nonempty interior) has a packing by rigid copies of upper density at least 1/27. One cubic packing of the unit ball sets a single number, and this gives a lower bound on packing density that holds for every convex body at once.

## How it follows from the hypothesis
1. Take an orthonormal triple `v₀, v₁, v₂` in ℝ³. For `t ∈ ℤ³` define the lattice point `latt t = Σ 2 tᵢ vᵢ`. Then `⟪vᵢ, latt t⟫ = 2 tᵢ`.
2. **Separation.** If `t ≠ s`, the two triples differ in some coordinate `i`. By Cauchy–Schwarz, `‖latt t − latt s‖ ≥ |2(tᵢ − sᵢ)| ≥ 2`. So distinct lattice points are at distance at least 2.
3. **Size.** If every `|tᵢ| ≤ N`, the triangle inequality gives `‖latt t‖ ≤ 6N`.
4. **A packing of the unit ball.** Put a translate of the unit ball at each lattice point, all with the identity rotation (determinant 1). The interior of the closed unit ball at `w` is the open unit ball at `w`. By step 2 these open balls are pairwise disjoint, so the copies form a packing in the sense of `IsPacking`.
5. **Counting.** Let `R = 6N + 1`. The box of `(2N+1)³` triples with `|tᵢ| ≤ N` gives disjoint open unit balls. Each lies inside the packing and, by step 3, inside `ball(0, R)`. Every unit ball has volume `V`, and `vol(ball(0,R)) = R³ V`. So the covered fraction of `ball(0,R)` is at least `(2N+1)³ / (6N+1)³`, which is at least 1/27 because `(6N+3)³ ≥ (6N+1)³`.
6. Step 5 holds for arbitrarily large `R`, so the limsup defining the upper density is at least 1/27. The packing density of the unit ball is therefore at least 1/27.
7. The hypothesis says the ball has the smallest packing density of all convex bodies. So every convex body `K` has packing density at least 1/27.

## Why the hypothesis is needed
Steps 1 to 6 are only about balls. They say nothing about a tetrahedron, a lopsided cone, or any other convex body. A uniform lower bound for all convex bodies would normally need a separate construction for each body, or a general argument for arbitrary convex bodies. Neither of those is in Mathlib. Here the ball is the only body we pack. Ulam's claim, that the ball is the worst case, is the single step that moves the bound from the ball to every convex body.

```lean
/-- Every convex body in three-space admits packings by congruent copies
whose upper density is at least 1/27. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K → ENNReal.ofReal (1 / 27) ≤ packingDensity K
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** `Result` says `ofReal (1/27) ≤ packingDensity K`. In this formalization `packingDensity K` is a supremum over all packings. A supremum of at least 1/27 does not mean that any single packing reaches upper density 1/27. The prose overclaims in two places: "has a packing by rigid copies of upper density at least 1/27" and the `Result` docstring's "admits packings … whose upper density is at least 1/27". The headline "packs with density at least 1/27" can be read either way. The gap is small, but the instruction is to answer NO when unsure.
- **FROM_WILD.** The hypothesis is used only once, as a trivial instance: "ball ≤ K", where the ball's value comes from a weak cubic packing (1/27 is far below π/√18 ≈ 0.74). The conclusion is also known without Ulam's conjecture, so it does not depend on the wild part:
  - (a) Rogers–Shephard gives vol(K−K) ≤ C(6,3)·vol(K) = 20·vol(K). The translates K+Λ form a packing exactly when the translates ½(K−K)+Λ do. So δ_T(K) ≥ (8/20)·δ_L(½(K−K)).
  - (b) For a centrally symmetric body in ℝ³, Minkowski–Hlawka gives lattice density at least ζ(3)/4 ≈ 0.30. Combined with (a), every convex body in ℝ³ has packing density at least about 0.12, which beats 1/27 ≈ 0.037.
  - Even the crude John-ellipsoid / box argument gives a constant bound of the same kind.
  
  So the Result is a much weaker form of a known unconditional theorem. Ulam's conjecture is not what makes it true; it only lets the proof avoid formalizing Rogers–Shephard or Minkowski–Hlawka in Mathlib. That makes the conjecture a convenience here, not the mathematical source of the result.
- **NOVELTY.** Constant lower bounds on the packing density of every convex body are classical: Minkowski–Hlawka, and Rogers–Shephard to pass to non-symmetric bodies. A recent paper on bounds for arbitrary norms uses the same Rogers–Shephard reduction for non-symmetric bodies. Searched "lower bound packing density every convex body three dimensions Rogers-Shephard difference body Minkowski-Hlawka". The search found no paper stating the 3-D constant, but the bound follows directly from those classical results.
- **Verdict: not worth keeping.** It is a decorative use of the conjecture to get a trivially weak bound that is already known to hold unconditionally.

Sources:
- [Lower bounds for sphere packing in arbitrary norms (arXiv 2406.07479)](https://arxiv.org/abs/2406.07479)
- [Ulam's packing conjecture – Wikipedia](https://en.wikipedia.org/wiki/Ulam's_packing_conjecture)
