# Every convex body in three-space has packing density at least 1/125

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [049-every-convex-body-in-three-space-has-packing-density-at-leas-try2.lean](049-every-convex-body-in-three-space-has-packing-density-at-leas-try2.lean)

## Result
Every convex body K in ℝ³ (compact, convex, with nonempty interior) has packings by congruent copies with upper density at least 1/125. With the frozen definitions this reads `packingDensity K ≥ 1/125`. So no convex body is arbitrarily bad to pack, and the same explicit constant works for all of them.

## How it follows from the hypothesis
1. Take the standard orthonormal basis b₀, b₁, b₂ of ℝ³. For z ∈ ℤ³, set the centre `ctr z = Σ 3 zᵢ bᵢ`. Taking the inner product of `ctr z − ctr w` with b_j gives 3(z_j − w_j). By Cauchy–Schwarz, `‖ctr z − ctr w‖ ≥ 3` whenever z ≠ w (`ctr_sep`). So closed unit balls around different centres are disjoint (`ball_disj`).
2. Moving the unit ball by the identity rotation and the translation v gives the closed ball of radius 1 around v (`rigidCopy_ball`). So the family `latP = {(id, ctr z) : z ∈ ℤ³}` is a packing in the sense of `IsPacking`. The identity has determinant 1, and the copies are disjoint, so their interiors are disjoint too (`latP_packing`).
3. Fix m ∈ ℕ and set R = 9m + 2. There are (2m+1)³ centres `ctr z` with every |zᵢ| ≤ m, and each satisfies `‖ctr z‖ ≤ 9m` by the triangle inequality. Their unit balls therefore lie inside ball(0, R) and inside the union of the packing (`box_subset`). These balls are pairwise disjoint, so their union has measure exactly (2m+1)³ times C, where C is the volume of the closed unit ball (`vol_box`).
4. Haar scaling gives vol(ball(0,R)) ≤ vol(closedBall(0,R)) = R³·C. Since 9m + 2 ≤ 5(2m+1), we have R³ ≤ 125(2m+1)³ (`scalar_ineq`). So the packing covers at least 1/125 of ball(0, R) (`ratio_ge`).
5. The radii R = 9m + 2 are unbounded, so the bound holds frequently as R → ∞. Hence the limsup is at least 1/125. This gives upper density at least 1/125 for the ball packing, and therefore `packingDensity` of the unit ball is at least 1/125 (`ball_density_ge`).
6. Ulam's hypothesis says the packing density of the unit ball is at most that of every convex body K. Chaining this with step 5 gives `packingDensity K ≥ 1/125` (`main`).

## Why the hypothesis is needed
Steps 1 to 5 are only about the ball. A general convex body offers nothing to start from: it may be lopsided, have no symmetry, and have unknown shape and volume. Proving a uniform positive lower bound for every such K without the hypothesis would take a separate argument. One route is to combine volume estimates for the difference body K − K with an existence theorem for dense lattice packings of symmetric bodies. Mathlib has neither. Here the hypothesis is the only bridge: it transfers one explicit, hand-built ball packing to every convex body at once, with the same constant.

```lean
/-- Every convex body in three-space admits packings by congruent copies
of upper density at least 1/125. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K → (1 / 125 : ENNReal) ≤ packingDensity K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The English claim and the Lean `Result` say the same thing: every compact convex K in ℝ³ with nonempty interior has `packingDensity K ≥ 1/125`. The English claims nothing more.

**From wild.** No. The result is weak, already known mathematics, and the hypothesis only does a trivial transfer.
- The derivation builds a deliberately sparse ball packing: unit balls centred on the lattice 3ℤ³, density about 0.155. It shows that packing has density at least 1/125, then uses Ulam's inequality once to carry that number over to K. The conjecture's real content, that the ball is the worst body with optimum π/√18 ≈ 0.7405, is never used. Only the fact that the ball has some positive density is used, and that is trivial.
- `Result` also holds with no hypothesis at all, by textbook arguments:
  - **John's theorem.** It gives an ellipsoid E with E ⊂ K ⊂ c + 3E. Pack copies of 3E by an affine image of the face-centred cubic (FCC) ball lattice, with density π/√18, using translations only. Put a translate of K inside each copy of 3E. The density is at least vol(K)/vol(3E)·π/√18 ≥ (1/27)(0.74) ≈ 0.027, which is more than 1/125 = 0.008.
  - **Rogers–Shephard plus Minkowski–Hlawka.** vol(K−K) ≤ 20·vol(K), and centrally symmetric bodies have lattice packings with density at least ζ(3)/4 ≈ 0.30. Together these give a lattice packing of K with density about 8/20 · 0.30 ≈ 0.12.
  - **Known bounds.** Smith (2005) proved every centrally symmetric convex body in ℝ³ has a lattice packing with density at least 0.53835.
- The write-up's "Why the hypothesis is needed" section only says Mathlib lacks these tools. That is a formalisation gap, not a mathematical one.
- The hypothesis is applied in one instantiated step, ball ≤ K, to a crude bound. That is decorative use.

**Novelty.** A uniform positive lower bound on the packing density of convex bodies is classical: Minkowski–Hlawka, Rogers–Shephard, John's ellipsoid theorem, and Groemer's lower bound for the tetrahedron. 1/125 is far below the known constants.

**Searches.** One search: "lower bound packing density every convex body three dimensions Rogers-Shephard Minkowski-Hlawka lattice packing". It found Smith 2005 (0.53835 bound; the earlier Minkowski–Hlawka bound was 0.30051) and Groemer / Douglas–Hoylman on the tetrahedron. It did not return a Rogers–Shephard source; the volume inequality vol(K−K) ≤ 20·vol(K) and the John ellipsoid argument above are from standard knowledge.
- https://link.springer.com/article/10.1007/s00454-005-1178-y
- https://link.springer.com/content/pdf/10.1007/s00454-005-1178-y.pdf
- https://www.cambridge.org/core/journals/mathematika/article/density-bound-for-efficient-packings-of-3space-with-centrally-symmetric-convex-bodies/ED0A1C58F56E775139DD3C20FB850113
- https://dx.doi.org/10.1007/BF01393834
- https://arxiv.org/pdf/1008.2398

Verdict: not worth keeping.
