# Every convex body in space has a packing covering more than 70% of space

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [049-every-convex-body-in-space-has-a-packing-covering-more-than-try2.lean](049-every-convex-body-in-space-has-a-packing-covering-more-than-try2.lean)

## Result

Every convex body K in ℝ³ has a packing by rigid copies of K (rotations allowed) whose upper density is strictly greater than 7/10. The statement is about one specific packing, not about a supremum over packings. Without the hypothesis, the known lower bounds for the packing density of an arbitrary convex body in ℝ³ are well below 0.7.

## How it follows from the hypothesis

1. **Lattice points.** Take the points √2·n, where n ∈ ℤ³ has an even coordinate sum (`ptE`). Two distinct such points are at least 2 apart, because a nonzero integer vector with even coordinate sum has squared length at least 2 (`fcc_two_le_sumsq`, `fcc_dist_ptE`, `fcc_two_le_dist`).
2. **These points give a packing of the unit ball.** Put a unit ball at each lattice point, using the identity rotation, which has determinant 1. The interiors are open unit balls whose centers are at least 2 apart, so they are pairwise disjoint (`fcc_rigidCopy_one`, `fcc_isPacking`).
3. **The box covering.** Let B be the half-open box [0,√2)×[0,√2)×[0,2√2), which has volume 4√2.
   - Every point x lies in some lattice point plus B. That lattice point is built from the floors of the coordinates of x, with a parity correction on the third coordinate (`fcc_exists_cell`).
   - Every point of B has norm at most 4 (`fcc_vol_boxB`, `fcc_norm_le_of_mem_boxB`).
4. **Counting in a large ball.** Fix R and let S be the set of lattice points of norm less than R−1.
   - The ball of radius R−5 is covered by the translates of B at the points of S, so its volume is at most |S|·4√2.
   - The open unit balls around the points of S are disjoint and lie inside U ∩ B_R, where U is the union of the packing. So |S|·4π/3 is at most vol(U ∩ B_R).
   - Ball volumes come from Mathlib's Gamma-function formula, which gives r³·4π/3 here.
5. **The density estimate.** Combine step 4 with π > 3, √2 < 1.41422 and R ≥ 5000. This gives vol(U ∩ B_R)/vol(B_R) ≥ 0.701. So the limsup that defines the upper density is at least 0.701, and the ball's maximal packing density is strictly above 7/10 (`fcc_ratio_bound`, `fcc_density`, `fcc_ball_lt`).
6. **Using the hypothesis.** The hypothesis gives packingDensity(ball) ≤ packingDensity(K), so 7/10 < packingDensity(K). A number strictly below a supremum is exceeded by some term of it. So some single packing P of K has upper density above 7/10 (`main`).

## Why the hypothesis is needed

The packing above is built only for the ball. The only link in the argument between the ball and a general convex body K, such as a tetrahedron, a thin slab or a lopsided body, is Ulam's conjecture.

The unconditional methods for arbitrary convex bodies in ℝ³ give much smaller constants. One such method reduces to the difference body using Rogers–Shephard and then applies Minkowski–Hlawka type lattice bounds, which gives roughly 0.12. None of these methods reaches 0.7. So the claim that every convex body has a single packing covering more than 70% of space rests entirely on the ball being the worst case.

```lean
/-- Every convex body in three-space admits an actual packing by congruent copies
whose upper density exceeds 7/10. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K →
    ∃ P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3), IsPacking K P ∧
      ENNReal.ofReal (7 / 10) < upperDensity (⋃ p ∈ P, rigidCopy K p.1 p.2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The English claim agrees with Result, with one small looseness. "Covering more than 70% of space" really means the *upper* density (a limsup) is above 0.7. It does not mean a true limiting density. Result asserts the same thing, so this is borderline acceptable, and I don't count it against the match.

**Not from the wild part.** Result is the hypothesis's own "If true" consequence, with the constant weakened from π/√18 ≈ 0.7405 to 0.7. The proof does two things:
- It re-derives a known fact: the FCC lattice packing of balls has density about 0.74. This is classical (Gauss/Kepler), so it adds nothing new.
- It applies the hypothesis once, as packingDensity(ball) ≤ packingDensity(K), then unpacks the supremum.

So Result is the conjecture specialised to one known lower bound on the ball's density, i.e. a restatement or special case. It is not a nontrivial downstream consequence. All the content the hypothesis supplies is exactly the statement "the ball is the worst case." Nothing further about it is used.

The "Why the hypothesis is needed" section correctly says that unconditional bounds for general convex bodies are far below 0.7. But that only shows Result can't currently be proved without the conjecture. It doesn't make the derivation from the conjecture interesting. The 0.12 figure quoted for the Rogers–Shephard plus Minkowski–Hlawka route was not checked.

**Novelty.** The implication "Ulam's conjecture ⇒ every convex body packs at least as densely as balls, about 74%, since Kepler is solved" is stated on Wikipedia itself. The prompt's own "If true" line also states it, tagged "[theorem: conditional result known]". The Wikipedia article describes the conjecture as equivalent to saying no convex solid forces more empty space than the ball's ≈25.95%, and notes that Kepler fixes the ball's value. So it's standard folklore, not a new result.

**Verdict:** not worth keeping. It is a decorative instantiation of the hypothesis with a weakened known constant.

Source: https://en.wikipedia.org/wiki/Ulam's_packing_conjecture
