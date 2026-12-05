# Ulam's conjecture implies every convex body packs to density above 1/2

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [049-ulam-s-conjecture-implies-every-convex-body-packs-to-density-try2.lean](049-ulam-s-conjecture-implies-every-convex-body-packs-to-density-try2.lean)

## Result
If Ulam's conjecture holds, then every convex body in ℝ³ has a packing by congruent copies (rotations and translations) whose upper density is strictly greater than 1/2. In other words, the copies cover more than half of space.

## How it follows from the hypothesis
1. **The cubic packing.** Put unit balls at the centres 2z, where z runs over ℤ³ (`cen`, `cubicP`). Two different centres differ by at least 2 in some coordinate. A coordinate difference is never larger than the Euclidean distance, so the open balls are pairwise disjoint (`coord_le`, `cen_dist`, `rigid_refl`, `cubicP_packing`).
2. **Cube tiling.** The half-open cubes Q_z = ∏ [2z_i − 1, 2z_i + 1) cover ℝ³ (`mem_Q`, using floors). Each cube has volume 8 (`vol_Q`). Every point of Q_z lies within distance √3 ≤ 2 of the cube's centre (`dist_le_two`, `dist_cen_of_mem_Q`).
3. **Local comparison.** Fix a radius r and a cube Q_z that meets the ball B_r. The unit ball around 2z lies inside the packing and inside B_{r+3} (`piece_sub`). Its volume is 4π/3, which equals (π/6)·vol(Q_z). That is at least (π/6)·vol(Q_z ∩ B_r) (`piece_term`).
4. **Summing.** Countable subadditivity over the cover, then the cube-by-cube bound, then additivity over the disjoint balls (`key_bound`). Together these give (π/6)·vol(B_{R−4}) ≤ vol(U ∩ B_R), where U is the union of the packing.
5. **Numerics.** With π > 3.14 and R ≥ 1000, (π/6)((R−4)/R)³ > 0.51 (`real_ineq`). So for every large R, the ratio in the definition of `upperDensity` is at least 0.51 (`ratio_bound`). The limsup is therefore at least 0.51, which means the packing density of the ball is at least 0.51 (`ball_density`).
6. **The hypothesis.** The conjecture moves this bound from the ball to every convex body: 1/2 < 0.51 ≤ packingDensity(ball) ≤ packingDensity(K).

## Why the hypothesis is needed
Steps 1 to 5 only bound the packing density of the ball. Some separate argument is needed to turn that number into a bound for an arbitrary convex body. The general lower bound for packing any convex body that I can derive directly comes from the difference body and the Rogers–Shephard inequality. In three dimensions it gives about 0.2, well below 1/2. In this proof, Ulam's claim is what carries the ball's density over to every convex body. I have not checked whether a published result already gives a general lower bound of 1/2.

```lean
/-- Every convex body in three-space admits a packing by congruent copies
whose upper density exceeds one half. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K → (1/2 : ENNReal) < packingDensity K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** `packingDensity` is a supremum. If the supremum is above 1/2, then some packing has upper density above 1/2. So the English wording ("has a packing… whose upper density is strictly greater than 1/2") matches. The Lean code really does restrict to rotations plus translations, since it requires det = 1. "Cover more than half of space" is a loose paraphrase of *upper* density, but it doesn't claim more than the Lean statement.
- **From the wild part.** The proof does need the conjecture. Without it, nobody knows a bound above 1/2 for every convex body in ℝ³. Smith (2005) gets ≥ 0.53835, and Aliev (2022) improves this to ≥ 0.54755, but both cover only *centrally symmetric* bodies. A 2022 paper says no good bound is known for all convex bodies in 3D, and the easy one is only about 0.288. So the Result is not known on its own terms.
  - But the hypothesis is used in one trivial step: 1/2 < 0.51 ≤ δ(ball) ≤ δ(K). The Result is the conjecture with δ(ball) swapped for a weaker number. The cubic packing gives ≥ 0.51 for the ball, which is easy; Hales gives the exact value π/√18 ≈ 0.7405.
  - So the Result is a deliberately weakened copy of the conjecture's own "If true" consequence ("every convex body packs with density ≥ π/√18"). The only new work is a crude estimate for the ball, which is decorative. Answering NO.
- **Novelty.** Wikipedia and the hypothesis card already state the stronger consequence: Ulam implies every convex body packs at ≥ π/√18 > 1/2. This Result is a strictly weaker form of that, so it is known.
- **Verdict:** not worth keeping. It is a weaker restatement of the conjecture, and the only added work is an easy bound for the ball.
- **Searches:** "every convex body in R^3 packing density lower bound congruent copies 0.538 Smith".
  - Smith 2005, centrally symmetric case ≥ 0.53835: https://link.springer.com/article/10.1007/s00454-005-1178-y
  - Aliev 2022, ≥ 0.54755, also says no good bound is known for general 3D bodies: https://arxiv.org/abs/2212.14839
  - Conjecture page: https://en.wikipedia.org/wiki/Ulam's_packing_conjecture
