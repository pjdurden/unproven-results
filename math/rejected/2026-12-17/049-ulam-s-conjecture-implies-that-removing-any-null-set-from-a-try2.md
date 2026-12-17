# Ulam's conjecture implies that removing any null set from a convex body leaves it packing at least as densely as the open ball

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [049-ulam-s-conjecture-implies-that-removing-any-null-set-from-a-try2.lean](049-ulam-s-conjecture-implies-that-removing-any-null-set-from-a-try2.lean)

## Result
Take any convex body K in ℝ³ (compact, convex, with nonempty interior) and any set N of Lebesgue measure zero. Then K \ N can be packed by congruent copies at least as densely as the open unit ball can.

K \ N does not have to be convex, closed or compact. Its interior can even be empty, for example when N is the set of rational points or a dense countable union of planar cracks. The ball on the left is open, so neither side of the inequality is a convex body.

## How it follows from the hypothesis
1. A rigid motion x ↦ Ax + v is a homeomorphism of ℝ³. So the interior of a copy of a set S is the copy of the interior of S.
2. **Comparison lemma.** Suppose two conditions hold for sets S and T:
   - For every motion, the interior of the copy of T lies inside the interior of the copy of S.
   - For every packing P of S, the union of the T-copies has upper density at least that of the union of the S-copies.

   Then packingDensity S ≤ packingDensity T. The first condition makes every S-packing a T-packing. The second compares the terms of the two suprema.
3. **Open ball ≤ closed ball.** The interior of the closed unit ball is the open unit ball, and the open ball is its own interior. By step 1, copies of the two balls have the same interiors. Each open-ball copy lies inside the matching closed-ball copy, so densities can only go up. Step 2 then gives density(open ball) ≤ density(closed ball).
4. **The hypothesis.** Ulam's conjecture gives density(closed ball) ≤ density(K).
5. **Every packing of a convex body is countable.** The copies have pairwise disjoint interiors, which are nonempty open sets by step 1. Two different motions in the packing cannot give the same copy, because then that copy's interior would have to be disjoint from itself. ℝ³ is separable, so the packing is countable.
6. **A rigid image of N is null.** The motion is differentiable, and a differentiable map sends Haar-null sets to null sets. By step 5, the union of all the moved copies of N is a countable union of null sets, so it is null.
7. **Density(K) ≤ density(K \ N).** Removing N can only shrink interiors, so every packing of K is also a packing of K \ N. Inside each ball of radius R, the union of the K-copies is covered by the union of the (K \ N)-copies together with the null set from step 6. So the volume ratios, and therefore their limsups, can only go up. Step 2 then applies.
8. Chaining steps 3, 4 and 7 gives the Result.

## Why the hypothesis is needed
Take N = ∅ in the Result. This gives density(open ball) ≤ density(K) for every convex body K. Apply the argument of step 7 to the open ball, which is convex and has a null boundary. It shows that the open and closed balls have the same packing density. So the Result implies Ulam's conjecture, and proving the Result without the hypothesis would settle that open problem.

The Result goes strictly beyond Ulam's conjecture: it covers sets with null defects that need not be convex, closed or compact. The new content is the measure-theoretic argument of steps 5 to 7, namely that packings are countable and that removing a null set cannot lower the density.

```lean
/-- Removing any Lebesgue-null set from a convex body in three-space leaves a set
whose maximal packing density is at least that of the open unit ball. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K → ∀ N : Set E3, MeasureTheory.volume N = 0 →
    packingDensity (Metric.ball (0 : E3) 1) ≤ packingDensity (K \ N)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English matches the Lean Result: any convex body K, any null set N, and density(open unit ball) ≤ density(K \ N). One side remark is false under these definitions. The submission says the Result "goes strictly beyond" Ulam's conjecture, but by its own "why needed" argument the two are equivalent. That remark doesn't change the claim itself, so I still answer YES.
- **Restatement, not a consequence.** Take N = ∅. With the open and closed balls having the same density (step 7 applied to the ball), the Result becomes exactly the Hypothesis. So the Result is just Ulam's conjecture, plus open-ball/closed-ball bookkeeping and the routine fact that removing a null set can't lower the density. The submission concedes this equivalence. All of the "wild" content comes from the Hypothesis used once, unchanged. The new parts (packings are countable, rigid images of null sets are null) are textbook measure theory. Under the rules this is a restatement, so the answer is NO.
- **The extension is empty because of the definitions.** IsPacking only asks for disjoint interiors. If N is dense, for example the rational points, then K \ N has empty interior. Every set of motions then counts as a packing, including uncountable ones that overlap. Their union covers almost all of space, so packingDensity(K \ N) = 1 with no conjecture needed. The "non-convex, empty-interior" cases the write-up highlights are therefore true trivially, as a side effect of the definitions, not because of Ulam.
- **Novelty.** I ran one search: "Ulam packing conjecture null set removed convex body packing density open ball". It found only the standard conjecture and Kallus's local result that the ball is locally worst in 3D. Nothing covers this null-set or open-ball variant, but only because it is an obvious, uninteresting reformulation. Sources: [Wikipedia: Ulam's packing conjecture](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture), [Kallus, arXiv 1212.2551](https://arxiv.org/abs/1212.2551v3), [Kallus–Nazarov, "Pessimal packing shapes", arXiv 1305.0289](https://arxiv.org/pdf/1305.0289), [Packing density (Wikipedia)](https://en.wikipedia.org/wiki/Packing_density).
- **Verdict.** Not worth keeping.
