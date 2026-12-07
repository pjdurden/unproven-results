# Under Ulam's conjecture, any convex body can be packed nearly as densely as any given unit-ball packing

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [049-under-ulam-s-conjecture-any-convex-body-can-be-packed-nearly-try2.lean](049-under-ulam-s-conjecture-any-convex-body-can-be-packed-nearly-try2.lean)

## Result
Assume Ulam's conjecture. Take any convex body K in ℝ³ and any packing P of unit balls. Then for every threshold t below the upper density of P, there is a packing Q of congruent copies of K whose upper density is above t. Put another way, any density reached by some ball packing can be approached as closely as we like by a packing of any convex body. This holds even for long thin needles, flat plates and lopsided bodies.

## How it follows from the hypothesis
1. A given packing P of the unit ball has upper density at most the ball's maximal packing density. This holds because the maximal density is a supremum over all packings (`le_iSup₂`).
2. From t < upperDensity(P) ≤ packingDensity(ball), and Ulam's conjecture applied to K, we get t < packingDensity(K).
3. packingDensity(K) is a double supremum, first over sets of rigid motions Q and then over proofs that Q is a packing. A value t strictly below a supremum in a complete linear order lies strictly below one of its terms (`lt_iSup_iff`, used twice). This gives a packing Q of K with t < upperDensity(Q).
4. Conversely, if the Result holds, every ball packing's density is a limit of densities reached by K-packings (`le_of_forall_lt`). So the ball's packing density is at most K's (`iSup₂_le`), which is the hypothesis. The Result is therefore equivalent to Ulam's conjecture.

## Why the hypothesis is needed
The Result turns any ball packing into an almost equally good packing of an arbitrary convex body. Without the conjecture, nothing stops some convex body from having a maximal packing density below that of the ball. In that case, ball packings whose density lies above that body's maximum could not be approached, and the Result would fail. The `reverse` theorem shows this formally: the Result implies the Hypothesis. So no proof of the Result can avoid the wild content.

```lean
/-- Every convex body can be packed with upper density exceeding any threshold
that is beaten by some packing of unit balls. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K →
    ∀ P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3),
      IsPacking (Metric.closedBall (0 : E3) 1) P →
      ∀ t : ENNReal,
        t < upperDensity (⋃ p ∈ P, rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2) →
        ∃ Q : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3), IsPacking K Q ∧
          t < upperDensity (⋃ p ∈ Q, rigidCopy K p.1 p.2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result: for any convex body K, any unit-ball packing P and any t below P's upper density, some K-packing Q has upper density above t. The "If true" line about π/√18 is not part of Result, and the English doesn't claim it, so nothing extra is asserted.
- **Not from the wild part. Result just restates the Hypothesis.** By the writeup's own step 4, Result is equivalent to the Hypothesis. Both directions only unfold the definition of `packingDensity` as a double supremum: `le_iSup₂` and `lt_iSup_iff` one way, `le_of_forall_lt` and `iSup₂_le` the other. In a complete lattice, "sup A ≤ sup B" is the same statement as "every element below some member of A is below some member of B". So Result is Ulam's conjecture with the `⨆` written out. It uses no packing geometry, convexity or Kepler bound, and it gives no new consequence. The "reverse" theorem doesn't make it deep. It confirms that Result is the hypothesis in different notation. Reject.
- **Modelling side notes (don't affect the verdict).** `rigidCopy` allows any linear isometry, but `IsPacking` restricts to det = 1. Density is the limsup over origin-centred balls. Neither choice adds anything.
- **Novelty.** The literature already treats "ball has the smallest optimal packing density" and "every convex body packs at least as densely as balls" (≥ π/√18 via Kepler) as the same statement. The ε-approximation form is the standard sup-characterisation of the same thing. Searched: "Ulam's packing conjecture ball worst packing convex body equivalent formulation".
  - [Wikipedia: Ulam's packing conjecture](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture)
  - [Kallus, "The 3-ball is a local pessimum for packing" (arXiv:1212.2551)](https://arxiv.org/abs/1212.2551v3)
  - [Baez, "A packing pessimization problem" (n-Category Café, 2014)](https://golem.ph.utexas.edu/category/2014/09/a_packing_pessimization_proble.html)
