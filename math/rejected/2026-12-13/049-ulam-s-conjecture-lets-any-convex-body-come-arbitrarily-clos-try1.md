# Ulam's conjecture lets any convex body come arbitrarily close to any ball packing density

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [049-ulam-s-conjecture-lets-any-convex-body-come-arbitrarily-clos-try1.lean](049-ulam-s-conjecture-lets-any-convex-body-come-arbitrarily-clos-try1.lean)

## Result
Take any convex body K in ℝ³ and any packing P of congruent unit balls. Suppose a is any number strictly below the upper density of P. Then K has a packing Q by congruent copies (rotations and translations) whose upper density is strictly greater than a.

Put another way, for any convex body K, no packing of unit balls is ever strictly denser than the best packings of K. This holds even when nobody knows the ball packing's density or the value of K's packing density.

## How it follows from the hypothesis
1. P is a packing of the unit ball, so its upper density is at most the supremum over all such packings. That supremum is `packingDensity (closedBall 0 1)`.
2. The hypothesis applied to K gives `packingDensity (closedBall 0 1) ≤ packingDensity K`.
3. Combining steps 1 and 2 with `a < upperDensity P` gives `a < packingDensity K`.
4. `packingDensity K` is an iterated supremum in the complete linear order `ENNReal`. Unfolding it and applying `lt_iSup_iff` twice gives a set Q with `IsPacking K Q` and `a < upperDensity (⋃ Q)`.
5. Converse: suppose the Result holds. Fix a convex body K and a ball packing P. Every a below P's density is then below the density of some packing of K, which is at most `packingDensity K`. By `le_of_forall_lt`, P's density is at most `packingDensity K`. Taking the supremum over P with `iSup₂_le` gives the Hypothesis back. So the Result is equivalent to Ulam's conjecture.

## Why the hypothesis is needed
The Result is equivalent to the Hypothesis (step 5). So proving it directly would prove Ulam's packing conjecture, which is open. The argument itself only uses supremum bookkeeping. All of the geometric content comes from the comparison `packingDensity ball ≤ packingDensity K`, and nothing in Mathlib supplies that.

```lean
/-- Transfer principle: every density reachable by a unit-ball packing can be
approached from above-below by packings of any convex body. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K →
    ∀ P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3), IsPacking (Metric.closedBall (0 : E3) 1) P →
    ∀ a : ENNReal,
      a < upperDensity (⋃ p ∈ P, rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2) →
      ∃ Q : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3),
        IsPacking K Q ∧ a < upperDensity (⋃ q ∈ Q, rigidCopy K q.1 q.2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. It's the hypothesis restated, which the write-up admits in step 5.

- **Match.** The body of the English matches the Lean Result: if a is below the upper density of some ball packing P, then K has a packing Q with upper density above a. Two pieces of wording are loose but don't change the claim. The headline says "come arbitrarily close to," when the result actually gives a packing of K that beats any a below P's density. The Lean docstring says "approached from above-below," which doesn't mean anything. Neither one claims more than the Result proves.
- **From the wild part.** The Result is just `packingDensity ball ≤ packingDensity K` with the supremums unfolded. It holds exactly when the Hypothesis holds, using only `lt_iSup_iff`, `le_of_forall_lt` and `iSup₂_le`, and the proof adds no geometry. Being an exact restatement counts as NO by the rules given. The Lean version also doesn't use the known ball value π/√18 (Kepler/Hales), so the "If true" consequence is never derived either.
- **Novelty.** Wikipedia already states the conjecture in this form: no convex body has a lower optimal packing density than the ball, so every convex body can be packed at least as densely as balls ([Wikipedia](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture), [Packing density](https://en.wikipedia.org/wiki/Packing_density)). The related known work is Kallus, ["The 3-ball is a local pessimum for packing"](https://arxiv.org/abs/1212.2551), which proves a local version for origin-symmetric bodies. The Result says nothing new.

Search used: "Ulam's packing conjecture ball lowest packing density convex body equivalent formulation".

Sources:
- https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture
- https://en.wikipedia.org/wiki/Packing_density
- https://arxiv.org/abs/1212.2551
