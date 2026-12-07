# Without a metastable de Sitter vacuum, energy strictly drops somewhere on every sphere inside a positive-energy region

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [018-without-a-metastable-de-sitter-vacuum-energy-strictly-drops-try1.lean](018-without-a-metastable-de-sitter-vacuum-energy-strictly-drops-try1.lean)

## Result
Take any point p in field space and any radius r > 0. Suppose the potential is strictly positive on the whole closed ball of radius r around p. Then some point on the boundary sphere of that ball has strictly lower potential energy than p.

So a positive-energy region has a strict minimum principle. Inside such a region, no ball has a "pit": the field can always reach lower energy by moving the distance r, in some direction, from any starting point. The converse also holds, so this property is equivalent to the hypothesis.

## How it follows from the hypothesis
1. Suppose the claim fails. Then every point q on the sphere has V(q) ≥ V(p).
2. Field space ℝⁿ is proper, so the closed ball is compact. V is C² and therefore continuous, so V reaches a minimum on the ball at some point m.
3. Case dist(m, p) < r: m lies in the open ball, which is a neighbourhood of m. So m is a local minimum of V, and V(m) > 0 because m is in the ball. That would be a metastable de Sitter vacuum, which the hypothesis forbids.
4. Case dist(m, p) = r: by step 1, V(p) ≤ V(m), and V(m) is the minimum over the ball. So p also minimises V on the ball. The ball is a neighbourhood of its centre, so p is a local minimum with V(p) > 0. The hypothesis forbids this too.
5. Both cases are impossible, so some point on the sphere has V(q) < V(p).
6. Converse: suppose there is a local minimum p with V(p) > 0. Then V ≥ V(p) > 0 on a ball of some radius ε around p. Apply the result with r = ε/2. It gives a point q at distance ε/2 with V(q) < V(p), which contradicts local minimality.

## Why the hypothesis is needed
Take a world with zero scalar fields, V ≡ 3, H ≡ 1, Mpl = 1. Field space is a single point, the potential is positive there, and that point is a de Sitter vacuum. For p = 0 and r = 1, the potential is positive on the ball, but no point lies at distance 1. So the Result fails.

```lean
/-- Strict minimum principle in positive-energy regions: on every closed ball where the
potential is positive, some point of the boundary sphere has strictly lower energy than
the centre. -/
def Result (w : World) : Prop :=
  ∀ (p : Fin w.n → ℝ) (r : ℝ), 0 < r → (∀ q ∈ Metric.closedBall p r, 0 < w.V q) →
    ∃ q, dist q p = r ∧ w.V q < w.V p
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English "Result" section says what the Lean `Result` says: for any p and any r > 0, if V > 0 on the closed ball, some point q with dist(q, p) = r has V(q) < V(p). The English goes a bit further in two places, but neither is a false mathematical claim. First, it calls the property equivalent to the hypothesis. That is true (and proved in step 6), but Lean proved only Hypothesis → Result. Second, it says "the field can always reach lower energy." That wording suggests dynamics, but it isn't part of the claim and nothing uses the KG or Friedmann fields. These are small overreaches, so I give a weak YES.
- **From wild: no.** The result is the hypothesis said again in different words. "No local minimum with V > 0" and "on every ball where V > 0, the centre is beaten by some point on the boundary sphere" are equivalent for any continuous function on a proper metric space. The only tools needed are the extreme value theorem on a compact ball and the fact that an interior minimiser is a local minimiser. The English text proves this equivalence itself, which confirms it is a restatement. Nothing physical is used: not the Swampland content, not the de Sitter refinement (|∇V| ≥ c·V/Mpl), not the field equations, not Mpl. Two side notes:
  - V > 0 only serves to restrict where the hypothesis applies. Remove it and you get the textbook statement "a continuous function has no local minima iff it has a strict sphere-minimum principle."
  - The "why the hypothesis is needed" example uses n = 0, where the sphere is empty. It's a degenerate case and shows nothing about physics.
- **Novelty.** This is standard topology: it follows from compactness and the extreme value theorem, a routine exercise in analysis. My one web search ("continuous function no local minimum equivalent every closed ball boundary sphere has value less than center") found no source stating it word for word. It did find related work on functions without spurious local minima ([arXiv 1805.08204](https://ar5iv.arxiv.org/html/1805.08204)) and the same sphere/minimiser containment argument used as a step in [arXiv 2611.23402](https://arxiv.org/pdf/2611.23402). Other results were unrelated: [arXiv 2602.13965](https://arxiv.org/pdf/2602.13965), [MathWorld interior sphere condition](https://mathworld.wolfram.com/InteriorSphereCondition.html), and [Wikipedia: Local property](https://en.wikipedia.org/wiki/Local_property). I'm rating it KNOWN because the argument is standard, not because a citation states it.
- **Verdict.** Don't keep it. It says nothing new about dark energy, de Sitter vacua or the swampland. The physically interesting consequence, that dark energy must evolve over time, would need the cosmological solution and the quantitative bound |∇V| ≥ c·V. This result uses neither.
