# A 2-coloring and a 3-coloring of the plane, laid over each other, always agree in both colors on some pair of points at any given distance

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [066-a-2-coloring-and-a-3-coloring-of-the-plane-laid-over-each-ot-try1.lean](066-a-2-coloring-and-a-3-coloring-of-the-plane-laid-over-each-ot-try1.lean)

## Result
Fix any distance d > 0. Color the plane once with 2 colors and, separately, once more with 3 colors. Then some two points at distance exactly d get the same color in both colorings.

## How it follows from the hypothesis
1. Fix the bijection `e6 : Fin 2 × Fin 3 ≃ Fin 6`, which is Mathlib's `finProdFinEquiv`.
2. Take d > 0 and colorings c₁ (2 colors) and c₂ (3 colors). Define a 6-coloring by c(p) = e6(c₁(d·p), c₂(d·p)). This merges the two colorings into one and scales the plane by d.
3. The hypothesis gives points x and y with dist x y = 1 and c x = c y.
4. Because e6 is injective, the pairs (c₁(d·x), c₂(d·x)) and (c₁(d·y), c₂(d·y)) are equal. Taking the first and second components shows that d·x and d·y agree in c₁ and also agree in c₂.
5. dist(d·x, d·y) = |d| · dist x y = d. So d·x and d·y are the pair we need.
6. (Converse.) Take d = 1. Split any 6-coloring through e6⁻¹ into a 2-coloring and a 3-coloring. A pair at distance 1 that agrees in both of them has the same color in the original 6-coloring. So the Result is equivalent to the hypothesis.

## Why the hypothesis is needed
Suppose some 2-coloring and 3-coloring avoided such a pair. Their combination would then be a 6-coloring of the plane where no two points at distance d share a class. Scaling it by 1/d would give a 6-coloring with no monochromatic unit pair. The converse below proves this formally: the Result implies the Hypothesis. So a direct proof of the Result would show that the chromatic number of the plane is at least 7, which is an open question. Known methods give a lower bound of only 5 or 6.

```lean
/-- Overlaying any 2-coloring and any 3-coloring of the plane, for every positive
distance `d` there are two points at distance `d` agreeing in both colorings. -/
def Result : Prop :=
  ∀ d : ℝ, 0 < d → ∀ (c₁ : Plane → Fin 2) (c₂ : Plane → Fin 3),
    ∃ x y : Plane, dist x y = d ∧ c₁ x = c₁ y ∧ c₂ x = c₂ y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English wording matches the Lean statement exactly. For every d > 0 and every pair c₁ : Plane → Fin 2, c₂ : Plane → Fin 3, there are x and y with dist x y = d, c₁ x = c₁ y and c₂ x = c₂ y. It claims nothing beyond that. The Result is still not worth keeping, because it is a restatement of the Hypothesis. A pair (2-coloring, 3-coloring) is the same thing as a 6-coloring under the bijection Fin 2 × Fin 3 ≃ Fin 6. The plane is homothetic, so "distance d for every d > 0" is equivalent to "distance 1". The writeup admits this itself in its converse step, which shows Result ⇔ Hypothesis. All the proof does is rewrite the wild hypothesis through finProdFinEquiv and scale by d. It does not use the hypothesis in any substantive way. It adds no new consequence, only a re-encoded χ(ℝ²) ≥ 7. Both the product-coloring/bijection trick and scale invariance are basic, standard facts about the Hadwiger–Nelson problem. Searching for "chromatic number of the plane product of colorings 2-coloring 3-coloring equivalent 6 colors scaling distance d" turned up no paper stating this exact reformulation. That is expected, since the statement is trivial; the ingredients are textbook folklore, so I classify it as KNOWN. Known bounds: 5 ≤ χ ≤ 7 (de Grey 2018); the hexagon 7-coloring can be rescaled to any distance. Verdict: discard.

Sources:
- [Hadwiger–Nelson problem (Wikipedia)](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem)
- [Chromatic Number of the Plane (cut-the-knot)](https://www.cut-the-knot.org/proofs/ChromaticNumber.shtml)
- [Geometry Junkyard: plane coloring](https://ics.uci.edu/~eppstein/junkyard/plane-color.html)
