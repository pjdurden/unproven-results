# In every unit-distance 7-coloring of the plane, every color is essential at some point

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [066-in-every-unit-distance-7-coloring-of-the-plane-every-color-i-try2.lean](066-in-every-unit-distance-7-coloring-of-the-plane-every-color-i-try2.lean)

## Result
Take a coloring of the Euclidean plane with 7 colors in which no two points at distance 1 share a color. Then for every color k there is a point x of color k whose unit circle contains all six other colors.

So no color class can be removed by recoloring its points one at a time. Each color has a point where every other color is blocked by a neighbor at distance 1.

## How it follows from the hypothesis
1. Fix a proper 7-coloring c and a color k, and suppose the result fails for k. Then every point x of color k has some color j_x ≠ k that does not appear on the unit circle around x.
2. Define a new coloring f. Set f(x) = j_x when c(x) = k and f(x) = c(x) otherwise. The color k is never used by f.
3. Since f avoids k, each value f(x) can be written as k.succAbove(i) for a unique i in Fin 6. This gives a 6-coloring g of the plane with f(x) = k.succAbove(g(x)).
4. Apply the hypothesis to g. It gives points x, y at distance 1 with g(x) = g(y), and so f(x) = f(y).
5. Check the four cases:
   - If neither point has color k, then c(x) = c(y), which contradicts properness.
   - If both points have color k, then c(x) = c(y) = k, which also contradicts properness.
   - If only x has color k, then c(y) = f(y) = f(x) = j_x is a color that is missing from x's unit circle. But y lies on that circle, so this is a contradiction.
   - The case where only y has color k is symmetric.

## Why the hypothesis is needed
The converse also holds, and it is proved below. If some 6-coloring had no monochromatic unit pair, view it as a 7-coloring in which the seventh color is never used. That color has no point at all, so the Result fails. The Result is therefore exactly as strong as the claim that the plane needs 7 colors. Proving it without the hypothesis would settle the open case of the Hadwiger–Nelson problem.

```lean
/-- A 7-coloring of the plane in which no two points at distance 1 share a color. -/
def ProperUnit7 (c : Plane → Fin 7) : Prop :=
  ∀ x y : Plane, dist x y = 1 → c x ≠ c y

/-- In every proper unit-distance 7-coloring of the plane, every color `k` occurs at
some point whose unit circle sees all six other colors. -/
def Result : Prop :=
  ∀ c : Plane → Fin 7, ProperUnit7 c → ∀ k : Fin 7,
    ∃ x : Plane, c x = k ∧ ∀ j : Fin 7, j ≠ k → ∃ y : Plane, dist x y = 1 ∧ c y = j
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English statement says the same thing as `Result`: for every proper unit-distance 7-coloring and every color k, some point of color k has all six other colors on its unit circle. The sentence "no color class can be removed by recoloring its points one at a time" adds only commentary, not a stronger claim. `Result` isn't vacuous, because proper 7-colorings of the plane exist (the hexagonal tiling coloring).
- **Why FROM_WILD is NO:** `Result` is the textbook fact that every coloring using exactly χ(G) colors is a b-coloring, applied to the plane's unit-distance graph. That fact gives χ(G) ≤ b(G). The proof is the standard one: if a color class has no vertex that sees every other color, recolor each of its vertices with a color it is missing. The class is independent, so this is allowed, and it gives a proper coloring with one fewer color. That is exactly steps 1–5. The write-up also shows the converse, so `Result` is equivalent to "χ(plane) ≥ 7" whenever a 7-coloring exists, which is known. It is the open hypothesis reworded into the dominant-vertex language of b-colorings, with no new consequence. It counts as a restatement, so the answer is NO.
- **Novelty:** The general graph fact is standard in the b-coloring literature: "each coloring of G with χ(G) colors is a b-coloring", so χ(G) ≤ b(G) ≤ Δ(G)+1. I searched for "every proper coloring with chromatic number colors each color class contains a vertex adjacent to all other colors b-coloring b(G) ≥ χ(G)". The sources state the fact as immediate; I didn't find a proof written out. Here it is only that fact applied to the plane.
- **Verdict:** Not worth keeping. It is the hypothesis in different words.

Sources:
- [B-coloring (Wikipedia)](https://wikipedia.com/wiki/B-coloring)
- [arXiv 1302.4214](https://arxiv.org/pdf/1302.4214)
- [ar5iv 1310.8313](https://ar5iv.labs.arxiv.org/html/1310.8313)
- [b-chromatic number of regular graphs, ar5iv 1105.2909](https://ar5iv.arxiv.org/html/1105.2909)
- [IPEC 2015 b-coloring paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol043-ipec2015/LIPIcs.IPEC.2015.389/LIPIcs.IPEC.2015.389.pdf)
- [Hadwiger–Nelson problem (Wikipedia)](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem)
