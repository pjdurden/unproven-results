# Three colors cannot avoid monochromatic odd equilateral polygons of any side length

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [066-three-colors-cannot-avoid-monochromatic-odd-equilateral-poly-try1.lean](066-three-colors-cannot-avoid-monochromatic-odd-equilateral-poly-try1.lean)

## Result

Color the points of the Euclidean plane with three colors in any way, and fix any length d > 0. Then there is a closed polygon, possibly self-crossing, such that:

- the number of sides n is odd and at least 3,
- every side has length exactly d,
- the n vertices are distinct,
- all vertices have the same color.

The hypothesis concerns six colors and a single pair of points. The result concerns three colors and a whole closed odd tour inside one color class, at every scale.

## How it follows from the hypothesis

1. Fix a 3-coloring c and a length d > 0. Join two points when they are at distance d and have the same color. This relation is symmetric (`MonoStep`).
2. Suppose no closed walk of odd length exists for this relation. Choose a base point in each connected component, the same one for all points of that component. Label each point by whether some odd walk reaches it from its base point. If two joined points had the same label, their walks to the base point and the joining step would form an odd closed walk. So joined points always get different labels (`two_color`).
3. The pair (color, label) takes 3 · 2 = 6 values, so it is a 6-coloring of the plane. Precompose it with the scaling x ↦ d·x and apply the hypothesis. This gives two points at distance exactly d with the same color and the same label. They are joined, so step 2 says their labels differ, a contradiction. Hence an odd closed walk exists.
4. Take an odd closed walk of least length n. If it repeated a vertex, it would split into two shorter closed walks whose lengths add to n. One of them would be odd, contradicting minimality. So its vertices are distinct (`exists_simple`).
5. The color is constant along the walk because each step preserves it. Also n is not 1, since a single step from a point to itself would give d = 0. As n is odd, n is at least 3.

## Why the hypothesis is needed

The result is equivalent to the hypothesis, and the converse is proved below as `reverse`. Suppose a 6-coloring of the plane had no monochromatic pair at distance 1. Group the six colors into three pairs, which gives a 3-coloring. Along any unit-step walk inside one pair, the two original colors must alternate, so no such closed walk has odd length. This contradicts the result at d = 1. Therefore any proof of the result without the hypothesis would itself prove that the plane needs seven colors.

```lean
/-- `p 0, p 1, ..., p (n-1)` are the distinct vertices of a closed polygon with an odd
number `n ≥ 3` of sides, all of length `d`. The polygon may cross itself. -/
def IsOddEquilateral (d : ℝ) (n : ℕ) (p : ℕ → Plane) : Prop :=
  Odd n ∧ 3 ≤ n ∧ p n = p 0 ∧
    (∀ i : ℕ, i < n → dist (p i) (p (i + 1)) = d) ∧
    (∀ i j : ℕ, i < n → j < n → p i = p j → i = j)

/-- For every coloring of the plane with three colors and every length `d > 0`, there is
an equilateral polygon of side `d` with an odd number of distinct vertices, all of the
same color. -/
def Result : Prop :=
  ∀ c : Plane → Fin 3, ∀ d : ℝ, 0 < d →
    ∃ (n : ℕ) (p : ℕ → Plane), IsOddEquilateral d n p ∧
      ∀ i : ℕ, i < n → c (p i) = c (p 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**Recommendation:** do not keep.

**MATCH**
- The English agrees with `Result`: 3-colorings, every d > 0, odd n ≥ 3, n distinct vertices, all sides (including the closing one) of length d, all vertices one color, and self-crossing allowed.
- "Polygon" is generous. The Lean statement is an odd cycle in the distance-d graph and does not exclude collinear vertices or overlapping edges. The English defines the term by its listed conditions, so it does not overclaim.
- The equivalence claim (`reverse`) is commentary and not part of `Result`. It is mathematically correct.

**FROM_WILD**
- `Result` does need the full strength of the hypothesis. It is equivalent to "the plane needs at least 7 colors", so it does not follow from known mathematics. Wikipedia lists 5 as the lower bound and reports OpenAI's 6 only as a claim.
- It fails on the restatement criterion. A graph has a proper 2k-coloring exactly when its vertices split into k classes that each induce a bipartite graph, and bipartite means having no odd cycle. `Result` is the negation of this with k = 3.
- The argument uses no plane geometry beyond scaling. The same proof works for any graph, with 6 = 3 · 2.
- "Every length d" adds nothing, because scaling reduces it to d = 1.
- The contrast between "a pair of points" and "a whole odd tour" is therefore cosmetic. The submission's own `reverse` proof confirms that this is a reformulation, not a new consequence.

**NOVELTY**
- The same argument is in Axenovich, Liu and Sagdeev, "Ramsey problems for graphs in Euclidean spaces and Cartesian powers", arXiv 2512.15516. I read this through an automated extraction of the v3 HTML, which covered Theorem 1.1 and its proof in Section 3 but not the whole paper.
- Theorem 1.1(3) there says that for all sufficiently large ℓ, the least number of colors avoiding a monochromatic unit-distance cycle C_{2ℓ+1} in ℝⁿ is ⌈χ(ℝⁿ)/2⌉.
- With n = 2 and χ(ℝ²) = 7, this gives 4. So every 3-coloring of the plane has a monochromatic odd unit cycle, which is `Result` after scaling.
- Their theorem is stronger, since it gives every sufficiently long odd length and not just some odd length.
- Their proof contains both directions used here:
  - **Upper bound:** they pair up color classes, noting that "the unit-distance graph induced by each such class is bipartite, and hence contains no odd cycle as a subgraph."
  - **Lower bound:** with fewer colors, "there exists a color class that induces a non-bipartite graph."
- I did not find the exact 3-color, "every side length d" wording anywhere. It is an immediate specialization of that theorem.

**Searches**
- Monochromatic odd cycles and bipartite color classes in plane colorings.
- 3-colorings with odd equilateral polygons and Hadwiger–Nelson.
- Vertex partitions into bipartite subgraphs and ⌈χ/2⌉. No citable source for the general lemma turned up, but it is elementary.
- Euclidean Ramsey results on unit odd cycles. This search found the paper above.
- OpenAI's CONTENTS.md. I read only about the first 100,000 of 670,000 characters and found no relevant entry there, so I did not confirm the six-color claim at its source.

**URLs**
- https://arxiv.org/html/2512.15516v3 (decisive)
- https://arxiv.org/pdf/2512.15516
- https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem
- https://mathworld.wolfram.com/Hadwiger-NelsonProblem.html (search summary only; also reports the OpenAI claim)
- https://raw.githubusercontent.com/openai/math/main/CONTENTS.md (partly read)
