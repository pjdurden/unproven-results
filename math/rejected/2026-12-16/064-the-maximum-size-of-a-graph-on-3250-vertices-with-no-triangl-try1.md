# The maximum size of a graph on 3250 vertices with no triangle and no 4-cycle is exactly 92625

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [064-the-maximum-size-of-a-graph-on-3250-vertices-with-no-triangl-try1.lean](064-the-maximum-size-of-a-graph-on-3250-vertices-with-no-triangl-try1.lean)

## Result
Among all graphs on 3250 vertices that contain no triangle and no 4-cycle, the maximum number of edges is exactly 92625. No regularity, diameter or minimum degree condition is imposed on the competing graphs. This is an exact value for the Turán-type problem of forbidding C3 and C4 together, at n = 3250.

## How it follows from the hypothesis
1. A closed walk along a triangle or a 4-cycle with distinct vertices is a cycle of length 3 or 4. Girth 5 excludes both, so the hypothesized graph is a legitimate competitor (`no3`, `no4`).
2. By the handshake identity, its 3250 vertices of degree 57 give 3250 · 57 / 2 = 92625 edges (`sum_deg` and `main`).
3. It remains to show that no competitor does better. Let G be any graph on 3250 vertices with no triangle and no 4-cycle, and fix a vertex v. Take the pairs (w, x) with w adjacent to v and x adjacent to w. Send (w, x) to w if x = v, and to x otherwise. The image avoids v. The map is injective, because a collision would create a triangle or a 4-cycle. Hence the degrees of the neighbours of v sum to at most 3249 (`sum_nbr`).
4. Summing over v and exchanging the order of summation turns the left side into the sum of squared degrees (`double`). So the sum of d(w)² is at most 3250 · 3249.
5. For every natural number d, 114d ≤ d² + 3249, since (d − 57)² ≥ 0 (`tangent`). Summing over the vertices gives 114 · Σd ≤ 2 · 3250 · 3249. With Σd = 2e this yields e ≤ 92625 (`upper`).
6. Steps 2 and 5 together show that 92625 is attained and is an upper bound, so it is the maximum.

## Why the hypothesis is needed
The upper bound in steps 3 to 5 is unconditional. The hypothesis supplies attainment: a graph with no triangle or 4-cycle that has 92625 edges.

This cannot be obtained more cheaply. Equality in step 5 forces every degree to be 57. Equality in step 3 then forces every vertex other than v to be within distance 2 of v. An extremal graph with 92625 edges would therefore itself be a Moore graph of degree 57, so an outright proof of Result would settle the open existence problem. This converse is an informal remark and is not part of the Lean proof.

The result is also not a rewording of the hypothesis. It compares all graphs on 3250 vertices with no triangle or 4-cycle, however irregular, and says that a graph defined by regularity, girth and diameter is the densest of them.

```lean
/-- `G` contains no triangle. -/
def NoTriangle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False

/-- `G` contains no cycle of length four (as a subgraph, not necessarily induced). -/
def NoFourCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ c → b ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False

/-- The maximum number of edges of a graph on 3250 vertices with no triangle and
no 4-cycle is exactly 92625. -/
def Result : Prop :=
  IsGreatest
    {m : ℕ | ∃ G : SimpleGraph (Fin 3250),
      NoTriangle G ∧ NoFourCycle G ∧ G.edgeSet.ncard = m}
    92625
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** `Result` says 92625 is the greatest element of the set of edge counts of graphs on `Fin 3250` with no triangle and no 4-cycle. The English headline says the same.
- The side conditions `a ≠ c` and `b ≠ d`, together with looplessness, correctly describe a 4-cycle as a subgraph, not necessarily induced.
- `edgeSet.ncard` is safe because the graph is finite.
- The converse ("an extremal graph would itself be a Moore graph") is not in `Result`, but the write-up labels it as informal.

**FROM_WILD.** The hypothesis is really needed, since attainment is not known without it. It still fails the test because the result is a restatement.
- The upper bound e ≤ n√(n−1)/2 = 3250·57/2 = 92625 is unconditional and known.
- With that bound removed, what remains of `Result` is "some {C3, C4}-free graph on 3250 vertices has 92625 edges". By the known equality case, such a graph is exactly a Moore graph of degree 57 and diameter 2.
- So `Result` ⇔ `Hypothesis`, modulo a 1993 theorem. The write-up concedes this in "Why the hypothesis is needed", which undercuts its later claim that the result is "not a rewording".
- The hypothesis is used only by plugging in the assumed graph as the witness and counting its edges (3250·57/2). Nothing new about the graph or its consequences is derived.

**NOVELTY.** Both the general theorem and this specific case are in the literature.
- Garnick, Kwong and Lazebnik, "Extremal graphs without three-cycles or four-cycles", J. Graph Theory 17 (1993), gives f₄(v) ≤ v√(v−1)/2. Equality holds iff the graph is K₁ or a Moore graph of diameter 2. The neighbour-degree-sum and convexity argument in steps 3 to 5 is the standard proof.
- "Improved lower bounds on the maximum size of graphs with girth 5" (arXiv 2508.05562, 2025) says that Moore graphs of girth 5 determine ex(n; {C3, C4}) at n = 5, 10, 50 and possibly 3250. It notes that the 57-regular case is a famous open problem. This is the claimed result, up to the arithmetic 3250·57/2 = 92625.
- I did not see the number 92625 printed in a source. It follows immediately from the formula.
- I relied on search-result extracts and did not open the full papers. The formula was garbled in the extract, but its reading agrees with the standard statement of the theorem.

**Searches run**
1. Garnick Kwong Lazebnik "Extremal graphs without three-cycles or four-cycles" upper bound, equality, Moore graph, 3250 vertices
2. ex(n;{C3,C4}) maximum edges, girth at least 5, equality iff Moore graph, degree 57, n=3250, 92625 edges

**Sources**
- [Garnick–Kwong–Lazebnik paper (PDF copy)](https://www.dcs.gla.ac.uk/~pat/jchoco/extremal/papers/10.1.1.92.3502.pdf)
- [Improved lower bounds on the maximum size of graphs with girth 5](https://arxiv.org/html/2508.05562v1)
- [MathWorld: Extremal Graphs without Triangles or Quadrilaterals](https://mathworld.wolfram.com/ExtremalGraphswithoutTrianglesorQuadrilaterals.html)
- [On extremal numbers of the triangle plus the four-cycle](https://arxiv.org/abs/2112.13689)

**Verdict:** not worth keeping. It is the known equality case of a 1993 bound, specialised to n = 3250, and is equivalent to the hypothesis.
