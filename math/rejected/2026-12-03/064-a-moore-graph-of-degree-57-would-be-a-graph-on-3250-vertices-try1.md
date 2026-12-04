# A Moore graph of degree 57 would be a graph on 3250 vertices with no triangles, no 4-cycles and 92625 edges

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [064-a-moore-graph-of-degree-57-would-be-a-graph-on-3250-vertices-try1.lean](064-a-moore-graph-of-degree-57-would-be-a-graph-on-3250-vertices-try1.lean)

## Result
There is a simple graph on 3250 vertices with no triangles, no 4-cycles and exactly 92625 edges.

This edge count is the largest possible. Take any graph on n vertices with no triangles and no 4-cycles. Two vertices can share at most one neighbour, so counting paths of length 2 gives Σ_v C(deg v, 2) ≤ C(n, 2). For n = 3250 this means the graph has at most 3250·57/2 = 92625 edges. No known construction reaches this count.

## How it follows from the hypothesis
1. Take the Moore graph G given by the hypothesis. It is 57-regular on Fin 3250, has girth 5 and diameter 2.
2. Every cycle w of G satisfies girth ≤ length(w). Since the girth is 5, every cycle in G has length at least 5 (lemma `five_le_length_of_isCycle`).
3. No triangles: suppose a~b, b~c and c~a. Adjacent vertices are distinct and the three edges are distinct, so the closed walk a→b→c→a is a cycle of length 3. That is less than 5, so this cannot happen (`no_triangle`).
4. No 4-cycles: suppose a~b, b~c, c~d and d~a with a ≠ c and b ≠ d. Then all four vertices are distinct, and a→b→c→d→a is a cycle of length 4, which is also impossible (`no_square`). So any closed 4-step walk a, b, c, d must have a = c or b = d.
5. Edge count: the handshake lemma gives Σ_v deg(v) = 2|E|, and regularity gives Σ_v deg(v) = 3250·57. So |E| = 92625.

## Why the hypothesis is needed
To prove the Result directly, you would have to build a graph on 3250 vertices with no triangles or 4-cycles and 92625 edges. The counting bound in the Result section must then hold with equality. That forces every degree to be 57 and every pair of non-adjacent vertices to share exactly one neighbour. So the graph is 57-regular with girth 5 and diameter 2: it is the degree-57 Moore graph itself, and whether that graph exists is an open problem. The hypothesis supplies the graph. The rest of the work turns girth 5 into the two forbidden-subgraph conditions and turns regularity into the edge count.

```lean
/-- A graph on 3250 vertices with no triangles, no 4-cycles, and 92625 edges:
an extremal triangle- and quadrilateral-free graph. -/
def Result : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    (∀ a b c : Fin 3250, G.Adj a b → G.Adj b c → ¬ G.Adj c a) ∧
    (∀ a b c d : Fin 3250, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
        a = c ∨ b = d) ∧
    G.edgeFinset.card = 92625
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (NO):** The Lean Result only says that a graph on 3250 vertices exists with no triangles, no 4-cycles and 92625 edges. The English text claims more: that 92625 is the largest possible edge count, and that no known construction reaches it. Neither claim is in the Lean statement. The bound it uses to justify maximality is also wrong. From Σ_v C(deg v, 2) ≤ C(n, 2) and convexity, you only get d(d−1) ≤ 3249 for the average degree d. That allows d ≈ 57.5, which is about 93,400 edges, not 92,625. The correct bound uses the fact that adjacent vertices share no neighbour: Σ_v C(deg v, 2) ≤ C(n, 2) − |E|. For n = 3250 that bound gives exactly 92625 (3250·1596 = 5,279,625 − 92,625 = 5,187,000). So the conclusion happens to be true, but the argument written down does not prove it.
- **FROM_WILD (NO):** Once the bound is corrected, the Result is just another way of saying the degree-57 Moore graph exists. A triangle-free, 4-cycle-free graph on d²+1 vertices with d(d²+1)/2 edges is exactly a Moore graph of degree d. The writeup admits this in its "Why the hypothesis is needed" section. The proof itself only unfolds definitions: girth 5 rules out 3-cycles and 4-cycles, and the handshake lemma gives the edge count. The part of the hypothesis that makes it wild is the small automorphism group (order at most 375, so not vertex-transitive), and the proof never uses it. This is a restatement of the hypothesis, not a consequence of it.
- **NOVELTY (KNOWN):** It is classical that Moore graphs are the extremal graphs with no 3-cycles or 4-cycles when n = k²+1. Garnick, Kwong and Lazebnik's work on extremal graphs without three- or four-cycles covers this, and it follows from the Hoffman–Singleton setup. The Wikipedia Moore graph page lists the degree-57 case as open.
- **Verdict:** Not worth keeping. The result is a restated version of the hypothesis, already known, and the English text claims more than the Lean statement.

Sources:
- [Moore graph – Wikipedia](https://en.wikipedia.org/wiki/Moore_graph)
- [Garnick–Kwong–Lazebnik, Extremal graphs without three-cycles or four-cycles (PDF)](https://www.dcs.gla.ac.uk/~pat/jchoco/extremal/papers/10.1.1.92.3502.pdf)
- [Extremal girth papers (Glasgow mirror)](https://www.dcs.gla.ac.uk/~pat/jchoco/extremal/papers/girth%5b1%5d.pdf)
- [Moore graphs and cycles are extremal graphs for convex cycles (arXiv 1210.6342)](https://arxiv.org/pdf/1210.6342)
