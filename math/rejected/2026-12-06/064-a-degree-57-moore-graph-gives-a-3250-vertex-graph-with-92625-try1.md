# A degree-57 Moore graph gives a 3250-vertex graph with 92625 edges and no 3-cycles or 4-cycles

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [064-a-degree-57-moore-graph-gives-a-3250-vertex-graph-with-92625-try1.lean](064-a-degree-57-moore-graph-gives-a-3250-vertex-graph-with-92625-try1.lean)

## Result
There is a simple graph on 3250 vertices with exactly 92625 edges such that:
- it contains no triangle, and
- any two distinct vertices have at most one common neighbour, which means it has no 4-cycle.

So the largest number of edges in a 3250-vertex graph with no 3-cycles and no 4-cycles would be at least 92625. That is n·√(n−1)/2 with n = 3250. It is exactly the value of the classical upper bound on edges in such graphs, so the bound would be reached. No explicit construction is known that gets anywhere near this count.

## How it follows from the hypothesis
1. Take the Moore graph G from the hypothesis: 3250 vertices, 57-regular, girth 5.
2. **Edge count.** The handshake identity says the degrees add up to twice the number of edges. Since every degree is 57, the sum is 3250 · 57 = 185250, so G has 92625 edges.
3. **No triangles.** Suppose a, b, c are mutually adjacent. Adjacent vertices are distinct, so the closed walk a → b → c → a is a cycle of length 3. The girth is at most the length of any cycle, so 5 ≤ 3, a contradiction.
4. **At most one common neighbour.** Suppose u ≠ v share two different neighbours x ≠ y. Then u → x → v → y → u is a closed walk. Its four vertices are distinct and its four edges are distinct, so it is a cycle of length 4. The girth bound gives 5 ≤ 4, a contradiction. In Lean this is stated as: the intersection of the two neighbour sets has at most one element.

## Why the hypothesis is needed
Without the hypothesis, the Result says that a graph with no 3-cycles or 4-cycles on 3250 vertices reaches the edge count n√(n−1)/2. Reaching that bound exactly forces the graph to be regular of degree 57 with diameter 2, so it would be the degree-57 Moore graph. Whether such a graph exists is an open problem. Known constructions and searches stay far below this edge count. The Result cannot be proved without the wild claim; in fact it is essentially as strong as the claim.

```lean
/-- A graph on 3250 vertices with 92625 edges, with no triangle, and in which
any two distinct vertices have at most one common neighbour (so no 4-cycle). -/
def Result : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.edgeFinset.card = 92625 ∧
    (∀ a b c : Fin 3250, G.Adj a b → G.Adj b c → ¬ G.Adj c a) ∧
    ∀ u v : Fin 3250, u ≠ v →
      (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says what the Lean `Result` says: 3250 vertices, exactly 92625 edges, no triangle, and any two distinct vertices share at most one neighbour. The arithmetic 3250·57/2 = 92625 = n√(n−1)/2 is correct. The commentary adds one claim the Lean does not contain: "no explicit construction is known that gets anywhere near this count." That is an extra side remark, not part of the formal statement, so I still count the statement as a match.
- **From the wild part.** No. The Result is a classical equivalent of the hypothesis, not a real consequence of it. The standard proof works like this. With no 4-cycles, the neighbourhoods of a vertex's neighbours overlap only at that vertex. With no triangles, those neighbours are also not adjacent to each other. Together this gives Σd(u)² ≤ n(n−1). Cauchy–Schwarz then gives e ≤ n√(n−1)/2. Equality forces every degree to be √(n−1) = 57 and every vertex to be within distance 2, which makes the graph a degree-57 Moore graph. So the Result is the Hypothesis restated, and the submission admits this ("essentially as strong as the claim"). The proof only uses the hypothesis in a trivial way: the handshake identity plus girth ≥ 5 rules out 3- and 4-cycles. The conditional statement is a textbook corollary and adds nothing new about the degree-57 problem. Also, the advertised consequence (automorphism group order ≤ 375, not vertex-transitive) plays no part.
- **Novelty.** The bound ex(n;{C3,C4}) ≤ n√(n−1)/2 is classical. Its equality case is exactly the known fact that the Moore graphs with girth 5 are C5, Petersen and Hoffman–Singleton (orders 5, 10, 50), plus the hypothetical order-3250 graph. My search turned up the bound and the Garnick–Kwong–Lazebnik line of work. It did not find a source that states the equality case outright. I checked the equality condition with the standard argument above and the sizes for n = 5, 10, 50 by hand, which is why I'm calling it KNOWN.
- **Verdict:** not worth keeping. It is a restatement of the open problem in extremal-graph language, already well known.

Sources:
- [Extremal Graphs without Three-Cycles or Four-Cycles (Garnick–Kwong–Lazebnik, PDF)](https://www.dcs.gla.ac.uk/~pat/jchoco/extremal/papers/10.1.1.92.3502.pdf)
- [Improved lower bounds on the maximum size of graphs with girth 5 (arXiv 2508.05562)](https://arxiv.org/html/2508.05562v1)
- [Sizes of the extremal girth 5 graphs of orders 40–49 (arXiv 1511.08128)](https://arxiv.org/pdf/1511.08128)
- [Electronic J. Combin. v29i4p44](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i4p44/pdf)
- [Moore graph (Wikipedia)](https://en.wikipedia.org/wiki/Moore_graph)
