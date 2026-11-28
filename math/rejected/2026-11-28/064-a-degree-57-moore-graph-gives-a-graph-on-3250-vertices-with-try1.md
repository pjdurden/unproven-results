# A degree-57 Moore graph gives a graph on 3250 vertices with 92625 edges and no triangles or 4-cycles

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [064-a-degree-57-moore-graph-gives-a-graph-on-3250-vertices-with-try1.lean](064-a-degree-57-moore-graph-gives-a-graph-on-3250-vertices-with-try1.lean)

## Result
There is a simple graph on 3250 vertices with exactly 92625 edges that contains no triangle and no 4-cycle. "No 4-cycle" is written in its usual form: any two distinct vertices have at most one common neighbour.

This sits right at the limit of what is possible. The standard counting bound for graphs with no 3-cycles and no 4-cycles says that on n = d² + 1 vertices the edge count can reach n·d/2 only when the graph is a Moore graph of degree d. Building a graph with these properties without the hypothesis would therefore amount to building the degree-57 Moore graph, which is an open problem. The Lean proof covers only the forward direction, from Hypothesis to Result. The converse is that counting argument, which is not formalised here.

## How it follows from the hypothesis
1. Take G on `Fin 3250`, regular of degree 57, with girth 5.
2. **Edge count.** By the handshake lemma, the degrees add up to twice the number of edges. Every degree is 57, so the degree sum is 3250 · 57 = 185250. That gives 92625 edges.
3. **A triangle would give a 3-cycle.** Suppose a, b, c are pairwise adjacent. Then the closed walk a→b→c→a is a cycle: its support after the first vertex is [b, c, a] with no repeats, and the edge {a,b} is not among {b,c} and {c,a}. So the girth would be at most 3, which contradicts girth 5. Hence `G.CliqueFree 3`.
4. **Two common neighbours would give a 4-cycle.** Suppose u ≠ v share two different neighbours w ≠ x. Then u→w→v→x→u is a cycle. All four vertices are distinct, using adjacency together with u ≠ v and w ≠ x. The edge {u,w} also differs from {w,v}, {v,x} and {x,u}. So the girth would be at most 4, again a contradiction. Hence any two distinct vertices have at most one common neighbour.

## Why the hypothesis is needed
Without the hypothesis, the Result says that a graph with no 3-cycles or 4-cycles exists on 3250 vertices with 92625 edges. The average degree is then 57 and 3250 = 57² + 1, so the counting bound is met exactly. The counting argument shows that any such graph must be 57-regular with girth 5 and diameter 2, which is a Moore graph of degree 57. No construction of one is known, so the Result cannot be proved outright without settling the open problem itself. The hypothesis supplies the graph, and girth 5 forces both forbidden-subgraph conditions.

```lean
open SimpleGraph

/-- There is a graph on 3250 vertices with exactly 92625 edges, containing no
triangle, in which any two distinct vertices have at most one common neighbour
(equivalently, no 4-cycle). -/
def Result : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.edgeFinset.card = 92625 ∧ G.CliqueFree 3 ∧
    ∀ u v : Fin 3250, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Reject. This is a well-known restatement of the hypothesis, not a new consequence of it.

- **Match.** The English claim says the same thing as `Result`: a graph on 3250 vertices with 92625 edges (= 3250·57/2), no triangle, and at most one common neighbour for any two distinct vertices, which is the same as having no 4-cycle. It openly says the converse is not formalised. Nothing in it goes beyond what `Result` states.

- **From the wild part: no.**
  - The "wild" part of the proposal is the strange lack of symmetry (automorphism group of order at most 375, not vertex-transitive). The Lean `Hypothesis` drops that completely and keeps only "a Moore graph of degree 57 exists", and the proof never touches automorphisms.
  - What remains is used trivially: the proof counts edges with the handshake lemma and notes that girth 5 rules out triangles and 4-cycles. Those are textbook one-line steps.
  - Worse, `Result` is just a known equivalent form of the hypothesis. A standard counting argument shows that a graph on d²+1 vertices with d(d²+1)/2 edges and no triangles or 4-cycles must be a Moore graph of degree d. The write-up admits this itself. So `Result` re-encodes the open problem; it does not draw out anything new from it. That is a restatement or special case, which means NO.

- **Novelty: known.** It is standard (Hoffman–Singleton and the extremal-number literature) that girth-5 Moore graphs are exactly the extremal graphs with no 3-cycles or 4-cycles on n = d²+1 vertices. arXiv 2508.05562 says outright that Moore graphs give the extremal number ex(n;{C3,C4}) for n = 5, 10 and 50, and for n = 3250 if the degree-57 graph exists.

- Searches: "Moore graph equivalent extremal graph no 3-cycles 4-cycles n = d^2+1 edges nd/2 girth 5".

Sources:
- [Moore graph (Wikipedia)](https://en.wikipedia.org/wiki/Moore_graph)
- [Improved lower bounds on the maximum size of graphs with girth 5 (arXiv 2508.05562)](https://arxiv.org/pdf/2508.05562)
- [Graphs of large girth (arXiv 2403.13571)](https://arxiv.org/pdf/2403.13571)
