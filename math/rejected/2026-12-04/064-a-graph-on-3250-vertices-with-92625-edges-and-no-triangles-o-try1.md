# A graph on 3250 vertices with 92625 edges and no triangles or 4-cycles

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [064-a-graph-on-3250-vertices-with-92625-edges-and-no-triangles-o-try1.lean](064-a-graph-on-3250-vertices-with-92625-edges-and-no-triangles-o-try1.lean)

## Result
There is a simple graph on 3250 vertices with exactly 92625 edges that has no triangles and no 4-cycles. A 4-cycle here means four distinct vertices u, w₁, v, w₂ with u ~ w₁ ~ v ~ w₂ ~ u.

So the extremal number ex(3250; {C₃, C₄}) is at least 92625. That would be a very dense {C₃, C₄}-free graph: its average degree of 57 meets the bound n ≥ 1 + d̄², which holds for every graph with no triangles and no 4-cycles.

## How it follows from the hypothesis
1. Take the Moore graph G from the hypothesis. It is 57-regular on 3250 vertices and has girth 5.
2. Edge count: by the handshake lemma, the degree sum is 2|E|. The degree sum is 3250 · 57 = 185250, so |E| = 92625.
3. Short cycles are ruled out: if a closed walk is a cycle, its length is at least the girth. Since the girth is 5, every cycle has length at least 5.
4. No triangles: if a ~ b ~ c ~ a, the walk a→b→c→a is a cycle because adjacent vertices are distinct. It has length 3, which contradicts step 3.
5. No 4-cycles: if u ≠ v, w₁ ≠ w₂ and u ~ w₁ ~ v ~ w₂ ~ u, the walk u→w₁→v→w₂→u is a cycle. Adjacency makes the remaining vertex pairs distinct, so the walk is a path back to u that never reuses the closing edge. It has length 4, which contradicts step 3.

## Why the hypothesis is needed
The result is equivalent to the existence of the Moore graph, so it is as open as the hypothesis. For a graph with no triangles and no 4-cycles, a vertex v, its neighbours, and its neighbours' other neighbours are all distinct. So n ≥ 1 + Σ_{u~v} d(u). Averaging over v and applying Cauchy–Schwarz gives n ≥ 1 + d̄², with equality only when the graph is regular of diameter 2. With n = 3250 and 92625 edges, d̄ = 57 and 1 + 57² = 3250, so equality holds. A graph satisfying the Result is therefore a 57-regular graph of girth 5 and diameter 2. No such graph is known to exist and none has been ruled out. The Lean proof below covers only the direction from the hypothesis to the Result; the converse is argued here in words only.

```lean
/-- A graph on 3250 vertices with 92625 edges containing no triangle and no 4-cycle. -/
def Result : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.edgeFinset.card = 92625 ∧
    (∀ a b c : Fin 3250, G.Adj a b → G.Adj b c → G.Adj c a → False) ∧
    (∀ u w₁ v w₂ : Fin 3250, u ≠ v → w₁ ≠ w₂ →
      G.Adj u w₁ → G.Adj w₁ v → G.Adj v w₂ → G.Adj w₂ u → False)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches the Lean Result. The 4-cycle clause requires u≠v and w₁≠w₂, and the adjacencies then force all four vertices to be distinct, so it really does describe a genuine C₄. Saying ex(3250;{C₃,C₄}) ≥ 92625 is the same statement. The extra material on the converse is explicitly labelled as informal and is not part of what was claimed.
- **FROM_WILD:** The Result does depend on the hypothesis, but only because it restates it. The write-up admits that the Result is equivalent to the existence of the degree-57 Moore graph. The implication itself is routine: the handshake lemma gives the edge count, and girth 5 rules out C₃ and C₄. Nothing new is derived, and the "wild" part (low symmetry, |Aut| ≤ 375) is never used. This is a restatement, so the answer is NO.
- **NOVELTY:** It is classical that a girth-5 Moore graph reaches the extremal bound f(v) ≤ v√(v−1)/2 exactly, with equality if and only if the graph is a diameter-2 Moore graph. It is also standard that the existence of the 57-regular graph on 3250 vertices decides ex(3250;{C₃,C₄}). This appears in Garnick–Kwong–Lazebnik on extremal graphs without 3- or 4-cycles and in a 2025 arXiv paper (2508.05562), which names the 57-regular case of order 3250 as the famous open problem.
- **Search:** "extremal number ex(n;{C3,C4}) Moore graph 3250 vertices 57-regular girth 5".
- **Verdict:** Don't keep it. It is a known reformulation of the open problem and has no new content.

Sources:
- [Improved lower bounds on the maximum size of graphs with girth 5 (arXiv 2508.05562)](https://arxiv.org/html/2508.05562v1)
- [Extremal graphs with girth ≥ 5 (Glasgow mirror)](https://www.dcs.gla.ac.uk/~pat/jchoco/extremal/papers/girth%5b1%5d.pdf)
- [Garnick–Kwong–Lazebnik-style paper (Glasgow mirror)](https://www.dcs.gla.ac.uk/~pat/jchoco/extremal/papers/10.1.1.92.3502.pdf)
- [On extremal numbers of the triangle plus the four-cycle](https://arxiv.org/abs/2112.13689)
- [Moore graph – Wikipedia](https://en.wikipedia.org/wiki/Moore_graph)
