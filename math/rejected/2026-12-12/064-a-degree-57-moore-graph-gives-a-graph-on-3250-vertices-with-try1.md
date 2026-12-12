# A degree-57 Moore graph gives a graph on 3250 vertices with no 3-cycles or 4-cycles and 92625 edges

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [064-a-degree-57-moore-graph-gives-a-graph-on-3250-vertices-with-try1.lean](064-a-degree-57-moore-graph-gives-a-graph-on-3250-vertices-with-try1.lean)

## Result
There is a simple graph on 3250 vertices with 92625 edges that has no triangle and in which no two distinct vertices have two different common neighbours. Equivalently, it contains no 3-cycle and no 4-cycle. In extremal graph theory terms, ex(3250; {C3, C4}) ≥ 92625.

## How it follows from the hypothesis
1. Take the Moore graph G given by the hypothesis: 57-regular, with girth 5, on Fin 3250. Since `girth ≤ egirth` and `girth = 5`, we get `5 ≤ egirth`. By `le_egirth`, every cycle in G has length at least 5 (`five_le_length_of_girth`).
2. Triangle-free. Suppose a, b, c are pairwise adjacent. Then a → b → c → a is a closed walk. Its three vertices are distinct, and the closing edge does not repeat an earlier edge, so it is a cycle of length 3. Step 1 forbids that (`no_triangle_of_girth`).
3. No 4-cycle. Suppose u ≠ v have two different common neighbours w₁ and w₂. Then u → w₁ → v → w₂ → u is a cycle of length 4: its four vertices are distinct, and no edge repeats. Step 1 forbids that too, so w₁ = w₂ (`no_square_of_girth`).
4. Edge count. By the handshake lemma (`sum_degrees_eq_twice_card_edges`) and 57-regularity, 3250 · 57 = 2 · |E|. So |E| = 92625.

## Why the hypothesis is needed
To show that a {C3, C4}-free graph on 3250 vertices with 92625 edges exists, you have to construct one, and such a graph is forced to be a Moore graph. Here is the counting argument. Take any vertex x. Because there are no triangles and no 4-cycles, x, its neighbours, and the further neighbours reached through each neighbour are all distinct. So 1 + Σ_{y∼x} d(y) ≤ n. Summing over x gives n + Σ d(y)² ≤ n². By Cauchy-Schwarz, Σ d(y)² ≥ (2|E|)²/n = n · 57². With n = 3250 = 57² + 1 the two bounds meet. That forces every degree to be 57 and every vertex to be within distance 2 of every other. So the Result is mathematically equivalent to the existence of the degree-57 Moore graph, which is open. It cannot be proved without the wild hypothesis unless that open problem is settled.

```lean
/-- A graph with no triangles in which two distinct vertices never have two different
common neighbours; equivalently, a graph containing no 3-cycle and no 4-cycle. -/
def NoC3C4 {V : Type*} (G : SimpleGraph V) : Prop :=
  (∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) ∧
  (∀ u v w₁ w₂ : V, u ≠ v → G.Adj u w₁ → G.Adj w₁ v → G.Adj u w₂ → G.Adj w₂ v → w₁ = w₂)

/-- There is a graph on 3250 vertices with 92625 edges containing no 3-cycle and no 4-cycle. -/
def Result : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    NoC3C4 G ∧ G.edgeFinset.card = 92625
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says what the Lean Result says, and nothing more. NoC3C4 means triangle-free and no two distinct vertices share two different neighbours, which together mean no C3 and no C4. The edge count is 3250·57/2 = 92625. Both are stated correctly.
- **FROM_WILD:** No. The Result is just the hypothesis said another way. The submission's own counting argument (Hoffman–Singleton / Erdős–Rényi–Sós style, n + Σd² ≤ n² plus Cauchy–Schwarz) shows that a {C3,C4}-free graph on k²+1 vertices with k(k²+1)/2 edges is exactly a k-regular Moore graph. That equivalence is classical, so the Result is the open problem renamed into extremal-graph language, not a new consequence. The proof only uses "girth 5" and the handshake lemma, so the hypothesis does very little work. The part that makes the hypothesis interesting (automorphism group of order at most 375, so not vertex-transitive) is never used. The truth of the Result rests on the open existence question only because the Result is that question.
- **NOVELTY:** Known. The link between extremal {C3,C4}-free graphs and Moore graphs is standard in the literature. Garnick–Kwong–Lazebnik note that the only regular triangle-free graphs among the extremal constructions they list are the Moore graphs. Saying ex(k²+1;{C3,C4}) = k(k²+1)/2 holds exactly when a Moore graph exists is folklore. I found no source that treats n=3250 specifically, but it is the same statement with k=57 plugged in.
- **Verdict:** Not worth keeping. It is a reformulation of the hypothesis, not a result that follows from it.

Sources:
- [Garnick–Kwong–Lazebnik, Extremal Graphs without Three-Cycles or Four-Cycles](https://www.dcs.gla.ac.uk/~pat/jchoco/extremal/papers/10.1.1.92.3502.pdf)
- [Slideshare copy of the same paper](https://www.slideshare.net/slideshow/1011923502/13736882)
- [On extremal numbers of the triangle plus the four-cycle (arXiv 2112.13689)](https://arxiv.org/abs/2112.13689)
- [Füredi–Simonovits, The history of degenerate (bipartite) extremal graph problems](https://arxiv.org/pdf/1306.5167)
- [Wikipedia: Moore graph](https://en.wikipedia.org/wiki/Moore_graph)
