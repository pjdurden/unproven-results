# A degree-57 Moore graph would give a 3250-vertex graph with no triangles or 4-cycles and 92625 edges

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [064-a-degree-57-moore-graph-would-give-a-3250-vertex-graph-with-try1.lean](064-a-degree-57-moore-graph-would-give-a-3250-vertex-graph-with-try1.lean)

## Result
There is a simple graph on 3250 vertices with exactly 92625 edges that contains no triangle and no 4-cycle.

This is an extremal statement about graphs of girth at least 5. A graph on n vertices with no 3-cycles and no 4-cycles has at most n·√(n−1)/2 edges. For n = 3250 that bound is exactly 3250·57/2 = 92625. The Result therefore says the bound is reached at n = 3250. Without the hypothesis, no construction is known that gets this many edges on 3250 vertices with no 3- or 4-cycles.

## How it follows from the hypothesis
1. Take the Moore graph G on `Fin 3250`. It is 57-regular, has girth 5 and diameter 2, and comes with its decidable adjacency instance. The diameter condition is not used.
2. `girth` is the natural-number truncation of the extended girth `egirth`. Since `girth = 5 ≠ 0`, `egirth` cannot be infinite. So `egirth = 5` (`egirth_eq_five_of_girth`).
3. Any cycle `w` satisfies `egirth ≤ length w`. So with `egirth = 5`, no closed walk that is a cycle can have length 4 or less (`no_short_cycle`).
4. Edge count: by the handshake lemma, the sum of the degrees is twice the number of edges. Every degree is 57, so the sum is 3250·57 = 185250, and the graph has 92625 edges.
5. No triangle: given a, b, c with a~b, b~c, c~a, the closed walk a→b→c→a has length 3. Its vertices are distinct because adjacent vertices differ, and its three edges are distinct. So it is a cycle, which step 3 rules out.
6. No 4-cycle: given a~b~c~d~a with a ≠ c and b ≠ d, the closed walk a→b→c→d→a has length 4. Its vertices are distinct, and the edge ab differs from bc, cd and da. So it is a cycle, which step 3 rules out. Hence a = c or b = d.

## Why the hypothesis is needed
The Result is the equality case of the girth-5 edge bound ex(n; C3, C4) ≤ n√(n−1)/2 at n = 3250. Mathematically, reaching that bound forces every vertex to have degree √(n−1) = 57 and forces diameter 2. So the Result holds exactly when a degree-57 Moore graph exists, which is an open problem. No known construction gets this many edges. Polarity-type constructions near this size reach far fewer edges, because q = 56 and q = 57 are not prime powers. A finite search on 3250 vertices is also far out of reach. So the edge count can only come from the hypothesized graph.

```lean
/-- `G` contains no triangle. -/
def NoTriangle {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False

/-- `G` contains no 4-cycle: any closed walk `a b c d a` along edges repeats a vertex. -/
def NoSquare {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d

/-- The girth-5 edge bound `n * sqrt (n - 1) / 2` is attained at `n = 3250`:
some graph on 3250 vertices with no triangles and no 4-cycles has 92625 edges. -/
def Result : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.edgeFinset.card = 92625 ∧ NoTriangle G ∧ NoSquare G
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as the Lean `Result`: a graph on 3250 vertices with exactly 92625 edges, no triangle and no 4-cycle. `NoSquare` (a = c or b = d) is the right way to say "no C4" for a simple graph. The extra remarks in the write-up are background, not part of the claim. They are correct: 3250·57/2 = 92625, and the Result holds exactly when a Moore graph exists.
- **From the wild part.** No. The Result is the hypothesis restated. It is a classical theorem (Hoffman–Singleton, Erdős–Rényi–Sós) that a graph on n vertices with girth at least 5 has at most n√(n−1)/2 edges, with equality only for K1 or a diameter-2 Moore graph. So the Result is just the textbook edge-count description of "a 57-regular Moore graph exists." It is a weaker form of the hypothesis that turns out to be equivalent, not a consequence of it. The proof uses only existence, 57-regularity and girth 5, which is the open existence question itself. The "wild" part of the entry, that such a graph would have an automorphism group of order at most 375 and so would not be vertex-transitive, is never used. Steps 1–6 are the handshake lemma plus unpacking the definition of girth. This falls under "restatement or special case."
- **Novelty.** This is a well-known textbook equivalence. One search turned it up at once as Theorem 2.1 in Garnick–Kwong–Lazebnik, "Extremal graphs without three-cycles or four-cycles": f(v) ≤ v√(v−1)/2, with equality only for K1 or a diameter-2 Moore graph. The same source lists d ∈ {1, 2, 3, 7, 57} as the only possible degrees.
- **Verdict.** Not worth keeping. It is a known equivalent reformulation of the hypothesis, and it does not use the unusual part (the low symmetry) at all.

Sources:
- [Garnick–Kwong–Lazebnik, Extremal graphs without 3- and 4-cycles (PDF)](https://www.dcs.gla.ac.uk/~pat/jchoco/extremal/papers/10.1.1.92.3502.pdf)
- [girth paper (PDF)](https://www.dcs.gla.ac.uk/~pat/jchoco/extremal/papers/girth%5b1%5d.pdf)
- [Extremal Graphs without Three-Cycles or Four-Cycles (slides)](https://www.slideshare.net/slideshow/1011923502/13736882)
- [Improved lower bounds on max size of girth-5 graphs, arXiv 2508.05562](https://arxiv.org/abs/2508.05562)
- [Moore graph – Wikipedia](https://en.wikipedia.org/wiki/Moore_graph)
