# A degree-57 Moore graph gives a 57-regular graph on 3250 vertices that is triangle-free and in which every two nonadjacent vertices have exactly one common neighbour

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [064-a-degree-57-moore-graph-gives-a-57-regular-graph-on-3250-ver-try1.lean](064-a-degree-57-moore-graph-gives-a-57-regular-graph-on-3250-ver-try1.lean)

## Result
There is a simple graph on 3250 vertices with these three properties:
1. Every vertex has degree 57.
2. No two adjacent vertices have a common neighbour, so the graph has no triangle.
3. Every two distinct nonadjacent vertices have exactly one common neighbour.

In other words, a strongly regular graph with parameters (3250, 57, 0, 1) exists. Each nonadjacent pair is joined by a unique path of length 2.

## How it follows from the hypothesis
1. `girth = 5` means the extended girth, after truncation to a natural number, equals 5. If the extended girth is infinite, then 5 ≤ it trivially. Otherwise it equals its truncation, which is 5. Either way, 5 ≤ egirth (`five_le_egirth`).
2. So every cycle has length at least 5 (`cycle_len`).
3. A triangle a, b, c would give a cycle of length 3: the walk a→b→c→a is a cycle because its vertices and edges are distinct. That contradicts step 2 (`no_triangle`), which gives property 2.
4. Suppose a ≠ b, x ≠ y, and a~x~b~y~a. Then the walk a→x→b→y→a is a cycle of length 4, which also contradicts step 2 (`no_square`). So two distinct vertices have at most one common neighbour.
5. `diam = 2` means the extended diameter is finite and equals 2. So every extended distance is at most 2, and each pair u, v is joined by a walk of length at most 2 (`walk_le_two`).
6. Take u ≠ v nonadjacent and a walk between them of length at most 2. Length 0 would force u = v, and length 1 would make them adjacent. So the walk has length exactly 2, and its middle vertex is a common neighbour (`common_nbr`).
7. Steps 4 and 6 together give exactly one common neighbour, which is property 3. Regularity is carried over from the hypothesis.

## Why the hypothesis is needed
Properties 1 to 3 pin the graph down completely. Counting gives 1 + 57 + 57·56 = 3250 vertices, and such a graph has girth 5 and diameter 2. So the Result is a true reformulation of the existence of a Moore graph of degree 57, which is an open problem. It cannot be proved without the hypothesis, because that would settle the problem. In the proof, the girth gives the "no triangle" and "at most one common neighbour" parts, and the diameter gives "at least one common neighbour".

```lean
/-- A strongly regular graph with parameters (3250, 57, 0, 1): 57-regular, triangle-free,
and every two distinct nonadjacent vertices have exactly one common neighbour. -/
def Result : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧
    (∀ u v w : Fin 3250, G.Adj u v → G.Adj v w → ¬ G.Adj u w) ∧
    (∀ u v : Fin 3250, u ≠ v → ¬ G.Adj u v → ∃! w, G.Adj u w ∧ G.Adj w v)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English matches Result exactly: 57-regular on Fin 3250, no triangle (u~v~w → ¬u~w), and every two distinct nonadjacent vertices have exactly one common neighbour. The extra commentary about equivalence is also correct.

It isn't worth keeping. Result is just the textbook restatement of the hypothesis. It has been standard since Hoffman–Singleton (1960) that a diameter-2 Moore graph of degree k is the same thing as an srg(k²+1, k, 0, 1). The proof turns "girth 5" into "no triangles or 4-cycles" and "diameter 2" into "nonadjacent vertices share a neighbour". It uses nothing about degree 57 or the unexplained part of the hypothesis. Even the write-up concedes Result is "a true reformulation" of the hypothesis. Restating the hypothesis gets a NO under the criteria. The "wild" consequence the hypothesis lists (automorphism group of order ≤ 375, so not vertex-transitive) isn't touched at all.

Novelty: the (3250,57,0,1) equivalence is in Wikipedia and every survey. One web search ("Moore graph diameter 2 equivalent strongly regular graph parameters (n,k,0,1) degree 57") confirmed it. The existence question itself is still open; Faber–Keegan (2022) argue Makhnev's 2020 disproof is flawed.

Sources:
- [Wikipedia: Moore graph](https://en.wikipedia.org/wiki/Moore_graph)
- [Faber & Keegan, "Existence of a Moore graph of degree 57 is still open" (arXiv:2210.09577)](https://arxiv.org/abs/2210.09577)
- [Makhnev, arXiv:2010.13443](https://arxiv.org/abs/2010.13443)
- [Wikipedia: Degree diameter problem](https://en.wikipedia.org/wiki/Degree_diameter_problem)
