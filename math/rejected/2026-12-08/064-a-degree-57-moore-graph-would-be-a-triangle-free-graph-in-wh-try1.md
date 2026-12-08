# A degree-57 Moore graph would be a triangle-free graph in which every two non-adjacent vertices have exactly one common neighbour

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [064-a-degree-57-moore-graph-would-be-a-triangle-free-graph-in-wh-try1.lean](064-a-degree-57-moore-graph-would-be-a-triangle-free-graph-in-wh-try1.lean)

## Result
There is a graph on 3250 vertices with the following three properties:
- every vertex has exactly 57 neighbours;
- it has no triangles;
- any two distinct non-adjacent vertices have exactly one common neighbour.

In other words, it is a strongly regular graph with parameters (3250, 57, 0, 1).

## How it follows from the hypothesis
1. **No triangles.** A triangle u, v, w gives a closed walk u to v to w to u. Its three vertices are distinct and its three edges are distinct, so it is a cycle of length 3. That would make the girth at most 3, but the girth is 5.
2. **At most one common neighbour.** Suppose u and v are distinct and both a and b are common neighbours, with a different from b. Then u to a to v to b to u is a cycle of length 4. All four vertices are distinct, because adjacent vertices are distinct and we assumed u ≠ v and a ≠ b. That would make the girth at most 4, which is again a contradiction.
3. **The graph is connected.** The diameter is 2, which is not 0, so the extended diameter is finite. Mathlib then gives that the graph is connected.
4. **At least one common neighbour.** Take distinct, non-adjacent u and v. Their distance is at most the diameter, which is 2. It is not 0 because u ≠ v, and it is not 1 because they are not adjacent. So a shortest walk from u to v has exactly length 2. Taking that walk apart gives a vertex w with u adjacent to w and w adjacent to v.
5. **Putting it together.** Steps 2 and 4 give exactly one common neighbour. Step 1 gives no triangles. The 57-regularity carries over unchanged.

## Why the hypothesis is needed
Every graph with these properties is itself a Moore graph of degree 57, so the Result holds exactly when the hypothesis holds. The reason is that a common neighbour for every non-adjacent pair forces diameter 2, and the absence of triangles and of 4-cycles forces girth 5. So proving the Result outright would settle the open question of whether the degree-57 Moore graph exists. The constraints really are used: girth 5 supplies the triangle-freeness and the uniqueness, and diameter 2 supplies the existence of a common neighbour.

```lean
/-- A 57-regular graph on 3250 vertices with no triangles, in which any two
distinct non-adjacent vertices have exactly one common neighbour
(a strongly regular graph with parameters (3250, 57, 0, 1)). -/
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
NOTES: This should not be kept.

- **Match:** The English claim matches the Lean `Result` exactly: a 57-regular graph on 3250 vertices, triangle-free, where every distinct non-adjacent pair has exactly one common neighbour. That is srg(3250, 57, 0, 1). The English adds nothing beyond this.

- **From the wild part:** No. The Result is the same claim as the Hypothesis in different words. The writeup admits this itself: "the Result holds exactly when the hypothesis holds." Saying that a girth-5, diameter-2 Moore graph of degree k is the same thing as an srg(k²+1, k, 0, 1) is the standard textbook definition (Hoffman–Singleton, 1960). So the Result is the definition, not a consequence of it. The "wild" part of the hypothesis is the low symmetry, an automorphism group of order at most 375. Nothing in the proof uses it. The proof just takes apart the definitions of girth and diameter. This is a restatement of the hypothesis, not something derived from it.

- **Novelty:** Known. The equivalence to srg(3250, 57, 0, 1) is classical and appears in the Wikipedia article listed as the source. Whether the graph exists is still open:
  - Makhnev (2020) claimed it does not exist.
  - Faber and Keegan (2022) dispute that proof and say the question is still open.
  - Smith and Montemanni (Axioms, 2026) say the evidence against existence is strong but there is no proof yet.
  None of this changes the verdict: the Lean theorem contributes nothing new.

Search: one web search, "Moore graph degree 57 strongly regular graph (3250,57,0,1) equivalent girth 5 diameter 2".

Sources:
- [Moore graph (Wikipedia)](https://Www.Wikipedia.org/wiki/Moore_graph)
- [Makhnev, Moore graph with parameters (3250,57,0,1) does not exist, arXiv:2010.13443](https://arxiv.org/abs/2010.13443)
- [Faber and Keegan, Existence of a Moore graph of degree 57 is still open, arXiv:2210.09577](https://arxiv.org/abs/2210.09577)
- [Smith and Montemanni, Axioms 2026](https://iris.unimore.it/retrieve/07e178c3-caa2-4fbe-8849-884c07027c7a/axioms-15-00332-1.pdf)
