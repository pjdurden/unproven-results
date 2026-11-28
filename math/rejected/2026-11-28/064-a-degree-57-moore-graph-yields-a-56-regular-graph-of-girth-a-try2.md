# A degree-57 Moore graph yields a 56-regular graph of girth at least 5 on 3192 vertices

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [064-a-degree-57-moore-graph-yields-a-56-regular-graph-of-girth-a-try2.lean](064-a-degree-57-moore-graph-yields-a-56-regular-graph-of-girth-a-try2.lean)

## Result

There is a graph on 3192 vertices in which every vertex has degree 56, there are no triangles, and no two distinct vertices have two common neighbours (so there are no 4-cycles either). So the graph has girth at least 5, and the (56,5)-cage has at most 3192 vertices. That is only 55 more than the Moore bound 56² + 1 = 3137.

## How it follows from the hypothesis

Let G be the Moore graph. It is 57-regular with girth 5 and diameter 2. Fix a vertex v.

1. **No triangles (`tri_free_of_girth`).** If a–b–c–a were a triangle, the walk a→b→c→a would be a cycle of length 3. Girth 5 would then give 5 ≤ 3, which is false.
2. **At most one common neighbour (`c4_free_of_girth`).** Suppose distinct a and b had two different common neighbours c and d. Then a→c→b→d→a would be a cycle of length 4, which girth 5 rules out.
3. **Non-adjacent vertices share a neighbour (`common_nbr_of_diam`).** Diameter 2 means the eccentric diameter is finite, so any two vertices are joined by a walk whose length is their distance, which is at most 2. If a and b are distinct and not adjacent, checking the cases shows this walk is exactly a→c→b.
4. **Counting the far set (`card_far`).** Let F be the set of vertices that are neither v nor adjacent to v. The vertices outside F are v and its 57 neighbours, so |F| = 3250 − 58 = 3192.
5. **Degrees inside F (`deg_in_far`).** Take w in F. It has 57 neighbours in G, and v is not one of them. By steps 2 and 3, exactly one of them is adjacent to v. So w has exactly 56 neighbours in F.
6. **The graph (`degree_comap_subtype`, `far_graph`).** Let H be the subgraph of G induced on F. By step 5, H is 56-regular. Steps 1 and 2 carry over to H. Putting in degree 57 gives the numbers 3192 and 56.

## Why the hypothesis is needed

Steps 3 and 5 need the full Moore structure. Every vertex at distance 2 from v must meet the neighbourhood of v in exactly one vertex, and that is what makes the induced graph regular. No 56-regular graph of girth at least 5 is known this close to the Moore bound 3137. Proving the Result outright would give a new upper bound on the (56,5)-cage, which is open.

```lean
/-- There is a 56-regular graph on 3192 vertices with no triangle in which any two
distinct vertices have at most one common neighbour; i.e. a 56-regular graph of
girth at least 5 on 3192 vertices. -/
def Result : Prop :=
  ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
    Fintype.card V = 3192 ∧ H.IsRegularOfDegree 56 ∧
    (∀ a b c : V, H.Adj a b → H.Adj b c → ¬ H.Adj a c) ∧
    (∀ a b c d : V, a ≠ b → H.Adj a c → H.Adj b c → H.Adj a d → H.Adj b d → c = d)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**Match.** The English text says what `Result` says: there is a 56-regular graph on 3192 vertices with no triangles, in which any two distinct vertices have at most one common neighbour. That is the same as girth ≥ 5. It adds two remarks. First, that the (56,5)-cage has at most 3192 vertices. Second, that 3192 is 55 above the Moore bound 3137. Both are correct. The graph must have girth exactly 5, because the girth-6 Moore bound for degree 56 is 2(1 + 55 + 55²) = 6162, which is more than 3192. Neither remark claims more than `Result` gives.

**From the wild part.** The hypothesis does real work here. Diameter 2 together with girth 5 forces every vertex at distance 2 from v to have exactly one neighbour next to v, and that is what makes the induced graph regular. A 56-regular graph of girth 5 on 3192 vertices does not follow from published constructions that I know of. The standard algebraic constructions give much larger bounds for k = 56, roughly around 2k², and none of the sources I found lists a (56,5) bound near 3192. So `Result` would improve an open cage bound, and its truth depends on the degree-57 Moore graph existing. It is not decorative or merely instantiated. It is still a cheap consequence, though: the general Moore graph argument with k = 57 plugged in.

**Novelty: this is a known construction.** Deleting a vertex and its neighbourhood from a girth-5 Moore graph of degree k gives a (k−1)-regular graph of girth ≥ 5 on k² − k vertices. Two familiar examples:
- Petersen graph → a 6-cycle.
- Hoffman–Singleton graph → a 6-regular girth-5 graph on 42 vertices.

Taking k = 57 gives exactly this `Result`. Saying that a degree-57 Moore graph would give a (56,5)-graph on 3192 vertices is just this standard construction with k = 57. My search found no source that states the 3192 figure explicitly. I did not check the current (56,5) entry in the Dynamic Cage Survey. The mathematics is not new, and conditional on an open existence question. I don't think it is worth keeping as a new result.

Searches: "Moore graph degree 57 delete vertex and neighbourhood (56,5)-cage upper bound 3192"
- [Moore graph (Wikipedia)](https://en.wikipedia.org/wiki/Moore_graph)
- [Cages and cyclic connectivity, arXiv 2503.07400](https://arxiv.org/pdf/2503.07400)
- [New small regular graphs of given girth, arXiv 2511.07247](https://arxiv.org/pdf/2511.07247)
- [Degree diameter problem (Wikipedia)](https://en.wikipedia.org/wiki/Degree_diameter_problem)
