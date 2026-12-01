# A degree-57 Moore graph would give a 56-regular graph of girth at least 5 on 3192 vertices

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [064-a-degree-57-moore-graph-would-give-a-56-regular-graph-of-gir-try2.lean](064-a-degree-57-moore-graph-would-give-a-56-regular-graph-of-gir-try2.lean)

## Result
There is a simple graph on exactly 3192 vertices with these properties:
- every vertex has exactly 56 neighbours;
- it has no triangles;
- two distinct vertices never have two different common neighbours, so it has no 4-cycles.

Together these say the graph is 56-regular with girth at least 5. The Moore bound says such a graph needs at least 1 + 56² = 3137 vertices. This graph would come within 55 vertices of that bound. Taking a smallest 56-regular graph of girth 5 (a (56,5)-cage), it would have at most 3192 vertices.

## How it follows from the hypothesis
1. **Girth 5 gives no triangles.** Take a 57-regular graph G on 3250 vertices with girth 5 and diameter 2. A triangle a-b-c-a is a cycle walk of length 3, so the girth would be at most 3. So there are no triangles (`tri_free`).
2. **Girth 5 gives at most one common neighbour.** Suppose a ≠ b had two different common neighbours c and d. Then a-c-b-d-a is a cycle walk of length 4, so the girth would be at most 4 (`c4_free`).
3. **Diameter 2 gives at least one common neighbour.** Diameter 2 means the extended diameter is finite. So any two vertices are reachable from each other at distance at most 2. For distinct non-adjacent u and w, a shortest walk therefore has length exactly 2, and its middle vertex is a common neighbour (`exists_common_nbr`).
4. **Delete a vertex and its neighbours.** Fix a vertex v. Let T be v together with its 57 neighbours, so |T| = 58. The remaining vertices form a set of size 3250 − 58 = 3192. Let H be the induced graph on them (`comap Subtype.val`).
5. **Every remaining vertex loses exactly one neighbour.** Take x outside T. Then x ≠ v and x is not adjacent to v. A neighbour of x lies in T exactly when it is a common neighbour of x and v. By steps 2 and 3 there is exactly one such vertex. So x keeps 57 − 1 = 56 neighbours in H.
6. **H keeps the girth conditions.** H is an induced subgraph of G, so steps 1 and 2 still hold in H.

## Why the hypothesis is needed
The Moore bound forces a 56-regular graph of girth 5 to have at least 3137 vertices. No construction of such a graph with anywhere near that few vertices is known: known constructions for degrees this large are much bigger. So Result cannot be obtained by building a graph directly.

The proof uses all three parts of the hypothesis:
- regularity of degree 57 gives the counts 58 and 56;
- girth 5 gives uniqueness of common neighbours and is inherited by H;
- diameter 2 gives existence of a common neighbour, which is what makes every remaining vertex lose exactly one neighbour.

No converse is claimed.

```lean
/-- A 56-regular simple graph of girth at least 5 on exactly 3192 vertices: every vertex has
56 neighbours, there are no triangles, and two distinct vertices never share two different
common neighbours (no 4-cycles). -/
def Result : Prop :=
  ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V),
    Fintype.card V = 3192 ∧
    (∀ a, Nat.card {b // H.Adj a b} = 56) ∧
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj a c) ∧
    (∀ a b c d, a ≠ b → H.Adj a c → H.Adj c b → H.Adj a d → H.Adj d b → c = d)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English Result says what the Lean `Result` says. The Lean has a 3192-vertex type, every vertex has exactly 56 neighbours, there are no triangles, and two distinct vertices share at most one common neighbour. Calling that "56-regular, girth ≥ 5" is accurate. The other claims are arithmetic or follow directly. 1 + 56² = 3137, and 3192 − 3137 = 55. The (56,5)-cage would then have at most 3192 vertices. Nothing beyond Result is claimed. One weak spot: "known constructions for degrees this large are much bigger" is about the literature and is not part of Result. It is roughly right. The constructions I know of in the cage literature (e.g. [arXiv 1111.3277](https://arxiv.org/pdf/1111.3277), [arXiv 2511.07247](https://arxiv.org/pdf/2511.07247)) give about 2q² vertices for degree near a prime power q. That is several thousand vertices, far above 3192.
- **From the wild part.** The hypothesis does real work. Regularity, girth 5 and diameter 2 are all needed so that every vertex outside the removed set loses exactly one neighbour. No known mathematics gives a 56-regular girth-5 graph on 3192 vertices without it. So I can't call the use trivial or decorative, and Result is not a restatement of the hypothesis.
  - Hostile caveat: Result is strictly weaker than the hypothesis. It comes from the standard textbook operation on a girth-5 Moore graph of degree k: delete a vertex and its neighbours, and a (k−1)-regular graph of girth ≥ 5 on k² − k vertices remains. With the Hoffman–Singleton graph (degree 7), this gives the well-known 42-vertex 6-regular girth-5 graph. Here it is applied with k = 57.
  - It does not touch the "wild" part as stated, which is the low symmetry (automorphism group of order at most 375). It is the routine first corollary that anyone working on cages would write down. I'd rate it valid but of very little value.
- **Novelty.** Searches:
  - "Moore graph degree 57 delete vertex and neighbours (56,5)-cage 3192 vertices"
  - "cages girth 5 excision Moore graph remove vertex and its neighbours (k-1)-regular k²−k vertices"

  Neither search found a source stating "3192" for k = 57 explicitly. The general construction is folklore, though. It is the classic route to (k−1, 5)-graphs on k² − k vertices from Moore graphs, and it is the basic step behind excision methods in the cage surveys (Exoo–Jajcay dynamic survey DS16, [combinatorics.org](https://www.combinatorics.org/files/Surveys/ds16/ds16v3-2013.pdf)).
  - [arXiv 2401.15539](https://arxiv.org/pdf/2401.15539) works with a closely related subgraph: two vertices and their neighbourhoods removed, giving a (k−2)-regular graph of order k(k−1).
  - Putting k = 57 into a known general statement is not new, so I marked it KNOWN.
- **Verdict.** Not worth keeping as a result. It is correct and conditional on the hypothesis, but it is a routine, already-known corollary of the standard deletion.

Sources:
- [Moore graph – Wikipedia](https://en.wikipedia.org/wiki/Moore_graph)
- [Cages and cyclic connectivity (arXiv 2503.07400)](https://arxiv.org/pdf/2503.07400)
- [A note on girth-diameter cages (arXiv 2401.15539)](https://arxiv.org/pdf/2401.15539)
- [Exoo–Jajcay, Dynamic Cage Survey DS16](https://www.combinatorics.org/files/Surveys/ds16/ds16v3-2013.pdf)
- [Families of Small Regular Graphs of Girth 5 (arXiv 1111.3277)](https://arxiv.org/pdf/1111.3277)
- [New small regular graphs of given girth (arXiv 2511.07247)](https://arxiv.org/pdf/2511.07247)
