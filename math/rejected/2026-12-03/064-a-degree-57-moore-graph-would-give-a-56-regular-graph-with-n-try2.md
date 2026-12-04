# A degree-57 Moore graph would give a 56-regular graph with no 3- or 4-cycles on only 3192 vertices

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [064-a-degree-57-moore-graph-would-give-a-56-regular-graph-with-n-try2.lean](064-a-degree-57-moore-graph-would-give-a-56-regular-graph-with-n-try2.lean)

## Result
Assume the degree-57 Moore graph exists. Then there is a 56-regular graph on exactly 3192 vertices with no triangles and no 4-cycles, so its girth is at least 5.

Any 56-regular graph of girth at least 5 needs at least 1 + 56 + 56·55 = 3137 vertices (the Moore bound). This graph would have only 55 vertices more than that minimum.

## How it follows from the hypothesis
1. **No triangles.** Girth 5 rules out triangles. A triangle a, b, c would be a 3-cycle, and `IsCycle.girth_le_length` would then give 5 ≤ 3 (`no_tri`).
2. **No 4-cycles.** A closed walk a, b, c, d, a with a ≠ c and b ≠ d would be a 4-cycle, giving 5 ≤ 4 (`no_quad`).
3. **Common neighbours.** Diameter 2 means the extended diameter is finite and equals 2. So two distinct non-adjacent vertices are joined by a walk of length at most 2. A walk of length 0 or 1 is impossible here, so the walk has length exactly 2 and the two vertices share a neighbour (`common_nbr`).
4. **The 3192 vertices.** Fix vertex 0 and let T be 0 together with its 57 neighbours, so |T| = 58. Let H be the graph induced on the 3250 − 58 = 3192 vertices outside T (`cutGraph`). H keeps the properties from steps 1 and 2.
5. **Each vertex of H has degree 56.** Let a be a vertex of H. By step 3, a has a common neighbour x with 0. Every other neighbour y of a lies outside T:
   - y = 0 is impossible, because a is not adjacent to 0.
   - If y were adjacent to 0 with y ≠ x, then 0, x, a, y, 0 would be a 4-cycle, which step 2 rules out.

   So the neighbours of a in H are exactly its 57 neighbours in G with x removed, which gives degree 56.

## Why the hypothesis is needed
The Result says a specific near-extremal girth-5 graph exists: 56-regular and only 55 vertices above the Moore bound. The proof gets all of this structure from the Moore graph. Girth 5 rules out the short cycles. Diameter 2 forces every vertex outside T to have exactly one neighbour inside T, and that is what makes the deleted graph regular.

```lean
/-- A 56-regular graph on 3192 vertices with no triangles and no 4-cycles
(girth at least 5), only 55 vertices above the Moore bound 3137. -/
def Result : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    Fintype.card V = 3192 ∧ G.IsRegularOfDegree 56 ∧
    (∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) ∧
    (∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
        a = c ∨ b = d)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.** The English claim fits the Lean `Result`: a 56-regular graph on exactly 3192 vertices with no triangles and no 4-cycles. In Lean the 4-cycle condition reads "`a = c ∨ b = d`", which is the right encoding of "no 4-cycle". The remarks about the Moore bound (3137, 55 above it) are true commentary and add nothing beyond `Result`. One small point: `Result` uses an arbitrary type `V` rather than `Fin 3192`, which changes nothing.

**FROM_WILD.** The result does need the hypothesis: no known (56,5)-graph is anywhere near 3192 vertices, so it doesn't follow from existing mathematics. But it is only a weaker corollary of the hypothesis. The construction is the standard one: delete a vertex together with its neighbours from a Moore graph of degree k and girth 5. What remains is (k−1)-regular with girth at least 5 on k² − k vertices. For k = 57 that is 57·56 = 3192.
- This is a textbook exercise, done in general and then applied to k = 57. Applied to the Petersen graph it gives a 6-cycle, and applied to Hoffman–Singleton it gives a 6-regular graph on 42 vertices.
- Nothing specific to degree 57 is used. The "wild" content (the low-symmetry structure, |Aut| ≤ 375) plays no part.
- The result is strictly weaker than the hypothesis. It would just be a bound of 3192 on the (56,5)-cage problem that holds if the hypothesis does.

This is a special case of a known general fact, so it does not count as a real use of the wild hypothesis. Not worth keeping.

**NOVELTY.** I found no source that states this exact (56,5)-graph on 3192 vertices. The vertex-deletion idea behind it is folklore in the cage literature: deletion constructions give bounds such as n(41,5) ≤ 2664 (arXiv 1508.01569). Wikipedia notes a related Hoffman–Singleton fact: deleting the two ends of an edge and their neighbours leaves the Sylvester graph. Search: "Moore graph delete closed neighborhood vertex (k-1)-regular girth 5 graph order k^2-k cage upper bound 57".

Sources:
- [Moore graph – Wikipedia](https://en.wikipedia.org/wiki/Moore_graph)
- [Hoffman–Singleton graph – Wikipedia](https://en.wikipedia.org/wiki/Hoffman%E2%80%93Singleton_graph)
- [New families of small regular graphs of girth 5 (arXiv 1508.01569)](https://arxiv.org/pdf/1508.01569)
- [Families of Small Regular Graphs of Girth 5 (arXiv 1111.3277)](https://arxiv.org/pdf/1111.3277)
- [Cages and cyclic connectivity (arXiv 2503.07400)](https://arxiv.org/pdf/2503.07400)
- [New small regular graphs of given girth (arXiv 2511.07247)](https://arxiv.org/pdf/2511.07247)
