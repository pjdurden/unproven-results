# A Moore graph of degree 57 would give a 56-regular girth-5 graph on 3192 vertices

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [064-a-moore-graph-of-degree-57-would-give-a-56-regular-girth-5-g-try2.lean](064-a-moore-graph-of-degree-57-would-give-a-56-regular-girth-5-g-try2.lean)

## Result
There is a simple graph H on 3192 vertices with these three properties:
- every vertex has degree 56;
- H has no triangles;
- any two distinct vertices have at most one common neighbour, so H has no 4-cycles.

So H has girth at least 5. The Moore bound for degree 56 is 56² + 1 = 3137, so H would be a (56,5)-graph only 55 vertices above that bound. In the Lean statement, the vertex type is any finite type with 3192 elements.

## How it follows from the hypothesis
1. **No short cycles.** `girth = 5` means every cycle has length at least 5. This uses `egirth ≤ length` for a cycle. `egirth` is finite because `girth = egirth.toNat = 5 ≠ 0`.
2. **No triangles.** If x, y, z were pairwise adjacent, the closed walk x→y→z→x would be a cycle of length 3. Step 1 rules this out.
3. **At most one common neighbour.** If distinct x and y had distinct common neighbours a and b, the closed walk x→a→y→b→x would be a cycle of length 4. Step 1 rules this out.
4. **Common neighbours from diameter 2.** `diam = 2` means `ediam` is finite and equals 2. Take two distinct vertices that are not adjacent. If they had no common neighbour, every walk between them would have length at least 3. Then `edist ≥ 3 > 2 ≥ ediam`, which is impossible.
5. **Building H.** Fix a vertex v. Delete v and its 57 neighbours, and let H be the graph induced on the remaining vertices (`comap` of the subtype inclusion).
6. **Vertex count.** The deleted set is the complement of H's vertex set and has 58 elements. So H has 3250 − 58 = 3192 vertices.
7. **Degrees.** Take a remaining vertex w. It is not adjacent to v, so by step 4 it has a neighbour c among v's neighbours, and by step 3 that neighbour is unique. Every other G-neighbour x of w stays in H:
   - x ≠ v, because w is not adjacent to v;
   - x is not adjacent to v, because otherwise x would be a second common neighbour of v and w.

   So w's neighbours in H are exactly its G-neighbours minus c, which gives degree 57 − 1 = 56.
8. **Girth inherited.** H is an induced subgraph of G, so it keeps the properties from steps 2 and 3.

## Why the hypothesis is needed
The Result says that a specific graph exists: a 56-regular graph of girth at least 5 on 3192 vertices, only 55 above the Moore bound of 3137. Building (k,5)-graphs this close to the Moore bound is the open cage problem. Nothing in Mathlib or in elementary counting gives such a graph. The proof gets one only by cutting it out of the hypothetical Moore graph, and it uses every part of the hypothesis:
- **Girth 5** rules out triangles and 4-cycles in H.
- **Diameter 2** makes each remaining vertex lose exactly one neighbour, so H is regular.
- **Degree 57 and 3250 vertices** give exactly 3192 vertices.

```lean
/-- A 56-regular graph on 3192 vertices with no triangles and in which any two distinct
vertices have at most one common neighbour (so its girth is at least 5). -/
def Result : Prop :=
  ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
    Fintype.card V = 3192 ∧ H.IsRegularOfDegree 56 ∧
    (∀ x y z : V, H.Adj x y → H.Adj y z → ¬ H.Adj x z) ∧
    (∀ x y : V, x ≠ y → ∀ a b : V,
      H.Adj x a → H.Adj a y → H.Adj x b → H.Adj b y → a = b)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean statement. In Lean, the Result is a 56-regular graph on 3192 vertices with no triangles, where any two distinct vertices have at most one common neighbour. That means no cycles of length 3 or 4, so girth is at least 5, which is what the English says. The arithmetic checks: 56² + 1 = 3137 and 3192 − 3137 = 55. The English does not claim more than the Lean statement.
- **Why FROM_WILD is NO.** The Result is true only if the degree-57 Moore graph exists. Known constructions of girth-5 graphs come nowhere near 3192 vertices at degree 56; the best general constructions (Jørgensen-type, Abajo–Balbuena–Bendala) are around 2q² in size. So in a narrow sense the Result does depend on the hypothesis. But it gets that dependence from a standard trick: delete one vertex and its neighbourhood from a Moore graph, which leaves a (k−1)-regular graph of girth at least 5 on k² + 1 − (k+1) vertices. Applied to the Hoffman–Singleton graph, this gives the known 6-regular, 42-vertex girth-5 graph. Here it is just the k = 57 case. It is a weakening of the hypothesis that follows from it in one step. It leaves out the "wild" part completely: the claim that the automorphism group has order at most 375, which is what made the entry interesting. It also adds nothing new: if the Moore graph exists, this is an immediate corollary; if it does not, the statement is empty. Under the rubric (hypothesis used in an instantiated or routine way, special case of a standard deletion lemma), this is NO.
- **Novelty.** The deletion construction is well known in the cage and degree–diameter literature. My search found no source that applies it to k = 57 by name, but it is a direct instance of a standard lemma, not a new result. It is not worth keeping.
- **Searches:** one query ("Moore graph degree 57 delete vertex and its neighbours (k-1)-regular girth 5 cage upper bound n(56,5)"). It confirmed that the (57,5) case is still open and found no recorded n(56,5) value anywhere near 3192.

Sources:
- [Moore graph (Wikipedia)](https://en.wikipedia.org/wiki/Moore_graph)
- [Degree diameter problem (Wikipedia)](https://en.wikipedia.org/wiki/Degree_diameter_problem)
- [Dynamic cage survey ds16 (EJC)](https://www.combinatorics.org/files/Surveys/ds16/ds16v2-2011.pdf)
- [New families of small regular graphs of girth 5 (arXiv 1508.01569)](https://arxiv.org/pdf/1508.01569)
- [New small regular graphs of given girth (arXiv 2511.07247)](https://arxiv.org/pdf/2511.07247)
- [Cages and cyclic connectivity (arXiv 2503.07400)](https://arxiv.org/pdf/2503.07400)
