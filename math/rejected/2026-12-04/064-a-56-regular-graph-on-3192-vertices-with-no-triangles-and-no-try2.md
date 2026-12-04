# A 56-regular graph on 3192 vertices with no triangles and no 4-cycles

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [064-a-56-regular-graph-on-3192-vertices-with-no-triangles-and-no-try2.lean](064-a-56-regular-graph-on-3192-vertices-with-no-triangles-and-no-try2.lean)

## Result
There is a graph on 3192 = 56·57 vertices in which every vertex has degree 56 and there are no triangles and no 4-cycles, so its girth is at least 5. For degree 56 the Moore bound is 1 + 56² = 3137 vertices, so this graph has only 55 vertices more than the bound.

## How it follows from the hypothesis
1. (`five_le_of_cycle`) Girth 5 means every cycle in G has length at least 5. This follows from `egirth_le_length` and `girth = egirth.toNat`.
2. (`no_triangle`, `no_square`) A triangle or a 4-cycle in G gives an explicit closed walk that is a cycle of length 3 or 4. That contradicts step 1.
3. (`exists_common`) Diameter 2 means G is connected and every distance is at most 2. Take a vertex x that is neither v nor a neighbour of v. A shortest walk from v to x cannot have length 0 or 1, so it has length 2. Its middle vertex is a common neighbour c of v and x.
4. (`far_degree`) The neighbours of x outside N[v] are exactly the neighbours of x other than c. Two neighbours of x adjacent to v would form a 4-cycle, which step 2 rules out. Since x has degree 57, x has exactly 56 neighbours outside N[v].
5. (`card_far`) The complement of N[v] = {v} ∪ N(v) has 3250 − 58 = 3192 vertices.
6. (`key`) Label those 3192 vertices by Fin 3192 and take the induced graph H, built with `comap` along the injective labelling. By step 4, H is 56-regular. Any triangle or 4-cycle in H would also be one in G, so by step 2 H has none.

## Why the hypothesis is needed
The result asks for a 56-regular graph of girth at least 5 with only 55 vertices more than the Moore bound. Known general constructions of large-degree girth-5 regular graphs, for example those from finite geometries, have far more vertices than the Moore bound. In the proof, the near-optimal size comes from the exact Moore structure. Diameter 2 together with girth 5 forces every vertex outside N[v] to lose exactly one edge when N[v] is deleted. That leaves a 56-regular graph with no short cycles.

```lean
/-- A 56-regular graph on 3192 vertices with no triangle and no 4-cycle. -/
def Result : Prop :=
  ∃ (H : SimpleGraph (Fin 3192)) (_ : DecidableRel H.Adj),
    H.IsRegularOfDegree 56 ∧
    (∀ a b c : Fin 3192, H.Adj a b → H.Adj b c → H.Adj c a → False) ∧
    (∀ u w₁ v w₂ : Fin 3192, u ≠ v → w₁ ≠ w₂ →
      H.Adj u w₁ → H.Adj w₁ v → H.Adj v w₂ → H.Adj w₂ u → False)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result says there is a 56-regular graph on Fin 3192 with no triangles. Its 4-cycle clause requires u≠v and w₁≠w₂. Because adjacency in a simple graph is irreflexive, those conditions are enough to make the 4-cycle genuine. So the English "56-regular, 3192 vertices, no triangles, no 4-cycles" is exactly what Result states. The added comment that 3192 − 3137 = 55 over the Moore bound is correct arithmetic and claims nothing more.
- **From the wild part.** The proof only uses the fact that a Moore graph exists. It deletes a closed neighbourhood N[v] from it. This is the textbook "delete N[v] from a Moore graph" construction, the same one that turns Hoffman–Singleton (7-regular on 50 vertices) into a 6-regular girth-5 graph on 40 vertices. It is a standard folklore way of getting excess and cage bounds from Moore graphs. The "wild" part listed for the hypothesis is the small automorphism group (order ≤ 375) and the lack of vertex-transitivity, and neither is used. Result is strictly weaker than the hypothesis and follows from it in one routine step. Without the hypothesis, the best known (56,5) constructions from finite geometries, of the Abreu–Funk–Labbate–Napolitano type, have about 2q² vertices with q ≈ 59. That is far more than 3192, so the hypothesis is genuinely needed for this bound. But the conclusion is only a known, mechanical corollary of "the 57-Moore graph exists", not a new consequence of anything surprising. Since I'm unsure, the rule says NO.
- **Novelty.** I ran one search ("Moore graph degree 57 delete vertex neighborhood (56,5)-graph 3192 vertices cage upper bound"). It found nothing about this specific 3192-vertex graph. The deletion technique, and the fact that the conditional bound follows from it, is standard knowledge in cage theory, so I rated it KNOWN.
- **Verdict.** Not worth keeping. It is a correct but routine weakening of the hypothesis.

Sources:
- [Moore graph (Wikipedia)](https://en.wikipedia.org/wiki/Moore_graph)
- [Cage (graph theory) (Wikipedia)](https://www.wikipedia.com/wiki/Cage_graph)
- [Cages and cyclic connectivity (arXiv 2503.07400)](https://arxiv.org/pdf/2503.07400)
- [arXiv 1508.01569](https://arxiv.org/abs/1508.01569v1)
- [arXiv 2511.07247](https://arxiv.org/pdf/2511.07247v1)
