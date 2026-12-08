# A degree-57 Moore graph would give a 56-regular graph of girth at least 5 on 3192 vertices

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [064-a-degree-57-moore-graph-would-give-a-56-regular-graph-of-gir-try2.lean](064-a-degree-57-moore-graph-would-give-a-56-regular-graph-of-gir-try2.lean)

## Result
If a degree-57 Moore graph exists, then there is a 56-regular graph on 3192 vertices with no triangles and no 4-cycles. No 4-cycles means two distinct vertices never have two distinct common neighbours. Such a graph has girth at least 5. So the smallest 56-regular graph of girth 5 would have at most 3192 vertices. The Moore bound says it needs at least 56² + 1 = 3137 vertices, so 3192 is only 55 above that bound.

## How it follows from the hypothesis
1. **No short cycles.** Girth 5 rules out triangles, because a triangle is a cycle of length 3 and would force the girth to be at most 3. It also rules out two distinct common neighbours c ≠ d of distinct vertices u ≠ v, because u c v d u would be a 4-cycle.
2. **Common neighbours.** Diameter 2 means the extended diameter is exactly 2, so any two vertices are joined by a walk of length less than 3. Take two distinct vertices that are not adjacent. The walk between them cannot have length 0 or 1, so it has length 2, and its middle vertex is a common neighbour.
3. **Counting the remaining vertices.** Fix a vertex v₀. Remove v₀ and its 57 neighbours. The remaining set S has 3250 − 57 − 1 = 3192 vertices.
4. **The new graph.** Number the vertices of S as Fin 3192. Let H be the graph G restricted to S, defined as the pullback of G along this injection.
5. **Each vertex has degree 56.** Take x in S. By step 2, x has a common neighbour c with v₀. By step 1, c is the only one, so exactly one of the 57 neighbours of x is adjacent to v₀. The other 56 neighbours all lie in S. None of them is v₀, since x is not adjacent to v₀, and none of them is adjacent to v₀. These 56 vertices are exactly the neighbours of x in H.
6. **H keeps the short-cycle conditions.** H is an induced subgraph of G, so step 1 carries over: H has no triangles, and no two of its vertices share two common neighbours.

## Why the hypothesis is needed
The proof uses three properties of the degree-57 Moore graph:
- **Exact vertex count.** The 3250 vertices give the count of 3192.
- **Diameter 2.** It gives every vertex of S a common neighbour with v₀.
- **Girth 5.** It makes that common neighbour unique, which fixes every degree in H at exactly 56.

Proving the result directly would mean building a 56-regular graph of girth at least 5 on only 3192 vertices. That is 55 above the Moore bound, which is far smaller than any graph that known constructions produce for degrees near 56. So the result is a strong, specific upper bound on the size of the smallest 56-regular graph of girth 5, and it comes entirely from the hypothetical graph.

```lean
/-- There is a 56-regular graph on 3192 vertices with no triangles and in which
two distinct vertices never have two distinct common neighbours (no 4-cycles),
i.e. a 56-regular graph of girth at least 5 on 3192 vertices. -/
def Result : Prop :=
  ∃ (H : SimpleGraph (Fin 3192)) (_ : DecidableRel H.Adj),
    H.IsRegularOfDegree 56 ∧
    (∀ a b c : Fin 3192, H.Adj a b → H.Adj b c → ¬ H.Adj a c) ∧
    (∀ a b : Fin 3192, a ≠ b → ∀ c d : Fin 3192,
      H.Adj a c → H.Adj c b → H.Adj a d → H.Adj d b → c = d)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean `Result`. It claims a 56-regular graph on 3192 vertices with no triangles and no two common neighbours for distinct vertices, which is girth ≥ 5. The arithmetic is right: 3250 − 58 = 3192, the Moore bound is 56² + 1 = 3137, and 3192 − 3137 = 55. The line saying 3192 is "far smaller than any known construction" is commentary, not part of the claim. I'm not counting it against MATCH, but nobody checked it.
- **From wild.** `Result` really does depend on the open existence question. No 56-regular girth-5 graph on 3192 vertices is known. The best known (k,5)-cage constructions at this degree are far larger, roughly 2q² for k = q+1. So `Result` does not follow from known mathematics. The hypothesis does real work: the vertex count, diameter 2 and girth 5 are each needed. It is not just a restatement or a special case, since `Result` is strictly weaker and is not known to be equivalent.
- **Novelty: KNOWN, and this is why I wouldn't keep it.** Deleting a vertex and all its neighbours from a Moore graph of degree k leaves a (k−1)-regular graph of girth ≥ 5 on k² − k vertices. That is standard folklore in the cage and degree/diameter literature. The Petersen graph becomes a 6-cycle, and Hoffman–Singleton becomes the familiar 42-vertex 6-regular graph. More generally, excision from Moore graphs and generalized polygons is a standard way to build small cages; Gács–Héger and Abajo et al. use related deletion constructions. The k = 57 case is just this textbook corollary with numbers filled in. My one search did not find a source that states the 3192 bound for degree 57 explicitly, so the KNOWN verdict rests on the general construction being folklore.
- **Verdict.** It's correct and depends on the open hypothesis, but it's a routine one-step corollary of a known construction, so it adds nothing new. I don't think it's worth keeping.

Sources:
- [Moore graph (Wikipedia)](https://en.wikipedia.org/wiki/Moore_graph)
- [Abajo et al., New families of small regular graphs of girth 5 (arXiv 1508.01569)](https://arxiv.org/pdf/1508.01569)
- [Abajo et al. (NSF PAR copy)](https://par.nsf.gov/servlets/purl/10093901)
- [Gács–Héger (Contributions to Discrete Mathematics)](https://cdm.ucalgary.ca/article/download/61998/46685)
- [A note on girth-diameter cages (arXiv 2401.15539)](https://arxiv.org/pdf/2401.15539)
