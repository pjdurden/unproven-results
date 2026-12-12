# A degree-57 Moore graph gives a 56-regular graph of girth at least 5 on 3192 vertices

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [064-a-degree-57-moore-graph-gives-a-56-regular-graph-of-girth-at-try2.lean](064-a-degree-57-moore-graph-gives-a-56-regular-graph-of-girth-at-try2.lean)

## Result
There is a finite graph with 3192 vertices in which every vertex has degree 56 and which has no 3-cycle and no 4-cycle. Equivalently, it has girth at least 5.

For degree 56 the Moore bound is 56² + 1 = 3137. So this graph would be only 55 vertices above the Moore bound, which means the (56,5)-cage would have excess at most 55. As far as I know, no 56-regular girth-5 graph this small is known. Proving the Result without the hypothesis would mean constructing one explicitly.

## How it follows from the hypothesis
1. **Girth 5 rules out short cycles.** Girth 5 means no triangles. It also means two distinct vertices never have two different common neighbours. In each case the forbidden configuration gives an explicit closed walk that is a cycle of length 3 or 4, and that contradicts `girth = 5` (`girth5_no_triangle`, `girth5_no_square`, `noC3C4_of_girth`).
2. **Diameter 2 gives common neighbours.** `diam = 2` forces `ediam ≠ ⊤`, so the graph is connected and any two vertices are at distance at most 2. A shortest walk between two distinct non-adjacent vertices therefore has length exactly 2, and its middle vertex is a common neighbour (`diam2_common`).
3. **Pick a vertex and remove it with its neighbours.** Fix a vertex v. Let S be the set of vertices that are neither v nor adjacent to v. S is the complement of the 58-element set {v} ∪ N(v), so |S| = 3250 − 58 = 3192 (`card_far`).
4. **Each vertex of S has exactly one neighbour outside S.** Take w in S. By step 2, w and v have a common neighbour u. By step 1, u is the only one. The neighbours of w outside S are exactly the common neighbours of v and w, because w is not adjacent to v. So w has exactly one neighbour outside S, and 57 − 1 = 56 neighbours inside S (`far_degree`).
5. **The induced graph on S.** Restricting the graph to S (via `comap Subtype.val`) gives a graph whose neighbourhoods map bijectively onto the neighbourhoods computed in step 4. So it is 56-regular (`map_nbrs`, `card_nbrs_comap`).
6. **No short cycles survive.** An induced subgraph of a graph with no 3-cycles and no 4-cycles has none either (`noC3C4_comap`).

## Why the hypothesis is needed
Every part of the hypothesis is used. Girth 5 gives both the absence of short cycles and the uniqueness of common neighbours. Diameter 2 gives the existence of common neighbours. Exact 57-regularity on exactly 3250 vertices fixes the counts 3192 and 56.

Without the hypothesis, one would have to produce a 56-regular girth-5 graph only 55 vertices above the Moore bound 3137. No construction of such a graph is known, and the Result cannot be verified by computation.

```lean
/-- A graph with no triangles in which two distinct vertices never have two different
common neighbours; equivalently, a graph containing no 3-cycle and no 4-cycle
(girth at least 5). -/
def NoC3C4 {V : Type*} (G : SimpleGraph V) : Prop :=
  (∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) ∧
  (∀ u v w₁ w₂ : V, u ≠ v → G.Adj u w₁ → G.Adj w₁ v → G.Adj u w₂ → G.Adj w₂ v → w₁ = w₂)

/-- There is a 56-regular graph on 3192 vertices with no 3-cycle and no 4-cycle. -/
def Result : Prop :=
  ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
    Fintype.card V = 3192 ∧ H.IsRegularOfDegree 56 ∧ NoC3C4 H
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**Match.** Result says exactly what the English claims: a 56-regular graph on 3192 vertices with no 3-cycle and no 4-cycle. `NoC3C4` is a fair encoding of "girth ≥ 5": no triangles, and no two distinct vertices share two different common neighbours. The extra framing ("only 55 above the Moore bound 3137", "excess ≤ 55") is correct arithmetic and doesn't add anything to the formal claim.

**From the wild part.** Result does depend on the degree-57 Moore graph. Without it, nothing close to this size is known. The general constructions for (k,5)-graphs (Brown, Wong, Jørgensen, Abajo–Balbuena–Diánez) give about 2k² vertices, which for k = 56 is roughly 5–6 thousand, not 3192. So Result is not known mathematics and not a modelling artifact. The hypothesis is used in full: girth 5, diameter 2, and the exact degree and order all matter. Hostile caveat: Result is strictly weaker than the hypothesis. It is the hypothesis after one standard operation, so it says nothing new about whether the Moore graph exists. It can't be used to rule the graph out unless someone separately shows that no such 3192-vertex graph exists. As far as I know, that question is about as hard as the original.

**Novelty.** The derivation is the standard excision trick from the cage literature. Take a k-regular Moore graph of girth 5 and delete one vertex together with its neighbours. What remains is (k−1)-regular, has girth at least 5, and has k(k−1) vertices. Two familiar examples: Petersen minus a closed neighbourhood is the 6-cycle, and Hoffman–Singleton minus one is a 6-regular girth-5 graph on 42 vertices. Plugging in k = 57 is a direct instance of that trick. My one search did not turn up a source that states the k = 57 case explicitly. I'm marking it KNOWN on the grounds that it is a routine corollary of a well-known technique, not because I found it written down.

**Verdict.** It's correct and does rest on the hypothesis, but it is a folklore one-step corollary with little research value. Weak keep at best. I'd lean toward discarding it.

Search: "Moore graph degree 57 delete vertex and neighbours regular girth 5 graph k(k-1) vertices cage". It confirmed that the degree-57 case is still open (Faber–Keegan 2022; the 2026 Axioms paper also says it is still open) but found nothing about the excision step.

Sources:
- [Moore graph – Wikipedia](https://en.wikipedia.org/wiki/Moore_graph)
- [Faber & Keegan, Existence of a Moore graph of degree 57 is still open (arXiv 2210.09577)](https://arxiv.org/abs/2210.09577)
- [New small regular graphs of given girth (arXiv 2511.07247)](https://arxiv.org/pdf/2511.07247)
- [Cages and cyclic connectivity (arXiv 2503.07400)](https://arxiv.org/pdf/2503.07400)
- [Exoo–Jajcay dynamic cage survey, EJC DS16](https://www.combinatorics.org/files/Surveys/ds16/ds16v2-2011.pdf)
- [Axioms 15:00332 (Smith & Montemanni)](https://iris.unimore.it/retrieve/07e178c3-caa2-4fbe-8849-884c07027c7a/axioms-15-00332-1.pdf)
