# A degree-57 Moore graph yields a 56-regular graph on 3192 vertices with no triangles or 4-cycles

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [064-a-degree-57-moore-graph-yields-a-56-regular-graph-on-3192-ve-try2.lean](064-a-degree-57-moore-graph-yields-a-56-regular-graph-on-3192-ve-try2.lean)

## Result
There is a graph on 3192 vertices that is regular of degree 56 and has no triangle and no 4-cycle, so its girth is at least 5.

For degree 56 the Moore bound is 1 + 56² = 3137. No girth-5 Moore graph of degree 56 exists, because the only possible degrees are 2, 3, 7 and 57. This graph would have only 55 more vertices than that bound. No 56-regular graph of girth at least 5 of nearly this size is known. The general constructions that are known come from projective planes and related geometries, and their orders are closer to twice the square of the degree.

## How it follows from the hypothesis
1. **Girth 5 rules out short cycles.** A triangle a b c gives a closed walk of length 3. A 4-cycle a b c d with a ≠ c and b ≠ d gives a closed walk of length 4. Both walks are cycles, so girth = 5 would force 5 ≤ 3 or 5 ≤ 4, and both are false. So G has no triangle and no square.
2. **Fix a vertex v.** Let S be the set of vertices that are neither v nor neighbours of v. Since v has 57 neighbours, |S| = 3250 − 58 = 3192.
3. **Count the second neighbourhood.** Let T be the union, over the neighbours x of v, of N(x) \ {v}. Each of these sets has 56 elements. No two of them overlap, because a shared vertex w would give the square v x w y. So |T| = 57 · 56 = 3192.
4. **T lies inside S.** A vertex w in N(x) \ {v} is not adjacent to v, since otherwise v x w would be a triangle. T and S both have 3192 elements, so T = S. So every vertex of S has a common neighbour with v.
5. **The common neighbour is unique.** If w in S had two different common neighbours y and y′ with v, then v y w y′ would be a square.
6. **Delete v and its neighbourhood.** Let H be the graph G induced on S. For x in S, its neighbourhood in H is N(x) with its unique neighbour y in N(v) removed. Its other neighbours are not v (x is not adjacent to v) and are not in N(v) (by uniqueness). So deg_H(x) = 57 − 1 = 56.
7. A triangle or square in H would also be one in G, so H has neither.

## Why the hypothesis is needed
The Result says a 56-regular graph of girth at least 5 exists on only 3192 vertices, just 55 above the Moore bound for degree 56. No construction of such a graph is known. Proving the Result outright would mean building one, which would be far smaller than any degree-56 girth-5 graph currently known. Here the graph comes entirely from the hypothetical Moore graph. Its exact count, 1 + 57 + 57·56 = 3250 (step 4), is what makes every remaining vertex lose exactly one neighbour.

```lean
/-- `G` contains no triangle. -/
def NoTriangle {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False

/-- `G` contains no 4-cycle. -/
def NoSquare {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d

/-- There is a 56-regular graph on 3192 vertices with no triangles and no 4-cycles
(girth at least 5), only 55 vertices above the degree-56 Moore bound 3137. -/
def Result : Prop :=
  ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
    Fintype.card V = 3192 ∧ H.IsRegularOfDegree 56 ∧ NoTriangle H ∧ NoSquare H
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES: **Verdict: not worth keeping.** It is a correct conditional result, but it is the textbook "second subconstituent" of a Moore graph, written in Lean.

- **MATCH.** `Result` asks for a 56-regular graph on 3192 vertices with no triangle and no 4-cycle. The English claims exactly that. NoSquare's disjunction "a = c ∨ b = d" correctly excludes degenerate 4-walks, and loops can't occur in a SimpleGraph, so NoTriangle is fine. The extra statements in the English are side commentary, not part of the claim, and they are accurate: Hoffman–Singleton limits girth-5 Moore graphs to degrees 2, 3, 7 or 57, and the degree-56 Moore bound is 3137. I could not confirm that no 56-regular girth-5 graph this small is known. That is plausible, since 55 is not a prime power and the general constructions are much larger.
- **FROM_WILD.** The Result really does depend on the hypothetical degree-57 Moore graph. Nobody knows a 56-regular girth-5 graph on 3192 vertices, so you can't get it from known mathematics. The hypothesis is used for real: the exact count 1 + 57 + 57·56 is what makes every remaining vertex lose exactly one neighbour. But the Result is only a weaker shadow of the hypothesis. It is one standard step, deleting a vertex and its neighbours, which turns a Moore graph of degree k into a (k−1)-regular girth-5 graph on k(k−1) vertices.
- **NOVELTY: KNOWN.** This is the standard "second subconstituent" construction. For the Petersen graph it gives a 6-cycle. For the Hoffman–Singleton graph it gives the known 42-vertex, 6-regular, distance-transitive graph listed on DistanceRegular.org. People who study the hypothetical degree-57 Moore graph routinely consider its second subconstituent, and the implication n(k−1, 5) ≤ k² − k whenever a degree-k Moore graph exists is folklore in the cage literature. Nothing new is learned about the open problem. The Result is strictly weaker than the hypothesis and does not touch the "wild" symmetry claim (automorphism group of order at most 375) at all.
- **Searches:** "Moore graph delete vertex and its neighbours (k−1)-regular girth 5 k²−k cage" and "Hoffman–Singleton graph remove vertex and neighbors 42 vertices 6-regular". Neither search turned up a page stating the general k² − k implication outright. The DistanceRegular.org entry for the Hoffman–Singleton case is a direct confirmation, and the general step follows by the same argument.

Sources:
- [Moore graph (Wikipedia)](https://en.wikipedia.org/wiki/Moore_graph)
- [HS second subconstituent (DistanceRegular.org)](https://www.math.mun.ca/distanceregular/graphs/hs-subconstit.html)
- [Hoffman–Singleton graph (Wikipedia)](https://en.wikipedia.org/wiki/Hoffman%E2%80%93Singleton_graph)
- [New families of small regular graphs of girth 5 (arXiv 1508.01569)](https://arxiv.org/pdf/1508.01569)
- [New small regular graphs of given girth: the cage problem and beyond (arXiv 2511.07247)](https://arxiv.org/pdf/2511.07247)
- [Cages and cyclic connectivity (arXiv 2503.07400)](https://arxiv.org/pdf/2503.07400)
