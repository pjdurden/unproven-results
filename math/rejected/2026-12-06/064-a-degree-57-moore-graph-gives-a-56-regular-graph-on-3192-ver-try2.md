# A degree-57 Moore graph gives a 56-regular graph on 3192 vertices with no 3-cycles or 4-cycles

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [064-a-degree-57-moore-graph-gives-a-56-regular-graph-on-3192-ver-try2.lean](064-a-degree-57-moore-graph-gives-a-56-regular-graph-on-3192-ver-try2.lean)

## Result
There is a graph on exactly 3192 vertices with these properties:
- every vertex has exactly 56 neighbours,
- it has no triangle,
- no two distinct vertices have two different common neighbours, so it has no 4-cycle.

So it is a 56-regular graph of girth at least 5 on 3192 vertices. The Moore bound for degree 56 and girth 5 is 56² + 1 = 3137. This graph would be only 55 vertices above that bound. It would be a (56,5)-graph with excess 55.

## How it follows from the hypothesis
Let G be the degree-57 Moore graph on 3250 vertices.
1. **No triangle** (`no_tri`). A triangle a, b, c gives a closed walk a→b→c→a. This walk is a cycle of length 3, so girth ≤ 3. That contradicts girth = 5.
2. **No 4-cycle** (`no_sq`). Suppose u ≠ v share two different neighbours x and y. Then u→x→v→y→u is a cycle of length 4, so girth ≤ 4. That is a contradiction.
3. **Common neighbour** (`common_nbr`). The diameter is 2, so the extended diameter is finite. So any two vertices are connected, at distance at most 2. Take v ≠ w with v and w not adjacent. A shortest walk from v to w cannot have length 0 or 1, so it has the form v→c→w. That gives a common neighbour c.
4. **Removing a closed neighbourhood** (`outerSet`, `card_outerSet`). Fix a vertex v. Remove v and its 57 neighbours. Since v is not its own neighbour, this removes 58 vertices, which leaves 3250 − 58 = 3192.
5. **Degrees** (`build`). Let w be a remaining vertex and let c be its common neighbour with v from step 3. A neighbour x of w is removed exactly when x = v or x is adjacent to v. The case x = v cannot happen, because w is not adjacent to v. In the second case, x is a common neighbour of v and w, so x = c by step 2. So w loses exactly one neighbour, and its degree in the induced graph is 57 − 1 = 56. In Lean, this is the identity of the image set val''(neighbourSet w) = N(w).erase c, plus `ncard` of an injective image.
6. Every induced subgraph still has no triangles and no 4-cycles, so steps 1 and 2 carry over.

## Why the hypothesis is needed
To prove the Result outright, you would have to construct a 56-regular graph of girth at least 5 on 3192 vertices. That is only 55 vertices above the Moore bound 3137.

As far as I know, no such graph is known. General constructions of girth-5 regular graphs come from finite geometry. For degree 56 they appear to need far more vertices, close to twice the Moore bound. So the Result would be a big improvement on the upper bound for the (56,5)-cage order.

The Result is also not a rephrasing of the hypothesis. A 56-regular girth-5 graph on 3192 vertices has no known way to be extended back to a Moore graph. The argument uses all three parts of the wild claim: regularity gives the vertex count and the degrees, girth 5 gives uniqueness of the common neighbour, and diameter 2 gives its existence.

```lean
/-- A graph on exactly 3192 vertices, regular of degree 56, with no triangle and in which
two distinct vertices never have two distinct common neighbours (so girth at least 5). -/
def Result : Prop :=
  ∃ (V : Type) (H : SimpleGraph V),
    Nat.card V = 3192 ∧
    (∀ w : V, (H.neighborSet w).ncard = 56) ∧
    (∀ a b c : V, H.Adj a b → H.Adj b c → ¬ H.Adj c a) ∧
    (∀ u v x y : V, u ≠ v → H.Adj u x → H.Adj v x → H.Adj u y → H.Adj v y → x = y)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English claims what Result says: a 56-regular graph on 3192 vertices with no triangle, in which two distinct vertices never have two different common neighbours. That makes the girth at least 5. The count is correct: 3192 = 57² − 57, which is 55 above the Moore bound for degree 56 (56² + 1 = 3137). The remarks that "no such graph is known" and about "finite geometry needing ~2× the Moore bound" are commentary, not part of the claim. They also look roughly right: the general constructions, such as the Abajo–Balbuena–Diánez families, give graphs far larger than 3192 for degree 56.
- **From the wild part.** The hypothesis is really used. Regularity gives the degrees, girth 5 makes the common neighbour unique, and diameter 2 makes it exist. Result is not a restatement or a special case of the hypothesis. I know of no unconditional 56-regular girth-5 graph on 3192 vertices, so Result does not follow from known mathematics alone.
- **Novelty.** The step is folklore. Deleting a vertex and all its neighbours from a Moore graph of degree k and girth 5 always leaves a (k−1)-regular graph of girth at least 5 on k² − k vertices. The known cases show this: the Petersen graph gives the 6-cycle, and the Hoffman–Singleton graph gives a 6-regular graph on 42 vertices, while the smallest such graph has 40. This is the usual way people talk about cages with small excess. Applying it to the open degree-57 case is an immediate corollary, not new mathematics. I did one search and found no source that states the k = 57 case explicitly. That does not count as novelty, since it is a one-line use of a standard argument. The search did turn up the standard facts about the hypothetical degree-57 Moore graph: its existence is open, it cannot be vertex-transitive, and recent work shows its cyclic edge-connectivity would be 275.
- **Verdict.** This is not worth keeping as a result. It is correct and genuinely conditional, but it is a textbook move with nothing new in it. The excess-55 framing makes it sound more important than it is.

Sources:
- [Moore graph (Wikipedia)](https://en.wikipedia.org/wiki/Moore_graph)
- [Families of Small Regular Graphs of Girth 5 (arXiv 1111.3277)](https://arxiv.org/pdf/1111.3277)
- [Cages and cyclic connectivity (arXiv 2503.07400)](https://arxiv.org/pdf/2503.07400)
- [Mutual-visibility in (d,5)-graphs with excess (arXiv 2611.09513)](https://arxiv.org/pdf/2611.09513)
