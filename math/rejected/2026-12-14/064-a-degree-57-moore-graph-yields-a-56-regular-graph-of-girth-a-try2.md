# A degree-57 Moore graph yields a 56-regular graph of girth at least 5 on 3192 vertices

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [064-a-degree-57-moore-graph-yields-a-56-regular-graph-of-girth-a-try2.lean](064-a-degree-57-moore-graph-yields-a-56-regular-graph-of-girth-a-try2.lean)

## Result
There is a 56-regular graph on 3192 vertices with no triangles and no 4-cycles, so its girth is at least 5.

For degree 56 and girth 5 the Moore bound is 56² + 1 = 3137. Result therefore asks for a 56-regular graph of girth at least 5 that has only 55 more vertices than the Moore bound.

## How it follows from the hypothesis
1. **Short cycles are ruled out.** Girth 5 means every cycle has length at least 5. To show this, unfold `egirth` as an infimum over cycles and split on whether its value is finite. A cycle of length 3 or 4 would then contradict girth 5, so the graph has no triangles. Also, if a ~ b ~ c ~ d ~ a, then a = c or b = d.
2. **Nonadjacent vertices share a neighbour.** Diameter 2 bounds the extended distance by `ediam`, which equals 2. So two distinct nonadjacent vertices are joined by a walk of length less than 3. Splitting into cases on that walk gives a common neighbour.
3. **The set S.** Fix a vertex v. Let S be the set of vertices that are neither v nor neighbours of v. By regularity |S| = 3250 − 58 = 3192. Enumerate S through an injection f from Fin 3192 onto S, and let H be the graph G pulled back along f.
4. **No short cycles in H.** H has no triangles and no 4-cycles, because G has none and f is injective.
5. **Each vertex of H has degree 56.** Take w in S. By step 2, w has a common neighbour c with v.
   - Every neighbour x ≠ c of w lies in S. First, x ≠ v because w is not adjacent to v. Second, if v ~ x, then v ~ x ~ w ~ c ~ v would be a 4-cycle with v ≠ w and x ≠ c, which step 1 rules out.
   - c is not in S.
   - So f maps the H-neighbourhood of w onto N_G(w) with c removed. That set has 57 − 1 = 56 elements.

## Why the hypothesis is needed
Result asserts a 56-regular graph of girth at least 5 with only 55 more vertices than the Moore bound of 3137. No 56-regular girth-5 graph anywhere near that small is known, so Result cannot be proved without some new idea.

The argument uses all three parts of the hypothesis:
- The exact count of 3250 vertices fixes |S| at 3192.
- Regularity of degree 57 makes the degrees in H exactly 56.
- Diameter 2 gives each vertex of S its neighbour in N(v).
- Girth 5 makes that neighbour unique, and H inherits girth at least 5.

```lean
/-- A 56-regular graph on 3192 vertices with no triangles and no 4-cycles (girth at least 5). -/
def Result : Prop :=
  ∃ (H : SimpleGraph (Fin 3192)) (_ : DecidableRel H.Adj),
    H.IsRegularOfDegree 56 ∧
    (∀ a b c : Fin 3192, H.Adj a b → H.Adj b c → ¬ H.Adj a c) ∧
    (∀ a b c d : Fin 3192, H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a → a = c ∨ b = d)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN

NOTES:
- **Match.** Result asks for a 56-regular graph on 3192 vertices with no triangles and no 4-cycles. The English claim says the same, with the same numbers and nothing extra. The 4-cycle condition is written as `a = c ∨ b = d`. That rules out exactly the real 4-cycles, so "girth at least 5" is a fair reading. The Moore-bound arithmetic is also right: 56² + 1 = 3137, and 3192 − 3137 = 55.
- **From the wild part.** Result needs the degree-57 Moore graph. Nobody knows how to build a 56-regular girth-5 graph on anything close to 56² vertices: general constructions give about 2k² vertices, which is roughly 6000 here, and Royle/Exoo-type records exist only for small k. So Result can't be proved today without the hypothesis. It isn't a restatement or a special case, and the hypothesis is used for real: the step needs the diameter-2 fact that two non-adjacent vertices have exactly one common neighbour. Result is still a much weaker statement than the hypothesis. It is only open because the degree-57 question is open.
- **Novelty.** The proof is the standard trick of deleting a vertex and its neighbours from a Moore graph. Because any two non-adjacent vertices have exactly one common neighbour, every surviving vertex loses exactly one edge. So a k-regular girth-5 Moore graph always gives a (k−1)-regular girth-≥5 graph on k² − k vertices:
  - Petersen graph → 6-cycle
  - Hoffman–Singleton graph → 6-regular graph on 42 vertices
  - The same family of tricks includes deleting the ends of an edge plus their 12 neighbours from Hoffman–Singleton, which leaves the Sylvester graph (on Wikipedia).
  
  Plugging in k = 57 is a routine specialisation. I found no paper that states the k = 57 case on its own, but I'd call it folklore rather than new. In the Hoffman–Singleton case the method doesn't even give the best graph: the (6,5)-cage has 40 vertices, fewer than 42.
- **Verdict:** Not worth keeping. It's correctly formalised and really does depend on the hypothesis, but it's a textbook corollary of a Moore graph's structure, applied to the one open degree. It says nothing new about the degree-57 graph itself.
- Searches: "Moore graph delete vertex and its neighbours (k-1)-regular girth 5 …"; "Hoffman-Singleton graph remove vertex and neighbours 42 vertices …"
- Sources: [Moore graph (Wikipedia)](https://en.wikipedia.org/wiki/Moore_graph), [Hoffman–Singleton graph (Wikipedia)](https://en.wikipedia.org/wiki/Hoffman%E2%80%93Singleton_graph), [MathWorld: Hoffman–Singleton graph](https://mathworld.wolfram.com/Hoffman-SingletonGraph.html), [Graphs of large girth (arXiv 2403.13571)](https://arxiv.org/pdf/2403.13571), [A note on girth-diameter cages (arXiv 2401.15539)](https://arxiv.org/pdf/2401.15539), [Cages and cyclic connectivity (arXiv 2503.07400)](https://arxiv.org/pdf/2503.07400)
