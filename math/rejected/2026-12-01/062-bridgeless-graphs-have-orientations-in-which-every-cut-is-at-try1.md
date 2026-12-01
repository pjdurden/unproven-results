# Bridgeless graphs have orientations in which every cut is at most 4:1 unbalanced

- Hypothesis: #62 Tutte 5-flow conjecture ([file](../../hypotheses/062-tutte-5-flow-conjecture.md), [Lean](../../formal/H062.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [062-bridgeless-graphs-have-orientations-in-which-every-cut-is-at-try1.lean](062-bridgeless-graphs-have-orientations-in-which-every-cut-is-at-try1.lean)

## Result
Every finite bridgeless simple graph has an orientation with the following property. For every set S of vertices, the number of edges oriented out of S is at most 4 times the number oriented into S.

In other words, no cut can be more lopsided than 4 to 1, however the vertices are split. Without the hypothesis, the best ratio known is 5, which comes from Seymour's 6-flow theorem. By Hoffman's circulation theorem, ratio 4 is exactly as hard as the 5-flow conjecture itself, so this result is open.

## How it follows from the hypothesis
1. Apply the hypothesis to G. This gives an antisymmetric integer flow f. It is zero off the edges, satisfies 0 < |f| < 5 on every edge, and has zero net outflow at every vertex.
2. Orient each edge v→w exactly when f(v,w) > 0. Every positive pair is an edge, because f vanishes off the edges. Antisymmetry and f ≠ 0 on edges make exactly one direction positive.
3. Write P(v,w) for the positive part of f(v,w). Then f(v,w) = P(v,w) − P(w,v).
4. Sum the conservation law over the vertices in S. This gives Σ_{v∈S, w} f(v,w) = 0. Using step 3 and swapping the order of each pair, Σ_{v∈S} P(v,w) = Σ_{w∈S} P(v,w).
5. Compare the two weightings in step 4. Pairs with both ends in S or both ends outside S contribute equally to each side, so only pairs with exactly one end in S remain. There the difference is the S→outside pairs minus the outside→S pairs. So the total positive flow leaving S equals the total positive flow entering S.
6. Every outgoing oriented edge carries flow at least 1. So (number of edges leaving S) ≤ (flow out) = (flow in).
7. Every incoming oriented edge carries flow at most 4, since it is an edge and |f| < 5. So (flow in) ≤ 4 × (number of edges entering S). Chaining steps 6 and 7 proves the bound.

## Why the hypothesis is needed
By Hoffman's circulation theorem, an orientation with every cut ratio at most k−1 exists exactly when a nowhere-zero k-flow exists. So the ratio-4 statement is equivalent to the 5-flow conjecture and is open. Unconditionally only ratio 5 is known, from the 6-flow theorem, and proving even that in Lean would mean formalizing Seymour's theorem. Here the open bound 4 comes directly from the values |f| ≤ 4 of the hypothesized flow.

```lean
/-- Number of ordered pairs `(v, w)` with `v` in `S`, `w` outside `S`, and the edge
oriented `v → w` by `D`. -/
def outCut {V : Type} [Fintype V] (D : V → V → Bool) (S : V → Bool) : ℕ :=
  (Finset.univ.filter
    (fun p : V × V => S p.1 = true ∧ S p.2 = false ∧ D p.1 p.2 = true)).card

/-- Every finite bridgeless graph has an orientation `D` such that for every vertex
set `S`, edges leaving `S` are at most four times the edges entering `S`. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsBridgeless G →
    ∃ D : V → V → Bool,
      (∀ v w, D v w = true → G.Adj v w) ∧
      (∀ v w, G.Adj v w → (D v w = true ↔ D w v = false)) ∧
      ∀ S : V → Bool, outCut D S ≤ 4 * outCut D (fun v => !S v)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim matches the Lean `Result`. `D` is an orientation: it only marks real edges, and each edge gets exactly one direction. For every vertex set S, outCut(S) ≤ 4·outCut(complement of S), which is "edges leaving S ≤ 4 × edges entering S." The English says nothing beyond that. The extra remarks (ratio 5 is known from Seymour's 6-flow theorem, ratio 4 is equivalent to the conjecture) are background, not part of the claim.
- **FROM_WILD.** The Result is the 5-flow conjecture in different words, so it should not be kept. Jaeger proved, using Hoffman's circulation theorem, that an orientation is k-cut-balanced exactly when it carries a nowhere-zero k-flow. With k = 5, `Result` and `Hypothesis` are equivalent statements. The submission says so itself ("ratio 4 is exactly as hard as the 5-flow conjecture"). The Lean proof is just the easy half of that equivalence: orient each edge along the positive flow, then use 1 ≤ |f| ≤ 4 across each cut. The hypothesis is used, but only to turn the conjecture into its standard orientation form. No new consequence comes out of it.
- **NOVELTY.** Known. Jaeger's equivalence between k-cut-balanced orientations and nowhere-zero k-flows, and the Hoffman-based argument behind it, appear in the sources below. No source I found uses the exact phrase "every cut ratio at most k−1," but the Hoffman form in 2311.04337 is the same condition. Search: "nowhere-zero k-flow equivalent orientation every cut ratio at most k-1 Hoffman circulation theorem".
- **Verdict:** don't keep it. It is a restatement of the hypothesis.

Sources:
- [Approximately Packing Dijoins via Nowhere-Zero Flows (arXiv 2311.04337)](https://arxiv.org/pdf/2311.04337)
- [Minimum Cost Nowhere-zero Flows and Cut-balanced Orientations (arXiv 2504.18767)](https://arxiv.org/html/2504.18767v1)
- [Nowhere-zero flow ,  Wikipedia](https://www.wikipedia.org/wiki/Nowhere-zero_flow)
- [ICALP 2025 paper (Dagstuhl)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/LIPIcs.ICALP.2025.46/LIPIcs.ICALP.2025.46.pdf)
