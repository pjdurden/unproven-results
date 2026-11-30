# Every bridgeless graph has an orientation in which every cut is balanced to within a factor of 4

- Hypothesis: #62 Tutte 5-flow conjecture ([file](../../hypotheses/062-tutte-5-flow-conjecture.md), [Lean](../../formal/H062.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [062-every-bridgeless-graph-has-an-orientation-in-which-every-cut-try1.lean](062-every-bridgeless-graph-has-an-orientation-in-which-every-cut-try1.lean)

## Result
Take any finite bridgeless simple graph. Its edges can be oriented so that for every set S of vertices, the number of edges leaving S is at most 4 times the number of edges entering S. In the Lean statement, D is the orientation: D v w = true means the edge vw points from v to w, and each edge gets exactly one direction.

## How it follows from the hypothesis
1. Apply the 5-flow hypothesis to G. This gives an integer flow f with these properties: it is antisymmetric, it vanishes off the edges, it satisfies 1 ≤ |f| ≤ 4 on every edge, and it is conserved at every vertex.
2. Orient each edge in the direction where its flow is positive: D v w := (0 < f v w). If f v w > 0 then f v w ≠ 0, so v and w are adjacent. On an edge, f v w ≠ 0 and f w v = -f v w, so exactly one of the two directions is chosen.
3. Cut lemma: for every vertex set S, the total flow from S to its complement is 0. Summing the conservation equations over v in S gives 0. Split each inner sum into the part over S and the part over the complement. The part over S × S is 0, because swapping the order of summation and applying antisymmetry turns it into its own negative.
4. Pointwise bound: for every pair (v, w), f v w ≥ [f v w > 0] - 4·[f w v > 0]. If f v w = 0 this is trivial. Otherwise vw is an edge, so -4 ≤ f v w ≤ 4, and since f is integer-valued, f v w ≥ 1 whenever it is positive.
5. Sum the bound over S × Sᶜ and use the cut lemma. This gives #(edges leaving S) - 4·#(edges entering S) ≤ 0.

## Why the hypothesis is needed
Hoffman's circulation theorem gives an equivalence. An orientation in which every cut satisfies "out ≤ 4·in" exists exactly when there is an integer flow with values in [1, 4] on that orientation, and such a flow is a nowhere-zero 5-flow. So the Result is equivalent to Tutte's 5-flow conjecture, which is still open. Without the conjecture, the best known bound is a factor of 5, which comes from Seymour's 6-flow theorem. Robbins-type strong orientations and Euler-type balanced orientations do not reach a uniform factor of 4 on every cut. They only control single vertices, or they only guarantee at least one entering edge per cut.

```lean
/-- Every finite bridgeless graph admits an orientation `D` (each edge gets exactly one
direction) such that for every vertex set `S`, the edges leaving `S` number at most
four times the edges entering `S`. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsBridgeless G →
    ∃ D : V → V → Bool,
      (∀ v w, D v w = true → G.Adj v w) ∧
      (∀ v w, G.Adj v w → (D v w = true ↔ D w v = false)) ∧
      ∀ S : Finset V,
        ((S ×ˢ Sᶜ).filter (fun p => D p.1 p.2 = true)).card ≤
          4 * ((S ×ˢ Sᶜ).filter (fun p => D p.2 p.1 = true)).card
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English body says the same thing as the Lean `Result`. `D` picks exactly one direction for each edge, and for every `S` the out-arcs of the cut S×Sᶜ number at most 4 times the in-arcs. The headline "balanced to within a factor of 4" is a little loose, but the body states the exact inequality, and the empty and full `S` cases are trivial. Nothing extra is claimed.
- **FROM_WILD: NO.** The Result is the 5-flow conjecture written in another form, not a consequence of it. The write-up says so itself: by Hoffman's circulation theorem, "for every cut, out ≤ (k−1)·in" holds exactly when there is a nowhere-zero k-flow. So Result ⇔ Hypothesis. The Lean proof (orient each edge by the sign of the flow, sum the conservation equations over S, use |f| ≤ 4) is the easy half of that textbook equivalence. The hypothesis is needed, but only because the Result is the same open problem. That makes it a restatement, which the criteria count as NO.
- **NOVELTY: KNOWN.** This is Jaeger's cut-balanced orientation form of nowhere-zero flows, which is standard. One small point: the sources put the bound as in ≤ (k−1)·out. Applying it to the complement Sᶜ gives the out ≤ 4·in form used here, so they say the same thing.
- **Verdict:** Not worth keeping. It is a known reformulation of the hypothesis, not a new consequence.
- Search: "nowhere-zero k-flow equivalent orientation every cut outgoing at most (k-1) times incoming edges Hoffman"
  - [Chandrasekaran–Liu–Ravi, Minimum Cost Nowhere-zero Flows and Cut-balanced Orientations (arXiv 2504.18767)](https://arxiv.org/html/2504.18767v1): states "an orientation induces a nowhere-zero k-flow iff it is k-cut-balanced" (Jaeger), with the Hoffman proof.
  - [Approximately Packing Dijoins via Nowhere-Zero Flows (arXiv 2311.04337)](https://arxiv.org/pdf/2311.04337): cites the same equivalence as known.
  - [Wikipedia: Nowhere-zero flow](https://en.wikipedia.org/wiki/Nowhere-zero_flow)
  - [Goemans lecture notes (MIT 18.438)](https://math.mit.edu/~goemans/18438S12/lec5.pdf)
