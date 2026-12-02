# The 5-flow conjecture implies every bridgeless graph has an orientation where each cut sends out at most 4 times what it takes in

- Hypothesis: #62 Tutte 5-flow conjecture ([file](../../hypotheses/062-tutte-5-flow-conjecture.md), [Lean](../../formal/H062.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [062-the-5-flow-conjecture-implies-every-bridgeless-graph-has-an-try2.lean](062-the-5-flow-conjecture-implies-every-bridgeless-graph-has-an-try2.lean)

## Result
Every finite bridgeless graph can be oriented so that each edge gets exactly one direction and every vertex set S satisfies this: the number of edges directed out of S is at most 4 times the number directed into S.

Think of turning every street in a bridgeless road network into a one-way street. Robbins' theorem gives an orientation where every region has at least one way in. Seymour's 6-flow theorem pushes the out/in imbalance down to 5. The Result says the 5-flow conjecture brings it down to 4 for every region simultaneously. The constant 4 cannot be lowered to 3 for all bridgeless graphs, because the Petersen graph has no nowhere-zero 4-flow.

## How it follows from the hypothesis
1. Apply the hypothesis to get an integer flow `f`. It is antisymmetric, zero off the edges, has `0 < |f| < 5` on every edge, and has net outflow 0 at every vertex.
2. Orient the edge from `v` to `w` exactly when `f v w > 0`. If `f v w > 0`, then `v` and `w` are adjacent (`f` is zero off edges). Each edge gets exactly one direction: `f` is nonzero on edges, and antisymmetry rules out both directions.
3. Every edge value lies strictly between -5 and 5. Off the edges it is 0, and on the edges this comes from `|f| < 5` (lemma `hb`).
4. **Cut lemma (`cut_zero`).** For any `S`, the total flow from `S` to its complement is 0. Summing conservation over the vertices of `S` gives the sum over pairs inside `S` plus the sum across the cut. The inside sum equals its own negative after swapping the order of summation and using antisymmetry, so it is 0.
5. **Pointwise bound (`pt_bound`).** For each ordered pair with `v ∈ S` and `w ∉ S`: (1 if the edge points out) minus 4·(1 if the edge points in) is at most `f v w`. This holds because an out-edge has `f ≥ 1`, an in-edge has `f ≥ -4`, and otherwise `f = 0`.
6. **Summing (`sum_bound`).** Sum the bound from step 5 over all pairs and use step 4: (number of out-edges) minus 4·(number of in-edges) ≤ 0.
7. Turn the filtered cardinalities into double sums of indicators (`card_filter_eq`) and cast back to ℕ.

## Why the hypothesis is needed
The only input that controls the ratio is that the flow values are bounded by 4 in absolute value. Unconditionally, the best known constant for all bridgeless graphs is 5, from Seymour's 6-flow theorem. Hoffman's circulation theorem shows that the ratio-4 cut condition actually forces a nowhere-zero 5-flow. So proving the Result outright would settle the 5-flow conjecture.

This is not a degree count. Vertex-by-vertex balance is easy, but the Result needs the inequality for every subset S at once, and only a global flow gives that.

```lean
/-- An orientation of a bridgeless graph in which every cut is 4-balanced:
for every vertex set `S` (given by its indicator `S : V → Bool`), the number of
edges directed out of `S` is at most four times the number directed into `S`. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsBridgeless G →
    ∃ D : V → V → Bool,
      (∀ v w, D v w = true → G.Adj v w) ∧
      (∀ v w, G.Adj v w → (D v w = true ∨ D w v = true)) ∧
      (∀ v w, D v w = true → D w v = false) ∧
      ∀ S : V → Bool,
        (Finset.univ.filter
            (fun p : V × V => S p.1 = true ∧ S p.2 = false ∧ D p.1 p.2 = true)).card ≤
          4 * (Finset.univ.filter
            (fun p : V × V => S p.1 = true ∧ S p.2 = false ∧ D p.2 p.1 = true)).card
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **The Result is the 5-flow conjecture itself, restated.**

**Match.** The English claim says the same thing as `Result`. Every finite simple bridgeless graph gets an orientation in which each edge points exactly one way. For every vertex set S, the number of edges pointing out of S is at most 4 times the number pointing in. The side remarks (Robbins' theorem gives a ratio with at least one in-edge, Seymour's 6-flow theorem gives 5, and the Petersen graph rules out 3) are correct background and don't add anything to the claim. Restricting to simple graphs is not a mismatch, because the Hypothesis is stated the same way.

**From the wild part.** The answer is NO because the Result is equivalent to the Hypothesis.
- By Hoffman's circulation theorem, an orientation satisfies |δ⁺(S)| ≤ (k−1)|δ⁻(S)| for every vertex set S exactly when it carries a circulation with integer values from 1 to k−1. That is the same as a nowhere-zero k-flow.
- Jaeger stated this as: an orientation induces a nowhere-zero k-flow if and only if it is "k-cut-balanced".
- With k = 5, the Result is just the cut-balanced form of the 5-flow conjecture.
- The submission admits this itself under "Why the hypothesis is needed": the cut condition forces a nowhere-zero 5-flow, so proving the Result would settle the conjecture.

The Lean proof only formalises the easy direction (a flow gives a balanced orientation). It derives no new consequence from the wild assumption. This is the "restatement or special case" exclusion.

**Novelty.** The equivalence is known (Hoffman; Jaeger) and appears in standard references and recent papers:
- Search: "nowhere-zero k-flow iff orientation every cut |δ+(X)| ≤ (k-1)|δ-(X)| Hoffman"
- [Minimum Cost Nowhere-zero Flows and Cut-balanced Orientations (arXiv 2504.18767)](https://arxiv.org/html/2504.18767v1): an orientation induces a nowhere-zero k-flow if and only if it is k-cut-balanced.
- [Approximately Packing Dijoins via Nowhere-Zero Flows (arXiv 2311.04337)](https://arxiv.org/pdf/2311.04337): states the Hoffman cut condition for 1 ≤ f ≤ k−1.
- [Goemans, MIT 18.438 lecture notes](https://math.mit.edu/~goemans/18438S12/lec5.pdf)
- [Wikipedia: Nowhere-zero flow](https://en.wikipedia.org/wiki/Nowhere-zero_flow)

**Verdict:** not worth keeping. It is a known equivalent form of the hypothesis, not a consequence of it.
