# Every bridgeless graph has an orientation in which every cut is at most 4:1 unbalanced

- Hypothesis: #62 Tutte 5-flow conjecture ([file](../../hypotheses/062-tutte-5-flow-conjecture.md), [Lean](../../formal/H062.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [062-every-bridgeless-graph-has-an-orientation-in-which-every-cut-try1.lean](062-every-bridgeless-graph-has-an-orientation-in-which-every-cut-try1.lean)

## Result
Take any finite bridgeless simple graph G. Its edges can be oriented so that every vertex set S satisfies one inequality: the number of edges directed out of S is at most 4 times the number of edges directed into S. Since S is arbitrary, the same bound also holds with "out" and "into" swapped. So every edge cut is split between its two directions in a ratio of at most 4:1.

## How it follows from the hypothesis
1. Apply the hypothesis to G. This gives an antisymmetric integer function f, supported on the edges, that is conserved at every vertex and satisfies 1 ≤ |f(v,w)| ≤ 4 on every edge.
2. Orient each edge vw as v → w exactly when f(v,w) > 0. Two facts make this a valid orientation:
   - Since f is zero off the edges, only edges get oriented.
   - Since f is antisymmetric and nonzero on edges, each edge gets exactly one direction.
3. Fix a vertex set S. The pairs with both ends in S contribute zero in total, because the double sum over S×S equals its own negative by antisymmetry.
4. Summing conservation over the vertices of S and subtracting step 3 gives the cut identity: the sum of f(v,w) over v ∈ S and w ∉ S is 0.
5. Check one inequality pair by pair:
   [v→w is an outgoing arc] ≤ g(v,w) + 4·[w→v is an incoming arc],
   where g(v,w) = f(v,w) if v ∈ S and w ∉ S, and 0 otherwise. The cases are:
   - Outgoing arc: g ≥ 1.
   - Incoming arc: g ≥ -4, because |f| < 5.
   - Neither: g = 0.
6. Sum the inequality from step 5 over all pairs. By step 4 the g terms add up to 0, which leaves #out(S) ≤ 4·#in(S).

## Why the hypothesis is needed
The 4:1 bound in this statement is not just a consequence of the 5-flow conjecture: it is equivalent to it. Given such an orientation, Hoffman's circulation theorem produces an integer circulation with values from 1 to 4 on the arcs, which is a nowhere-zero 5-flow. So proving the result outright would prove Tutte's 5-flow conjecture, which is open. What is known without the conjecture is weaker: Seymour's 6-flow theorem gives the analogous orientation with ratio 5:1. Improving that to 4:1 is exactly the content of the conjecture.

```lean
open Classical in
/-- Every finite bridgeless graph has an orientation in which, for every vertex set `S`,
the arcs leaving `S` number at most four times the arcs entering `S`. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsBridgeless G →
    ∃ O : V → V → Prop,
      (∀ v w, O v w → G.Adj v w) ∧
      (∀ v w, G.Adj v w → (O v w ↔ ¬ O w v)) ∧
      ∀ S : Finset V,
        (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ O p.1 p.2)).card ≤
        4 * (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ O p.2 p.1)).card
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as the Lean statement: an orientation that uses only edges, gives each edge exactly one direction, and has #out(S) ≤ 4·#in(S) for every S. The remark that the bound also holds the other way round adds nothing new. It follows from applying the same inequality to the complement of S, so the English doesn't overclaim.
- **From wild.** Result is a restatement of the hypothesis, not a consequence of it. The write-up says so itself: by Hoffman's circulation theorem, the 4:1 orientation is equivalent to a nowhere-zero 5-flow. This is Jaeger's classical equivalence: an orientation is k-cut-balanced if and only if it induces a nowhere-zero k-flow. The Lean proof only does the easy direction of this standard equivalence, the flow-to-orientation half that comes from summing conservation over S. Adding it to the conjecture gives nothing new. It is the same open conjecture in different words, and the 5:1 version is just Seymour's 6-flow theorem rewritten the same way.
- **Novelty.** It's well known. The equivalence, including the Hoffman step that gives circulations with 1 ≤ f ≤ k−1 if and only if |δ⁻(U)| ≤ (k−1)|δ⁺(U)|, appears as a standard lemma in recent papers and goes back to Jaeger's survey work.
- **Search:** "nowhere-zero k-flow equivalent orientation every cut ratio k-1 Hoffman circulation".
- **Verdict:** don't keep it. It is a known equivalent reformulation of the hypothesis.

Sources:
- [Approximately Packing Dijoins via Nowhere-Zero Flows (arXiv 2311.04337)](https://arxiv.org/pdf/2311.04337)
- [Minimum Cost Nowhere-zero Flows and Cut-balanced Orientations (arXiv 2504.18767)](https://arxiv.org/abs/2504.18767)
- [ICALP 2025 version](https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/LIPIcs.ICALP.2025.46/LIPIcs.ICALP.2025.46.pdf)
- [Nowhere-zero flow (Wikipedia)](https://www.wikipedia.org/wiki/Nowhere-zero_flow)
