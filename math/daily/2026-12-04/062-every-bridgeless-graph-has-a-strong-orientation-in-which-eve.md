# Every bridgeless graph has a strong orientation in which every cut of 6 or more edges is crossed at least twice in each direction

- Hypothesis: #62 Tutte 5-flow conjecture ([file](../../hypotheses/062-tutte-5-flow-conjecture.md), [Lean](../../formal/H062.lean))
- Date: 2026-12-04
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human
- Lean: [062-every-bridgeless-graph-has-a-strong-orientation-in-which-eve.lean](062-every-bridgeless-graph-has-a-strong-orientation-in-which-eve.lean)

## Result
Let G be any finite bridgeless graph. Then G has an orientation with these properties:
* every edge cut (the set of edges between a vertex set S and its complement) that contains at least one edge is crossed at least once in each direction, so the orientation is strongly connected on each component;
* every edge cut with at least 6 edges is crossed at least twice in each direction.

Unconditionally, Robbins' theorem gives the first property. Seymour's 6-flow theorem, together with the counting below, gives two crossings in each direction only for cuts of at least 7 edges. A cut of 6 edges split 5 to 1 is compatible with every known flow theorem. The hypothesis rules out exactly this split.

## How it follows from the hypothesis
1. Apply the hypothesis to G. This gives an antisymmetric integer function f that vanishes off the edges and is conserved at every vertex. On every edge, f is nonzero with |f| < 5. So |f(v,w)| ≤ 4 for all pairs, and f(v,w) ≠ 0 on edges (`main`).
2. Orient v → w exactly when f(v,w) > 0. Only edges get an orientation, and antisymmetry with f ≠ 0 on edges gives each edge exactly one direction.
3. Antisymmetry gives Σ_{v∈S} Σ_{w∈S} f(v,w) = 0. Conservation then gives Σ_{v∈S} Σ_{w∉S} f(v,w) = 0, so the net flow across every cut is zero (`cross_sum_zero`, `pair_sum_zero`).
4. Split this zero sum into its positive and negative parts. Each forward arc carries at least 1, and each backward arc carries at most 4. This gives #out(S) ≤ 4·#in(S). Applying the same argument to -f gives #in(S) ≤ 4·#out(S) (`count_bound`).
5. Edges correspond to pairs with f ≠ 0. Splitting by sign gives |δ(S)| = #out + #in (`core`).
6. Arithmetic. If |δ(S)| ≥ 1 and one side were 0, the other side would be at most 0. If |δ(S)| ≥ 6 and one side were at most 1, the total would be at most 1 + 4 = 5.

## Why the hypothesis is needed
The conclusion fails exactly when some cut of size 6 to 10 has only one edge in one direction. Seymour's theorem gives a nowhere-zero 6-flow. Its sign orientation only guarantees out ≤ 5·in, which allows a 6-edge cut split 5:1. The hypothesis gives |f| ≤ 4, and this is what makes the 5:1 split impossible. No known unconditional argument gives the second property for cuts with 6 edges.

```lean
open Classical in
/-- Every finite bridgeless graph has an orientation in which every nonempty edge cut is
crossed in both directions, and every edge cut with at least six edges is crossed at least
twice in each direction. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsBridgeless G →
    ∃ O : V → V → Prop,
      (∀ v w, O v w → G.Adj v w) ∧
      (∀ v w, G.Adj v w → (O v w ↔ ¬ O w v)) ∧
      ∀ S : Finset V,
        (1 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2)).card →
          1 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ O p.1 p.2)).card ∧
          1 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ O p.2 p.1)).card) ∧
        (6 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2)).card →
          2 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ O p.1 p.2)).card ∧
          2 ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ O p.2 p.1)).card)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**Match.** In the Lean statement, each filter over ordered pairs `p.1 ∈ S, p.2 ∉ S, G.Adj` counts the edges of δ(S) exactly once, so the counts are right. The first conjunct says every nonempty cut is crossed at least once in each direction. That is Robbins-type strong connectivity on each component. The second conjunct says every cut with at least 6 edges is crossed at least twice in each direction. The English says the same and nothing more. Its added remark about strong connectivity per component is a correct consequence, not an extra claim.

**From the wild part.** I checked the English argument's claim about what is known without the hypothesis:
- Robbins' theorem gives the first property.
- Seymour's 6-flow theorem plus Hoffman-type counting gives "out ≤ 5·in". That forces at least 2 crossings each way on every cut of 7 or more edges.
- So everything the Result adds beyond known theorems is that some single orientation never splits a 6-edge cut 5:1, while also satisfying the other properties.
- That step uses |f| ≤ 4, which is exactly where 5-flow is stronger than 6-flow. The hypothesis is doing real work, not decoration, and the Result is a weakening of it, not a restatement.

**The risk.** The Result is a cut-orientation condition strictly between "has a 6-flow" and "has a 5-flow". The second property only matters for 6-edge cuts that are not covered in other ways:
- Cuts whose parts are separated by smaller cuts can be combined from those smaller cuts.
- Cuts with local edge-connectivity of at least 4 are handled by Nash-Williams' well-balanced orientations.
- The cuts left over (6 edges, both sides connected, all local connectivities ≤ 3) are not handled by anything I know of. That includes the cyclically 6-edge-connected cubic graphs that a minimal 5-flow counterexample would have to be (Kochol).

I couldn't derive the Result unconditionally from Seymour's construction (Z₂×Z₃ flow, then lifting), from Frank's orientation theory, or from Nash-Williams. That's why FROM_WILD is YES. I'm only moderately confident, though. A cleverer use of Seymour's proof or of submodular orientation theory could make this unconditional, so a hostile referee should note that possibility.

**Is it worth keeping?** It's a modest one. The derivation is the textbook sign-orientation counting, and the only payoff is ruling out 5:1 splits of 6-edge cuts. It's a correct, non-trivial conditional corollary, but a thin one.

**Searches.**
- Searched: "bridgeless graph orientation every edge cut at least 6 edges crossed at least twice each direction 5-flow conjecture". No source states this orientation property, either as a theorem or as known to be equivalent to or implied by 5-flow.
- Related results that turned up: the Hoffman ratio lemma and orientations, Kochol's reduction to cyclically 6-edge-connected cubic graphs, Seymour's 6-flow theorem, and the Jaeger circular-flow and modulo-orientation literature. Links:
  - https://dwest.web.illinois.edu/openp/tut5flow.html
  - https://arxiv.org/pdf/1412.5398
  - https://arxiv.org/pdf/1306.5645
  - https://arxiv.org/pdf/math/0607077
  - https://arxiv.org/pdf/1512.06214
  - https://en.wikipedia.org/wiki/Nowhere-zero_flow
