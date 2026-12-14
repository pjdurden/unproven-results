# Graphs on at least 4 vertices are determined by their consistently labelled 2-vertex-deleted subgraphs

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [061-graphs-on-at-least-4-vertices-are-determined-by-their-consis-try1.lean](061-graphs-on-at-least-4-vertices-are-determined-by-their-consis-try1.lean)

## Result
Let G and H be finite simple graphs, where G has at least 4 vertices. Suppose there is a bijection σ from the vertices of G to the vertices of H such that, for every pair of distinct vertices u and v, deleting u and v from G gives a graph isomorphic to the one obtained by deleting σu and σv from H. Then G is isomorphic to H.

So the 2-deck determines the whole graph, as long as the 2-deck comes with one vertex matching that works for every pair at once. Without the hypothesis this is not known. The listed consequence ("every invariant is determined by the deck") assumes the 1-deck is known. Here we only have information about graphs that are two vertices smaller.

## How it follows from the hypothesis
1. Fix a vertex v of G. We want G - v ≅ H - σv. These graphs have n - 1 ≥ 3 vertices.
2. Restricting σ gives a bijection σ' from V \ {v} to W \ {σv} (`restrictEquiv`).
3. For each vertex x of G - v, removing x from G - v gives the same graph as G - {x, v}. On the H side, removing σ'x from H - σv gives the same graph as H - {σx, σv} (`nestedIso`). By assumption G - {x, v} ≅ H - {σx, σv}. Chaining these isomorphisms shows that G - v and H - σv are hypomorphic via σ'.
4. Since G - v has at least 3 vertices, the reconstruction hypothesis gives G - v ≅ H - σv.
5. Step 4 holds for every v, so G and H are hypomorphic via σ. G has at least 3 vertices, so the hypothesis applied a second time gives G ≅ H.

## Why the hypothesis is needed
The assumption only tells us about subgraphs two vertices smaller than G. To get from there to G you have to reconstruct twice: first each card G - v from its own labelled deck, then G from the deck of those cards. No unconditional argument is known for either step. The second step is exactly the reconstruction conjecture, and the first step is the conjecture again on n - 1 vertices. Kelly-type counting recovers numerical invariants like degrees, but not an isomorphism.

```lean
/-- If some bijection of vertices matches every 2-vertex-deleted subgraph of `G`
with the corresponding 2-vertex-deleted subgraph of `H` (and `G` has at least 4
vertices), then `G` and `H` are isomorphic. -/
def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    4 ≤ Fintype.card V →
    ∀ σ : V ≃ W,
      (∀ u v : V, u ≠ v →
        Nonempty (G.induce ({u, v}ᶜ : Set V) ≃g H.induce ({σ u, σ v}ᶜ : Set W))) →
      Nonempty (G ≃g H)
```

## Check report (separate AI call)
Lean proves the result WITHOUT the hypothesis, so it does not come from it
