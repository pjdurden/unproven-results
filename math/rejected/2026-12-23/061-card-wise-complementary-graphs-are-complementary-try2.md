# Card-wise complementary graphs are complementary

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [061-card-wise-complementary-graphs-are-complementary-try2.lean](061-card-wise-complementary-graphs-are-complementary-try2.lean)

## Result

Let G and H be finite simple graphs, with G having at least 3 vertices. Suppose there is a bijection σ from the vertices of G to the vertices of H such that, for every vertex v, the card G − v is isomorphic to the complement of the card H − σ(v). Then G is isomorphic to the complement of H.

Put simply, if each one-vertex-deleted subgraph of G is the complement of the matching one-vertex-deleted subgraph of H, then G is the complement of H. A special case is H = G. If some permutation σ makes every card G − v the complement of G − σ(v), then G is self-complementary.

## How it follows from the hypothesis

1. Complementing a graph commutes with taking induced subgraphs. For any vertex set s, (H[s])ᶜ is isomorphic to Hᶜ[s]. The identity map works because two distinct subtype elements have distinct underlying vertices (lemma `complInduce`).
2. Take the bijection σ with G − v ≃ (H − σv)ᶜ. Compose each of these isomorphisms with step 1 to get G − v ≃ Hᶜ − σv for every v. So G and Hᶜ are hypomorphic through σ.
3. G has at least 3 vertices, so the reconstruction hypothesis applied to G and Hᶜ gives G ≃ Hᶜ.
4. Conversely (theorem `reverse`), assume the Result and let G and H be hypomorphic. Step 1 applied to Hᶜ, together with Hᶜᶜ = H, gives H − σv ≃ (Hᶜ − σv)ᶜ. So G − v ≃ (Hᶜ − σv)ᶜ for every v. The Result then gives G ≃ Hᶜᶜ = H. This is exactly the reconstruction conjecture.

## Why the hypothesis is needed

Step 4 shows that the Result implies the full reconstruction conjecture for every pair of graphs with at least 3 vertices. A proof of the Result that did not use the hypothesis would therefore settle the reconstruction conjecture, which is open. The card-wise data does not give a vertex map that works. Each isomorphism G − v ≃ Hᶜ − σv can relabel the vertices freely, and these relabelings need not fit together into a single map from G to Hᶜ. Only the reconstruction claim joins them up.

```lean
/-- If each one-vertex-deleted subgraph of `G` is the complement of the corresponding
one-vertex-deleted subgraph of `H` (under some bijection of vertices), and `G` has at
least 3 vertices, then `G` is isomorphic to the complement of `H`. -/
def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ Fintype.card V →
    (∃ σ : V ≃ W, ∀ v : V,
      Nonempty (G.induce ({v}ᶜ : Set V) ≃g (H.induce ({σ v}ᶜ : Set W))ᶜ)) →
    Nonempty (G ≃g Hᶜ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English text says exactly what Result says. G has at least 3 vertices, and there is a bijection σ with G − v ≅ (H − σv)ᶜ for every v. The conclusion is G ≅ Hᶜ. Nothing is added or dropped.

FROM_WILD is NO because Result is the hypothesis restated, not a consequence of it. The only extra ingredient is that taking a complement commutes with taking an induced subgraph, (H[s])ᶜ ≅ Hᶜ[s], which is trivial. With that, Result is just the hypothesis applied to the pair (G, Hᶜ). Step 4 of the submission shows the converse in the same way. So Result is the reconstruction conjecture rewritten through the complement. The hypothesis is used once, on a specific instance, and the proof contains nothing beyond relabelling. The "why the hypothesis is needed" section makes this point itself: Result is equivalent to the conjecture.

NOVELTY is KNOWN. The duality behind this is a standard fact in reconstruction theory: complementing every card of a deck gives the deck of the complement, so G is reconstructible exactly when Gᶜ is. Wikipedia mentions the duality for vertex reconstruction and says edge reconstruction has none. arXiv 2601.00620 lists "G is reconstructible iff Gᶜ is" as a known result. The self-complementary special case in the write-up is also a trivial instance.

Verdict: discard. This is a definitional reformulation of the conjecture, not a new consequence of it.

Search: "reconstruction conjecture graph reconstructible if and only if complement reconstructible".

Sources:
- [Reconstruction conjecture – Wikipedia](https://en.wikipedia.org/wiki/Reconstruction_conjecture)
- [arXiv 2601.00620 – A Reduction of the Reconstruction Conjecture using Domination and Vertex Pair Parameters](https://arxiv.org/html/2601.00620v1)
