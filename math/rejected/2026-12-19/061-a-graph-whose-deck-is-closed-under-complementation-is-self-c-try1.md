# A graph whose deck is closed under complementation is self-complementary

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [061-a-graph-whose-deck-is-closed-under-complementation-is-self-c-try1.lean](061-a-graph-whose-deck-is-closed-under-complementation-is-self-c-try1.lean)

## Result
Let G be a finite simple graph with at least 3 vertices. Suppose some bijection σ of its vertices makes each vertex-deleted subgraph G - v isomorphic to the complement of G - σ(v). In other words, complementing every card of G gives back the same deck. Then G is isomorphic to its complement Gᶜ.

## How it follows from the hypothesis
1. **Deleting a vertex commutes with complementing.** For any vertex set S, the subgraph of Gᶜ induced on S is the complement of the subgraph of G induced on S. Two distinct vertices of S are adjacent in Gᶜ exactly when they are not adjacent in G, and distinctness inside S is the same as distinctness in V. The Lean proof builds this isomorphism (`complInduceIso`) using the identity map on S.
2. **G and Gᶜ are hypomorphic.** For each vertex v, the assumption gives G - v ≅ (G - σv)ᶜ. Step 1 gives (G - σv)ᶜ ≅ Gᶜ - σv. Composing the two isomorphisms gives G - v ≅ Gᶜ - σv, so σ is a hypomorphism from G to Gᶜ.
3. **Apply reconstruction.** G has at least 3 vertices and is hypomorphic to Gᶜ, so the Hypothesis with H = Gᶜ gives G ≅ Gᶜ.

## Why the hypothesis is needed
The assumption only says the deck of G and the deck of Gᶜ agree card by card up to a relabelling. It gives no global map between G and Gᶜ. Kelly-type counting does recover the edge count from it (G must have n(n-1)/4 edges, so n ≡ 0 or 1 mod 4). But having the right number of edges, or the right counts of small subgraphs, does not produce an isomorphism G ≅ Gᶜ.

To get that isomorphism you must rebuild G from its deck, at least for this pair. That is exactly what the reconstruction conjecture provides. Without it, there is no general argument that turns a deck closed under complementation into a self-complementary graph.

```lean
/-- A finite graph on at least 3 vertices whose deck is closed under complementation
(each card `G - v` is the complement of the card `G - σ v`) is self-complementary. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 3 ≤ Fintype.card V →
    (∃ σ : V ≃ V, ∀ v : V,
      Nonempty (G.induce ({v}ᶜ : Set V) ≃g (G.induce ({σ v}ᶜ : Set V))ᶜ)) →
    Nonempty (G ≃g Gᶜ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

- **Match.** The English statement says the same thing as `Result`. A bijection σ with G−v ≅ (G−σv)ᶜ for every v, on at least 3 vertices, gives G ≅ Gᶜ. "Complementing every card gives back the same deck" is a fair paraphrase, and the English claims nothing more.
- **Why FROM_WILD is NO: it's a special case.** The proof plugs H = Gᶜ into the Hypothesis. The only other step is the routine identity that induced subgraphs commute with complement. The assumption in `Result` is just "G is hypomorphic to Gᶜ" written another way. So `Result` is the reconstruction conjecture restricted to the pair (G, Gᶜ). That makes it a direct special case, and the conjecture is used in a purely instantiated way. The section "Why the hypothesis is needed" only shows that the hypothesis can't be dropped. It doesn't show anything interesting comes out of it. Any statement of the form "reconstruction holds for pairs with property P" is a corollary of this kind.
- **Novelty.** I found no source stating this exact corollary. It is folklore-level: Wikipedia already notes that complementing every card reconstructs the complement. Related work exists:
  - Hypomorphy "up to complementation" ([arXiv math/0601118](https://arxiv.org/abs/math/0601118), [arXiv 1501.05181](https://arxiv.org/pdf/1501.05181)).
  - An exhaustive computer check that self-complementary graphs up to 17 vertices are determined by their decks ([arXiv 1012.5995](https://ar5iv.arxiv.org/html/1012.5995)).
  - The [Wikipedia page on the reconstruction conjecture](https://en.wikipedia.org/wiki/Reconstruction_conjecture).
  
  None of this rescues the result. A special case of an open conjecture isn't new mathematics.
- **Verdict:** not worth keeping.

Search used: "reconstruction conjecture self-complementary graph deck closed under complementation hypomorphic to complement".
