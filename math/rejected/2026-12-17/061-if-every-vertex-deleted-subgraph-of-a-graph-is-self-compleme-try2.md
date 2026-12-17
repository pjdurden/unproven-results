# If every vertex-deleted subgraph of a graph is self-complementary, the graph is self-complementary

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [061-if-every-vertex-deleted-subgraph-of-a-graph-is-self-compleme-try2.lean](061-if-every-vertex-deleted-subgraph-of-a-graph-is-self-compleme-try2.lean)

## Result

Let G be a finite simple graph with at least 3 vertices. Suppose that for every vertex v, the subgraph G - v is isomorphic to its own complement. Then G is isomorphic to its own complement.

This is a local-to-global statement about self-complementarity. The assumption only says that each card G - v has an isomorphism with its complement, and these isomorphisms are separate and need not agree with each other. The conclusion asks for one global isomorphism G ≅ Gᶜ. I know of no direct way to glue the separate card isomorphisms into one. For example, C5 satisfies the assumption, since each card is P4, which is self-complementary. Nothing in the assumption says how the anti-isomorphisms of the five P4 cards fit together.

## How it follows from the hypothesis

1. **Complement commutes with vertex deletion.** For any vertex set s, the subgraph of Gᶜ induced on s is equal to the complement of the subgraph of G induced on s. Two distinct vertices of s are adjacent in either graph exactly when they are distinct and not adjacent in G. Lean lemma: `induce_compl`.
2. **G is hypomorphic to its complement.** Take σ to be the identity bijection of V. For each v, the assumption gives an isomorphism G - v ≅ (G - v)ᶜ. By step 1, (G - v)ᶜ is the same graph as Gᶜ - v. So G - v ≅ Gᶜ - σ v for every v, which means G and Gᶜ have the same deck.
3. **Apply the reconstruction conjecture.** G has at least 3 vertices and is hypomorphic to Gᶜ, so the Hypothesis gives an isomorphism G ≅ Gᶜ.

## Why the hypothesis is needed

The assumption gives a separate isomorphism between each card and its complement, and nothing links them. To get a global isomorphism G ≅ Gᶜ, you have to turn deck-level information into an isomorphism of the whole graph. That is exactly the hard, open part of the reconstruction conjecture, applied here to the pair (G, Gᶜ). Edge counting shows only that such a G has n ≡ 1 (mod 4) vertices and is (n-1)/2-regular. Many regular graphs meet those numerical conditions without being self-complementary, so counting alone cannot give the result. No unconditional proof of this local-to-global property is available from Mathlib or from elementary arguments.

```lean
/-- A finite graph on at least 3 vertices all of whose vertex-deleted subgraphs are
self-complementary is itself self-complementary. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    (∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g (G.induce ({v}ᶜ : Set V))ᶜ)) →
    Nonempty (G ≃g Gᶜ)
```

## Check report (separate AI call)
Lean proves the result WITHOUT the hypothesis, so it does not come from it
