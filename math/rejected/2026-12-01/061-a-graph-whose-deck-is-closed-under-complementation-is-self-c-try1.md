# A graph whose deck is closed under complementation is self-complementary

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [061-a-graph-whose-deck-is-closed-under-complementation-is-self-c-try1.lean](061-a-graph-whose-deck-is-closed-under-complementation-is-self-c-try1.lean)

## Result
Let G be a finite simple graph with at least 3 vertices. Suppose there is a bijection σ of its vertex set such that, for every vertex v, the card G - v is isomorphic to the complement of the card G - σ(v). In other words, the deck of G is closed under complementing each card. Then G is self-complementary: G is isomorphic to its complement Gᶜ.

The hypothesis only gives local information. Each one-vertex-deleted subgraph pairs up with the complement of another one. The conclusion is global: a single isomorphism between G and Gᶜ. Nothing in the hypothesis says how the separate card isomorphisms could be put together into that one map.

## How it follows from the hypothesis
1. Lemma `induce_compl_eq`: for any vertex set s, taking the complement and then the induced subgraph gives the same graph as taking the induced subgraph and then the complement: (Gᶜ)[s] = (G[s])ᶜ. Both adjacency relations say "u ≠ v and u, v are not adjacent in G". The only gap is that one compares the underlying vertices and the other compares elements of the subtype, and `Subtype.ext` closes it.
2. Rewriting with step 1 turns the assumption "G - v ≅ (G - σ v)ᶜ for all v" into "G - v ≅ Gᶜ - σ v for all v". So σ shows that G and Gᶜ are hypomorphic.
3. G has at least 3 vertices, so the reconstruction hypothesis applied to H = Gᶜ gives G ≅ Gᶜ.

## Why the hypothesis is needed
Without reconstruction there is no known way to combine the card isomorphisms G - v ≅ (G - σ v)ᶜ into an isomorphism G ≅ Gᶜ. A proof of the Result outright would settle the reconstruction conjecture for every pair made of a graph and its complement, which is an open case. The numerical consequences you can get without the hypothesis are much weaker. For example, Kelly's counting lemma shows such a G has exactly n(n-1)/4 edges, but that does not give the isomorphism. The bound of 3 vertices is also needed: on 2 vertices, K₂ and its complement 2K₁ have the same deck but are not isomorphic.

```lean
/-- A finite graph on at least 3 vertices whose deck is closed under complementation
(each card `G - v` is isomorphic to the complement of the card `G - σ v`, for a
bijection `σ`) is self-complementary. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 3 ≤ Fintype.card V →
    (∃ σ : V ≃ V, ∀ v : V,
      Nonempty (G.induce ({v}ᶜ : Set V) ≃g (G.induce ({σ v}ᶜ : Set V))ᶜ)) →
    Nonempty (G ≃g Gᶜ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English statement matches the Lean `Result`. Both say: if G has at least 3 vertices and some bijection σ makes each card G − v isomorphic to the complement of the card G − σ(v), then G ≅ Gᶜ. The English adds nothing beyond that.
- **FROM_WILD:** The Result is just the Hypothesis applied to H = Gᶜ. The only extra step is the routine fact that taking an induced subgraph and taking a complement can be done in either order ((Gᶜ)[s] = (G[s])ᶜ). So the Result is a special case of the reconstruction conjecture: the case where the second graph is the complement of the first. The hypothesis is used once and nothing new is built from it. The writeup admits this when it says proving the Result outright "would settle the reconstruction conjecture for every pair made of a graph and its complement." Restatements and special cases count as NO under the rules given.
- **NOVELTY:** That reconstruction implies "G hypomorphic to Gᶜ ⇒ G ≅ Gᶜ" is folklore, since it is just the conjecture with H = Gᶜ. It is also already a topic in the literature:
  - There is an exhaustive check that self-complementary graphs on up to 17 vertices are determined by their decks.
  - Papers study hypomorphy "up to complementation."
  
  I didn't find a paper that states this exact implication as its own result, but it is the obvious consequence and the field already covers it. Kelly's lemma gives only the edge count n(n−1)/4, as the writeup itself says.
- **Searches:** I ran one search, "graph hypomorphic to its complement self-complementary reconstruction conjecture."
- **Verdict:** Don't keep it. It's a special case of the conjecture, wrapped in a one-line lemma.

Sources:
- [Reconstruction conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Reconstruction_conjecture)
- [Exhaustive Verification of Weak Reconstruction For Self Complementary Graphs](https://ar5iv.arxiv.org/html/1012.5995)
- [Hypomorphy of graphs up to complementation (arXiv math/0601118)](https://arxiv.org/abs/math/0601118)
- [Springer s40065-020-00297-8](https://link.springer.com/content/pdf/10.1007/s40065-020-00297-8.pdf)
