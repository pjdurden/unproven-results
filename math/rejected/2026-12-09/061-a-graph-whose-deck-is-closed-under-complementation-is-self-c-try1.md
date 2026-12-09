# A graph whose deck is closed under complementation is self-complementary

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [061-a-graph-whose-deck-is-closed-under-complementation-is-self-c-try1.lean](061-a-graph-whose-deck-is-closed-under-complementation-is-self-c-try1.lean)

## Result
Let G be a finite simple graph with at least 3 vertices. Suppose its deck is closed under complementation: there is a bijection σ of the vertices such that, for every vertex v, the card G − v is isomorphic to the complement of the card G − σ(v). Then G is isomorphic to its own complement.

## How it follows from the hypothesis
1. For any vertex set S, taking the complement and taking the induced subgraph can be done in either order: the complement of G[S] is isomorphic to Gᶜ[S], through the identity map on S. Two distinct vertices of S are adjacent in either graph exactly when they are distinct and not adjacent in G (`complInduceIso`).
2. Fix the bijection σ from the assumption. For each v, the given isomorphism G − v ≅ (G − σ v)ᶜ composed with the isomorphism from step 1 gives G − v ≅ Gᶜ − σ v.
3. So G and Gᶜ are hypomorphic through σ: they have the same deck.
4. G has at least 3 vertices, so the reconstruction hypothesis applied to G and H = Gᶜ gives G ≅ Gᶜ.

## Why the hypothesis is needed
The assumption only describes the vertex-deleted subgraphs. Self-complementarity asks for one global isomorphism G → Gᶜ. Without reconstruction, the standard deck-counting arguments get much less out of this assumption. Kelly-type edge counting gives (n−2)|E(G)| = (n−2)|E(Gᶜ)|, so G and Gᶜ have the same number of edges and n ≡ 0 or 1 (mod 4). That is a necessary condition for self-complementarity but does not imply it. No known unconditional argument builds the isomorphism G ≅ Gᶜ from this deck condition. The step that actually produces it is the reconstruction conjecture applied to the pair (G, Gᶜ).

```lean
/-- If the deck of `G` is closed under complementation (some bijection `σ` matches each card
`G - v` with the complement of the card `G - σ v`), then `G` is self-complementary. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    (∃ σ : V ≃ V, ∀ v : V,
      Nonempty (G.induce ({v}ᶜ : Set V) ≃g (G.induce ({σ v}ᶜ : Set V))ᶜ)) →
    Nonempty (G ≃g Gᶜ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says exactly what `Result` says. A complement-closed deck (via a bijection σ with G − v ≅ (G − σv)ᶜ for every v) plus at least 3 vertices gives G ≅ Gᶜ. The English claims nothing beyond that.
- **FROM_WILD.** The derivation is the hypothesis applied to one case, H := Gᶜ, plus a basic fact: complementing and taking an induced subgraph give the same graph in either order. The premise of `Result` is just "G is hypomorphic to Gᶜ" written out, so `Result` is the reconstruction conjecture restricted to the pair (G, Gᶜ). The hypothesis does all the work, but only through a trivial instantiation. Under the referee rules, a special case with no extra mathematical content is a NO. The note "why the hypothesis is needed" only says no unconditional proof is known. It adds nothing to the result.
- **NOVELTY.** "Hypomorphic to its complement implies self-complementary" follows immediately from the reconstruction conjecture, and anyone in the area would read it as folklore. Closely related published work exists:
  - **Self-complementary graphs.** Reconstruction of self-complementary graphs has been studied directly. One paper reports an exhaustive computer check of weak reconstruction for self-complementary graphs up to 17 vertices.
  - **Hypomorphy up to complementation.** Pouzet and coauthors study a related question: when must graphs that are hypomorphic up to complementation be equal up to complementation? They get only a partial characterisation. A follow-up notes that a full positive answer in some cases would imply Ulam's reconstruction conjecture.

  I found no paper that states this exact corollary. That is expected, because it is a direct specialisation of the conjecture, not a new result.
- **Verdict.** Not worth keeping. It restates the conjecture for the case H = Gᶜ.
- **Search run:** "graph hypomorphic to its complement self-complementary reconstruction conjecture".

Sources:
- [Reconstruction conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Reconstruction_conjecture)
- [Hypomorphy of graphs up to complementation, arXiv math/0601118](https://arxiv.org/abs/math/0601118)
- [Exhaustive Verification of Weak Reconstruction for Self Complementary Graphs, arXiv 1012.5995](https://ar5iv.arxiv.org/html/1012.5995)
- [Claw-freeness, 3-homogeneous subsets of a graph and a reconstruction problem, arXiv 1309.1835](https://arxiv.org/pdf/1309.1835)
- [On the structure of self-complementary graphs, arXiv 1308.6139](https://arxiv.org/pdf/1308.6139)
