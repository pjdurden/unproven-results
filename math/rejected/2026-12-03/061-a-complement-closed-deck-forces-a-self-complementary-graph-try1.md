# A complement-closed deck forces a self-complementary graph

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [061-a-complement-closed-deck-forces-a-self-complementary-graph-try1.lean](061-a-complement-closed-deck-forces-a-self-complementary-graph-try1.lean)

## Result
Let G be a finite simple graph with at least 3 vertices. Suppose there is a permutation σ of its vertices such that, for every vertex v, the vertex-deleted subgraph G − v is isomorphic to the complement of G − σ(v). Then G is isomorphic to its complement, so G is self-complementary.

The special case σ = id says: if every one-vertex-deleted subgraph of G is self-complementary, then G is self-complementary. C5 is an example: each of its cards is P4, which is self-complementary, and C5 is self-complementary. The bound of 3 vertices is needed. K2 has both cards equal to K1, which is self-complementary, but K2 is not self-complementary.

## How it follows from the hypothesis
1. For any vertex set s, the complement of the induced subgraph G[s] is the same graph as the induced subgraph of the complement, Gᶜ[s]. The identity map on s is an isomorphism, because two distinct elements of s are adjacent in either graph exactly when the underlying vertices are distinct and not adjacent in G (lemma `complInduceIso`).
2. Apply step 1 with s = V ∖ {σ v}. Composing the given isomorphism G − v ≅ (G − σ v)ᶜ with it gives G − v ≅ Gᶜ − σ v for every v.
3. So σ is a hypomorphism from G to its complement Gᶜ: the two graphs have the same deck.
4. G has at least 3 vertices, so the hypothesis with H = Gᶜ gives an isomorphism G ≅ Gᶜ.

## Why the hypothesis is needed
The condition only says that the deck of G is closed under complementation. Turning that into a global isomorphism G ≅ Gᶜ means rebuilding a graph from its deck, and that is the reconstruction conjecture. The usual unconditional tools (Kelly's lemma, reconstruction of the degree sequence and the edge count) only show that G has n(n−1)/4 edges and a degree sequence symmetric under d ↦ n−1−d. When σ is a general permutation these constraints do not make G regular or put it in any other class already known to be reconstructible. As far as I know, without the conjecture there is no known argument that a complement-closed deck forces self-complementarity. The K2 example shows the statement fails below 3 vertices, which is where the conjecture itself fails.

```lean
/-- If some permutation `σ` of the vertices makes each vertex-deleted subgraph `G - v`
isomorphic to the complement of `G - σ v`, then `G` is self-complementary. -/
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

**Match.** The English statement says the same thing as Result. Both assume a finite graph G on at least 3 vertices and a permutation σ with G−v ≅ (G−σv)ᶜ for every v, and both conclude G ≅ Gᶜ. The C5 and K2 examples are side remarks and don't add to the claim.

**Why FROM_WILD is NO.**
- **The conjecture is only instantiated.** The proof just rewrites (G−σv)ᶜ as Gᶜ−σv using complement-of-induced = induced-of-complement. That makes σ a hypomorphism from G to Gᶜ, and the proof then applies the Hypothesis with H := Gᶜ. Nothing else happens.
- **It is a special case, not a consequence.** Result is the reconstruction conjecture restricted to pairs of the form (G, Gᶜ). That is exactly the "special case / trivially instantiated" pattern this check is meant to reject.
- **Nothing builds on the hypothesis.** The only new mathematics is a one-line identity about complements.
- **The "why the hypothesis is needed" section argues the wrong point.** It argues that the special case is open on its own. Even if that is true, it shows the claim is no easier than a case of the conjecture. It does not show anything interesting follows from the conjecture.
- **Not worth keeping.** Any special case of RC can be dressed up this way. For example, "graphs hypomorphic to their reversal / their line graph / … are isomorphic to it" would all pass in the same manner.

**Novelty.** One web search did not turn up this exact statement ("a graph hypomorphic to its own complement is self-complementary"). Related work I found:
- Exhaustive checks that self-complementary graphs up to 17 vertices are reconstructible ([ar5iv 1012.5995](https://ar5iv.arxiv.org/html/1012.5995)). That is about reconstructing self-complementary graphs, which is the reverse direction.
- Work on k-hypomorphy up to complementation ([arXiv math/0601118](https://arxiv.org/abs/math/0601118), [arXiv 1309.1835](https://arxiv.org/pdf/1309.1835), [Springer s40065-020-00297-8](https://link.springer.com/content/pdf/10.1007/s40065-020-00297-8.pdf)). It shows that for 4 ≤ k ≤ n−4, graphs that are k-hypomorphic up to complementation are isomorphic or complementary. Result is the k = n−1 case, which is not covered there.
- Background: [Reconstruction conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Reconstruction_conjecture).

"Not found" doesn't save it: the statement is still just a special case of the hypothesis.

Verdict: discard.
