# If every vertex-deleted subgraph is self-complementary, the graph is self-complementary

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [061-if-every-vertex-deleted-subgraph-is-self-complementary-the-g-try1.lean](061-if-every-vertex-deleted-subgraph-is-self-complementary-the-g-try1.lean)

## Result
Let G be a finite simple graph with at least 3 vertices. Suppose every one-vertex-deleted subgraph G - v is self-complementary, meaning G - v is isomorphic to its own complement. Then G is self-complementary: G is isomorphic to its complement Gᶜ.

## How it follows from the hypothesis
1. Deleting a vertex and taking the complement can be done in either order. For any vertex set s, the complement of G restricted to s is the same graph as Gᶜ restricted to s. In Lean the identity map on s is a graph isomorphism `(G.induce s)ᶜ ≃g Gᶜ.induce s` (lemma `induceComplIso`). It works because two distinct vertices of s are distinct in V, and adjacency is inherited.
2. Fix a vertex v. By assumption there is an isomorphism G - v ≅ (G - v)ᶜ. Compose it with step 1 for s = {v}ᶜ to get G - v ≅ Gᶜ - v.
3. So the identity bijection σ = id on V shows that G and Gᶜ are hypomorphic: each card of G is isomorphic to the matching card of Gᶜ.
4. The reconstruction hypothesis, applied to G and H = Gᶜ with |V| ≥ 3, gives G ≅ Gᶜ.

## Why the hypothesis is needed
The assumption is purely local. It only says that each card G - v has an isomorphism to its complement, and these isomorphisms can be completely unrelated for different v. There is no known way to glue them into one isomorphism between G and Gᶜ. Being self-complementary is not a property the deck is known to determine. Counting tools such as Kelly's lemma only show that G and Gᶜ have the same number of edges (and the same subgraph counts), and none of that produces an isomorphism. The step that turns "G and Gᶜ have the same deck" into "G ≅ Gᶜ" is exactly the content of the reconstruction conjecture.

The bound of 3 vertices matters. On 2 vertices both cards are a single vertex, which is self-complementary, yet neither K2 nor its complement is self-complementary.

```lean
/-- If every one-vertex-deleted subgraph of a finite graph on at least 3 vertices is
self-complementary, then the graph itself is self-complementary. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 3 ≤ Fintype.card V →
    (∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g (G.induce ({v}ᶜ : Set V))ᶜ)) →
    Nonempty (G ≃g Gᶜ)
```

## Check report (separate AI call)
Lean proves the result WITHOUT the hypothesis, so it does not come from it
