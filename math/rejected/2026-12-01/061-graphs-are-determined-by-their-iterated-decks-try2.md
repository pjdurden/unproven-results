# Graphs are determined by their iterated decks

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [061-graphs-are-determined-by-their-iterated-decks-try2.lean](061-graphs-are-determined-by-their-iterated-decks-try2.lean)

## Result

Define iterated hypomorphism by recursion on the depth k:
- G and H are 0-hypomorphic when they are isomorphic.
- G and H are (k+1)-hypomorphic when some bijection σ between their vertex sets makes each card G − v k-hypomorphic to the card H − σ(v).

So 1-hypomorphic is ordinary hypomorphic. A larger k is a weaker condition. At depth k the cards only have to match after k more rounds of deletion, and each round may use a new bijection.

**Result.** For every k, two finite graphs G and H with |V(G)| ≥ k + 2 that are k-hypomorphic are isomorphic.

The extreme case k = n − 2 is the most striking. There the comparison bottoms out at 2-vertex graphs, so the only check at the leaves is whether a pair is an edge or a non-edge. The result says that this edge/non-edge pattern, read along a system of deletion bijections that fits together, determines the graph up to isomorphism.

## How it follows from the hypothesis

1. **Induction on k, for all pairs of vertex types at once.** For k = 0, 0-hypomorphic means isomorphic, so there is nothing to prove.
2. **Inductive step: unfold the definition.** Suppose |V| ≥ k + 3 and G, H are (k+1)-hypomorphic. Unfolding gives a bijection σ : V ≃ W such that G − v and H − σ(v) are k-hypomorphic for every v.
3. **Each card is big enough.** The card G − v lives on the subtype {v}ᶜ, which has |V| − 1 ≥ k + 2 vertices.
4. **Apply the induction hypothesis to the cards.** By step 3, G − v ≅ H − σ(v) for every v. So σ witnesses that G and H are hypomorphic.
5. **Apply the reconstruction conjecture.** Since |V| ≥ k + 3 ≥ 3, the Hypothesis turns the hypomorphism from step 4 into G ≅ H.

The conjecture is used once at every level of the recursion, each time on a different pair of graphs: the cards of cards, then the cards, then the graphs themselves.

## Why the hypothesis is needed

The case k = 1 of the Result is exactly the reconstruction conjecture. So the Result implies the Hypothesis, and the theorem `reverse` below proves this. Proving the Result without the Hypothesis would therefore settle the open conjecture. The Result is in fact equivalent to the Hypothesis, and it is a strengthening of it: from depth 2 on, the cards only need to be hypomorphic after further deletions, not isomorphic.

```lean
/-- Iterated hypomorphism: depth `0` is isomorphism; depth `k+1` asks for a bijection `σ`
such that every card `G - v` is depth-`k` hypomorphic to the card `H - σ v`. -/
def IterHypomorphic : ℕ → (V W : Type) → SimpleGraph V → SimpleGraph W → Prop
  | 0, _, _, G, H => Nonempty (G ≃g H)
  | k + 1, V, W, G, H => ∃ σ : V ≃ W, ∀ v : V,
      IterHypomorphic k ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- A finite graph on at least `k + 2` vertices is determined up to isomorphism by its
depth-`k` iterated deck structure. -/
def Result : Prop :=
  ∀ (k : ℕ) (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    k + 2 ≤ Fintype.card V → IterHypomorphic k V W G H → Nonempty (G ≃g H)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH:** The English statement says: for every k, k-hypomorphic graphs with |V| ≥ k+2 are isomorphic. That is exactly what the Lean says. The side remarks also hold. Isomorphic graphs are hypomorphic, so by induction k-hypomorphic implies (k+1)-hypomorphic, which makes a larger k a weaker condition. And k=1 with |V| ≥ 3 is exactly the Hypothesis.
- **FROM_WILD:** NO, because the Result is just a restatement of the Hypothesis. The write-up itself says the two are equivalent, since k=1 of the Result is the conjecture word for word. The proof is the trivial induction: apply the conjecture at each level of the recursion. The k ≥ 2 cases are routine bookkeeping and add no mathematical content. A standard argument shows the "iterated deck" idea gives nothing new: if every finite graph on at least 3 vertices is reconstructible, then by induction on depth every iterated deck pins down the graph. This is the same statement as the conjecture, packaged in a different form. It falls under "restatement or special case," so it is not worth keeping.
- **NOVELTY:** One standard search, "iterated hypomorphism reconstruction conjecture 'hypomorphic' cards of cards equivalent," found no paper using this exact iterated-hypomorphism definition. It found only the standard definitions of deck and hypomorphism (Wikipedia, Kaschek's notes, and arXiv math/0503316) and the infinite-graph counterexamples (arXiv 1606.02926, 1611.04370). It isn't in the literature because it is an immediate corollary of the conjecture by induction, not because it is a new result. The term "k-deck" in the literature means something different: the multiset of k-vertex induced subgraphs.

Sources:
- [Reconstruction conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Reconstruction_conjecture)
- [Kaschek notes](https://www.ub.edu/comb/koljaknauer//conf/Kaschek.pdf)
- [The Reconstruction of Graphs (arXiv math/0503316)](https://arxiv.org/pdf/math/0503316)
- [Counterexample for locally finite trees (arXiv 1606.02926)](https://arxiv.org/pdf/1606.02926)
- [Non-reconstructible locally finite graphs (arXiv 1611.04370)](https://arxiv.org/pdf/1611.04370)
