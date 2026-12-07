# Under the reconstruction conjecture, every iterated deck determines the graph

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [061-under-the-reconstruction-conjecture-every-iterated-deck-dete-try2.lean](061-under-the-reconstruction-conjecture-every-iterated-deck-dete-try2.lean)

## Result
Define the iterated decks recursively:
- Two graphs are **0-hypomorphic** when they are isomorphic.
- They are **(k+1)-hypomorphic** when some bijection σ between their vertex sets makes each card G − v k-hypomorphic to the card H − σv.

So 1-hypomorphic means hypomorphic in the usual sense: the decks are equal. 2-hypomorphic means the multisets of decks of the cards are equal, and so on.

**Result:** for every k, any two finite graphs with at least k + 2 vertices that are k-hypomorphic are isomorphic.

For k ≥ 2 this asks for much less than equal decks. The cards themselves never have to be isomorphic. They only need to match k − 1 levels further down. Even so, the Result says this nested and much coarser information still determines the graph.

## How it follows from the hypothesis
The proof is by induction on k, for all vertex types and all graphs at once.

1. **Base case, k = 0.** 0-hypomorphic means isomorphic, so there is nothing to prove.
2. **Counting step.** For a finite vertex type V and a vertex v, the set {v}ᶜ has exactly |V| − 1 elements. The proof builds a bijection Option({v}ᶜ) ≃ V from `Equiv.optionSubtypeNe`.
3. **Inductive step, k + 1.** Suppose G and H are (k+1)-hypomorphic through σ, and |V| ≥ k + 3.
   - By step 2, each card G − v has at least k + 2 vertices.
   - Each pair of cards G − v and H − σv is k-hypomorphic.
   - So the induction hypothesis, applied to the cards, gives G − v ≅ H − σv for every v.
4. **Applying the hypothesis.** Step 3 says exactly that G and H are hypomorphic through σ. Since |V| ≥ k + 3 ≥ 3, the reconstruction conjecture gives G ≅ H.

The induction applies the conjecture at every level, to graphs of every size from k + 2 vertices up to |V|.

## Why the hypothesis is needed
- At k = 1 the Result is exactly the reconstruction conjecture. The `reverse` theorem in the Lean proof shows this, so the Result is equivalent to the open conjecture and cannot be proved without it.
- For k ≥ 2 the Result is strictly stronger than the conjecture on each fixed graph, because it starts from the weaker k-hypomorphism instead of equal decks.

```lean
/-- Iterated hypomorphism: level `0` is isomorphism, and level `k+1` asks for a vertex
bijection `σ` such that each card `G - v` is level-`k` hypomorphic to `H - σ v`. -/
def IterHypomorphic : (k : ℕ) → (V W : Type) → SimpleGraph V → SimpleGraph W → Prop
  | 0, _, _, G, H => Nonempty (G ≃g H)
  | k + 1, V, W, G, H => ∃ σ : V ≃ W, ∀ v : V,
      IterHypomorphic k ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- For every `k`, finite graphs on at least `k + 2` vertices are determined up to
isomorphism by their `k`-th iterated deck. -/
def Result : Prop :=
  ∀ (k : ℕ) (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    k + 2 ≤ Fintype.card V → IterHypomorphic k V W G H → Nonempty (G ≃g H)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English claim says what the Lean `Result` says: for every k, two graphs that are k-hypomorphic and have at least k+2 vertices on V are isomorphic. There is no size condition on W, but none is needed because σ is a bijection. The commentary about k ≥ 2 is framing and does not add to the formal claim.
- **From wild: no, because the Result is just the hypothesis restated.** At k = 1, `Result` is literally `Hypothesis` (the claim's own `reverse` theorem shows this). Going the other way, `Hypothesis` gives `Result` by an easy induction: apply the conjecture to each pair of cards, then once more at the top. The only extra work is counting the vertices of {v}ᶜ. So Result ⇔ Hypothesis, and the "new" statement is the same conjecture repeated k times. It does depend on the open conjecture, but only by applying it level by level. The proof adds no mathematical content. Under the rule that a restatement or special case counts as NO, it is not worth keeping.
- **The "strictly stronger for k ≥ 2" claim doesn't hold up.** It is stronger graph by graph, but as a universal statement it is equivalent to the conjecture. Its strength comes entirely from using the conjecture on smaller graphs, so nothing new is learned.
- **Novelty.** I ran one search for iterated hypomorphism / "deck of decks" and found no paper stating this exact iteration. It is folklore-level, though: anyone who knows the conjecture would see it immediately. The search returned only general reconstruction material: [Wikipedia](https://en.wikipedia.org/wiki/Reconstruction_conjecture), [arXiv:1606.02926](https://arxiv.org/abs/1606.02926v1), [arXiv:1611.04370](https://arxiv.org/pdf/1611.04370), [arXiv:math/0503316](https://arxiv.org/pdf/math/0503316), [arXiv:math/0511475](https://arxiv.org/pdf/math/0511475), [arXiv:math/0601118](https://arxiv.org/pdf/math/0601118).
