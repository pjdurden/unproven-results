# Graphs are determined by their iterated decks of every depth

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [061-graphs-are-determined-by-their-iterated-decks-of-every-depth-try2.lean](061-graphs-are-determined-by-their-iterated-decks-of-every-depth-try2.lean)

## Result
Fix n ≥ 0. A *depth-n deck tree* between finite graphs G and H means the following. For n = 0, G and H are isomorphic. For n+1, there is a bijection σ between the vertex sets such that, for every vertex v, the cards G - v and H - σ v have depth-n deck trees between them.

Result: any graph with at least n+2 vertices is determined up to isomorphism by its depth-n deck tree. This holds at every depth n at once. At depth n you may delete n vertices along every possible sequence. You only learn the isomorphism types of the graphs left at the bottom, arranged as a tree, and you never learn the cards at the higher levels up to isomorphism.

## How it follows from the hypothesis
1. Induct on n, generalizing over the vertex types and the graphs.
2. Depth 0: the deck tree is an isomorphism by definition.
3. Depth n+1, with |V| ≥ n+3: take the bijection σ. Each card G - v has |V| - 1 ≥ n+2 vertices. Computing this uses `Fintype.card_compl_set`.
4. By the induction hypothesis, the depth-n deck tree between G - v and H - σ v gives G - v ≅ H - σ v. This holds for every v, so G and H are hypomorphic through σ.
5. Since |V| ≥ 3, the reconstruction hypothesis turns this hypomorphism into G ≅ H.

At depth n the argument uses the conjecture n times, once per level and on graphs of every size from n+2 up to |V|.

## Why the hypothesis is needed
At depth 1 the Result is exactly the reconstruction conjecture for graphs with at least 3 vertices. So proving the Result without the hypothesis would settle the conjecture, which is open. The size bound n+2 is sharp: at depth n, a graph on n+1 vertices only exposes single-vertex graphs at the bottom of the tree. For example, at depth 1, K2 and its complement have the same deck. At depth n ≥ 2, the deeper information is weaker than knowing the cards up to isomorphism, so each level needs a fresh use of the conjecture to recover isomorphism.

```lean
/-- Iterated deck tree of depth `n`: depth `0` is isomorphism; depth `n+1` is a bijection
of vertices matching each card `G - v` with `H - σ v` by a depth-`n` deck tree. -/
def DeckTree : ℕ → (V W : Type) → SimpleGraph V → SimpleGraph W → Prop
  | 0, _, _, G, H => Nonempty (G ≃g H)
  | n + 1, V, W, G, H => ∃ σ : V ≃ W, ∀ v : V,
      DeckTree n ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- Every finite graph on at least `n + 2` vertices is determined up to isomorphism
by its depth-`n` iterated deck tree. -/
def Result : Prop :=
  ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    n + 2 ≤ Fintype.card V → DeckTree n V W G H → Nonempty (G ≃g H)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match:** The English core claim matches the Lean `Result`. Depth 0 is isomorphism. Depth n+1 is a bijection plus depth-n deck trees on the cards, and the bound is |V| ≥ n+2. The sharpness remark (graphs on n+1 vertices give the same deck tree, e.g. K_{n+1} versus the empty graph) is correct, but it is commentary and not part of `Result`. It is not formalized, so it shouldn't be counted as a proved claim.
- **From wild (why NO):** `Result` is logically equivalent to `Hypothesis`, so it adds nothing.
  - At n=1, `DeckTree 1 V W G H` unfolds exactly to `Hypomorphic G H` (inner level is `Nonempty (· ≃g ·)`), and the bound becomes |V| ≥ 3. So `Result` at n=1 *is* `Hypothesis`. The submission says this itself.
  - The converse is a plain induction that applies the hypothesis once per level, with no other mathematical input. That counts as a trivial use of the hypothesis.
  - So the "result" is the conjecture rewritten as a recursion. It holds exactly when the conjecture holds, and proves nothing new about reconstruction. The only content beyond the hypothesis is counting cardinalities (`Fintype.card_compl_set`).
  - It is also obvious folklore: if every graph can be reconstructed from its deck, you rebuild each card from its own deck, level by level.
  - It is not to be confused with Kelly's ℓ-reconstruction conjecture, which uses the unstructured multiset of (n−ℓ)-vertex induced subgraphs. That is a genuinely different and harder statement, and this one does not touch it.
- **Novelty:** One search ("reconstruction conjecture iterated deck vertex-deleted recursively reconstructible equivalent") found no paper stating this "deck tree" formulation. Related material covers standard decks, Yang's 2-connected reduction, Kelly's ℓ-decks, and McKay's computer check up to 13 vertices. Not finding it is expected, because the statement is too trivial to publish, not because it is new.
- **Verdict:** Don't keep it. It is a trivially equivalent restatement of the hypothesis.

Sources:
- [Reconstruction conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Reconstruction_conjecture)
- [MathWorld: Graph Reconstruction Conjecture](https://mathworld.wolfram.com/GraphReconstructionConjecture.html)
- [arXiv 2004.05527](https://arxiv.org/pdf/2004.05527)
- [arXiv 2601.00620](https://arxiv.org/abs/2601.00620v1)
- [arXiv 2508.19189](https://arxiv.org/abs/2508.19189v2)
- [The Reconstruction of Graphs, arXiv math/0503316](https://arxiv.org/pdf/math/0503316)
- [On the Reconstruction of Graph Invariants, arXiv 0905.1915](https://arxiv.org/pdf/0905.1915)
