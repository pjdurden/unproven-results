# Graphs on n vertices are determined by their iterated decks down to any depth k ≤ n − 2

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [061-graphs-on-n-vertices-are-determined-by-their-iterated-decks-try2.lean](061-graphs-on-n-vertices-are-determined-by-their-iterated-decks-try2.lean)

## Result

An **iterated hypomorphism of depth k** between graphs G and H is defined by recursion on k:
- At depth 0 it means G ≅ H.
- At depth k+1 it means there is a bijection σ : V(G) → V(H) such that, for every vertex v, the cards G − v and H − σ(v) are iterated-hypomorphic of depth k.

Each level may use a different bijection, and the bijections in different branches are chosen independently.

**Result.** For every k, if G has at least k + 2 vertices and G and H are iterated-hypomorphic of depth k, then G ≅ H.

The extreme case k = n − 2 is the striking one. Every vertex gets deleted in every nested way until only two vertices remain, and only the adjacency bit of each surviving pair is compared. That data is matched by a tree of unrelated bijections, yet it still determines G up to isomorphism.

## How it follows from the hypothesis

The proof is by induction on k, for all vertex types and all graphs at once.

1. **k = 0.** The hypothesis of the Result is already G ≅ H.
2. **Step k → k+1.** Suppose G has at least k + 3 vertices. Unfold the definition to get σ and, for every v, a depth-k iterated hypomorphism between G − v and H − σ(v).
3. **Counting.** For each v, the card G − v has a finite vertex type. Its cardinality is |V| − 1, so it is at least k + 2.
4. **Induction hypothesis.** Applied to each card, it gives G − v ≅ H − σ(v) for every v. So G and H are hypomorphic via σ.
5. **Applying the conjecture.** Since |V| ≥ k + 3 ≥ 3, the reconstruction hypothesis gives G ≅ H.

The proof uses the reconstruction hypothesis once at every level of the deletion tree, on graphs of every size from k + 3 down to 3.

## Why the hypothesis is needed

- **It cannot be avoided.** The case k = 1 of the Result is exactly the reconstruction conjecture (see `reverse`), so the Result cannot be proved without it.
- **The deeper cases are weaker premises.** For k ≥ 2, depth-k iterated hypomorphism is a weaker assumption than equal decks: the cards only need matching iterated decks, not to be isomorphic. Turning "the cards' own decks match" into "the cards are isomorphic" is reconstruction for (n − 1)-vertex graphs. The same is needed again at every smaller size down to 3.
- **No unconditional proof is known.** No known argument shows that the nested deletion tree determines the graph without this chain of reconstruction steps.

```lean
/-- Iterated hypomorphism of depth `k`. Depth `0` is isomorphism; depth `k+1` asks for a
bijection `σ` such that every card `G - v` is iterated-hypomorphic of depth `k` to the card
`H - σ v`. -/
def IterHyp : ℕ → (V W : Type) → SimpleGraph V → SimpleGraph W → Prop
  | 0, _, _, G, H => Nonempty (G ≃g H)
  | k + 1, V, W, G, H => ∃ σ : V ≃ W, ∀ v : V,
      IterHyp k _ _ (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- A graph with at least `k + 2` vertices is determined up to isomorphism by its iterated
deck of depth `k`. -/
def Result : Prop :=
  ∀ (k : ℕ) (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    k + 2 ≤ Fintype.card V → IterHyp k V W G H → Nonempty (G ≃g H)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English statement fits the Lean `Result` exactly. `IterHyp` is defined by recursion, depth 0 means isomorphism, and the premise is k + 2 ≤ |V|. The extra commentary claims nothing beyond `Result`. Its main claim, that k = 1 is exactly the reconstruction conjecture, is correct: with k = 1, `IterHyp 1` is `Hypomorphic`.
- **FROM_WILD:** NO, because `Result` is just the hypothesis restated in a slightly longer form.
  - `Result` implies `Hypothesis`: set k = 1.
  - `Hypothesis` implies `Result`: a routine induction on k. Each step applies the conjecture once to each card.
  - So `Result` is logically equivalent to the reconstruction conjecture. It adds no information about graphs. Every application of the hypothesis is the hypothesis itself, used inside a trivial induction.
  - The "striking" k = n − 2 case is only striking if read as an unconditional claim. Conditional on the conjecture, it is the conjecture applied n − 2 times down the deletion tree.
  - The rubric says to answer NO for a restatement or special case. This is a restatement wrapped in an induction.
- **NOVELTY:** One search ("iterated deck reconstruction conjecture 'deck of the deck' equivalent hypomorphism") found no paper defining this exact "iterated hypomorphism" notion. The underlying idea is folklore, though. The standard literature already says reconstruction is equivalent to "hypomorphic ⇔ isomorphic," and nested and (n−k)-deck reconstruction are well studied. The induction that turns the conjecture into this statement is a textbook exercise, so I count it as KNOWN in substance.
- **Side remark:** Because reconstruction has been checked by computer for graphs with up to 13 vertices, `Result` already holds unconditionally for those graphs (for all k with k + 2 ≤ n ≤ 13). That again suggests the wild hypothesis isn't adding anything specific here.
- **Verdict:** Not worth keeping. It is equivalent to the hypothesis, proved by a trivial induction.

Sources:
- [Reconstruction conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Reconstruction_conjecture)
- [arXiv 2305.14401 – reconstruction from (n−r)-decks](https://arxiv.org/pdf/2305.14401)
- [Reconstruction of small graphs and digraphs (arXiv 2102.01942)](https://arxiv.org/pdf/2102.01942)
- [The Reconstruction of Graphs (arXiv math/0503316)](https://arxiv.org/pdf/math/0503316)
- [Bartha & Shuva, card-minimal graphs](https://cs.ubbcluj.ro/journal/studia-mathematica/archive/2014-4/04-bartha-shuva-final.pdf)
