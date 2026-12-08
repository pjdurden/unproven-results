# Iterated decks of decks determine graphs

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [061-iterated-decks-of-decks-determine-graphs-try1.lean](061-iterated-decks-of-decks-determine-graphs-try1.lean)

## Result

For k ≥ 0, define when two graphs are **k-fold hypomorphic**:
- 0-fold hypomorphic means isomorphic.
- (k+1)-fold hypomorphic means there is a bijection σ between the vertex sets such that, for every vertex v, the vertex-deleted subgraphs G - v and H - σ(v) are k-fold hypomorphic.

**Result.** Let n be the number of vertices of G. If G and H are k-fold hypomorphic and n ≥ k + 2, then G ≅ H.

At the top level this needs only a matching of the one-vertex-deleted subgraphs. Below that, each matched pair has to agree only on its own deleted subgraphs, and so on down k levels. Only at the bottom level are actual isomorphisms required. The bottom graphs can have as few as 2 vertices. So in the extreme case k = n - 2, a graph would be fixed by a coherent tree of matchings whose leaves are only its 2-vertex induced subgraphs (non-edges and single edges).

## How it follows from the hypothesis

1. The proof is by induction on k. It works for all vertex types and graphs at once.
2. **Base case k = 0.** Being 0-fold hypomorphic already means being isomorphic.
3. **Step k + 1.** Take the bijection σ from the definition. For each vertex v, G - v and H - σ(v) are k-fold hypomorphic.
4. **Vertex count.** G - v has n - 1 vertices. We compute this as `card {v}ᶜ = card V - card {v}`, with `card {v} = 1`. Since n ≥ k + 3, we get n - 1 ≥ k + 2.
5. **Induction hypothesis.** By steps 3 and 4, G - v ≅ H - σ(v) for every v. So the same σ shows that G and H are hypomorphic in the sense of the frozen definition.
6. **Apply the hypothesis.** Since n ≥ k + 3 ≥ 3, the Hypothesis (reconstruction) gives G ≅ H.

The reconstruction conjecture is applied once at every level of the induction, on smaller and smaller graphs.

## Why the hypothesis is needed

- **k = 1** is exactly reconstruction for graphs on at least 3 vertices, so the Result contains the full open conjecture. Any proof of the Result would also prove the Reconstruction Conjecture.
- **k ≥ 2:** the assumption is strictly weaker than having equal decks. The cards only need to be hypomorphic, not isomorphic. Without reconstruction, there is no way to turn these weaker matchings into isomorphisms.
- **Why the bound n ≥ k + 2 is right:** every intermediate application of the hypothesis is on a graph with at least 3 vertices. The bound cannot be lowered. The 2-vertex graphs K2 and its complement are 1-fold hypomorphic (both decks are two single vertices) but not isomorphic.

```lean
/-- `IterHypo k G H`: `G` and `H` are `k`-fold hypomorphic. At level 0 this means
isomorphic; at level `k+1` some bijection `σ` makes every `G - v` `k`-fold hypomorphic
to `H - σ v`. -/
def IterHypo : ℕ → (V W : Type) → SimpleGraph V → SimpleGraph W → Prop
  | 0, _, _, G, H => Nonempty (G ≃g H)
  | k + 1, V, W, G, H => ∃ σ : V ≃ W, ∀ v : V,
      IterHypo k (↥({v}ᶜ : Set V)) (↥({σ v}ᶜ : Set W))
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- A finite graph on at least `k + 2` vertices is determined up to isomorphism by any
`k`-fold iterated deck structure. -/
def Result : Prop :=
  ∀ (k : ℕ) (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    k + 2 ≤ Fintype.card V → IterHypo k V W G H → Nonempty (G ≃g H)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH:** The English matches the Lean exactly. "k-fold hypomorphic" is the same as `IterHypo`, and the bound n ≥ k+2 is the same. The side claims also hold:
  - At k=1 the Result is literally the Hypothesis.
  - The bound can't be lowered. Every pair of graphs on k+1 vertices is k-fold hypomorphic: after k−1 deletions you reach 2-vertex graphs, and any two of those are 1-fold hypomorphic. So K_{k+1} and its complement are a counterexample at n = k+1.
  - For k ≥ 2 the assumption is weaker than having equal decks.
- **FROM_WILD:** NO. The Result is just the conjecture restated, made to look more general.
  - Result ⇒ Hypothesis by setting k=1.
  - Hypothesis ⇒ Result by the trivial induction described: apply the conjecture once per level.
  - So Result ⇔ Hypothesis, and the step from one to the other is routine bookkeeping. It does depend on the open part, but only because it *is* the open part. That is the "restatement" case the rules say to score NO. The extra generality adds nothing mathematically: "k-fold hypomorphism is the same as isomorphism for n ≥ k+2" follows directly from the conjecture.
- **NOVELTY:**
  - I searched "reconstruction conjecture iterated deck hypomorphic decks of decks equivalent formulation". I found no source that states this iterated-hypomorphism version explicitly. The hits were the standard definitions plus Mehendale's and the algebraic reformulations, none of which is this one.
  - Anyone in the field would see it as folklore: an immediate corollary of, and equivalent to, the conjecture.
  - Verdict: not worth keeping as a result. It's an equivalent reformulation, not a consequence.

Sources:
- [Reconstruction conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Reconstruction_conjecture)
- [The Reconstruction of Graphs (arXiv math/0503316)](https://arxiv.org/pdf/math/0503316)
- [An algebraic formulation of the graph reconstruction conjecture (arXiv 1301.4121)](https://arxiv.org/pdf/1301.4121)
- [Bartha–Shuva, Studia Math.](https://cs.ubbcluj.ro/journal/studia-mathematica/archive/2014-4/04-bartha-shuva-final.pdf)
- [MathWorld: Reconstructible Graph](https://mathworld.wolfram.com/ReconstructibleGraph.html)
