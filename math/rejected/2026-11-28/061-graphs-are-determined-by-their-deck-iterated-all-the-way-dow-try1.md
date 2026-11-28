# Graphs are determined by their deck iterated all the way down to two-vertex cards

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [061-graphs-are-determined-by-their-deck-iterated-all-the-way-dow-try1.lean](061-graphs-are-determined-by-their-deck-iterated-all-the-way-dow-try1.lean)

## Result
Call two graphs `G` on `V` and `H` on `W` *0-hypomorphic* when they are isomorphic. Call them *(k+1)-hypomorphic* when some bijection `σ : V ≃ W` makes the card `G - v` k-hypomorphic to the card `H - σ v` for every vertex `v`.

Result: for every finite simple graph `G` on `n ≥ 2` vertices, if `G` is `(n-2)`-hypomorphic to `H`, then `G` and `H` are isomorphic.

This hypothesis is weak. It never compares cards up to isomorphism. It only says that the cards' decks match, and that their cards' decks match, and so on. It stops only at cards with two vertices. So a recursive deck that bottoms out in graphs on two vertices still pins down the original graph.

## How it follows from the hypothesis
1. Counting lemma (`card_cards`): removing one vertex leaves `|V| - 1` vertices. The proof builds the bijection `Option ({v}ᶜ) ≃ V`.
2. Key lemma (`iter_iso`), proved by induction on `k`: if `k + 2 ≤ |V|` and `G` is k-hypomorphic to `H`, then `G ≅ H`.
   - Case `k = 0`: this is the definition.
   - Case `k + 1`: unpack `σ`. Each card `G - v` has `|V| - 1 ≥ k + 2` vertices (step 1) and is k-hypomorphic to `H - σ v`. So the induction hypothesis makes them isomorphic. That makes `G` and `H` hypomorphic in the original sense, and `|V| ≥ 3`. The reconstruction hypothesis then gives `G ≅ H`.
3. `main`: apply step 2 with `k = n - 2`.
4. Converse (`reverse`): an isomorphism `G ≅ H` restricts to isomorphisms `G - v ≅ H - φ v` (`cardIso`). By induction this gives k-hypomorphism for every `k` (`isoIter`). Now take hypomorphic graphs on `n ≥ 3` vertices. Their matching cards are isomorphic, hence `(n-3)`-hypomorphic. So the graphs are `(n-2)`-hypomorphic, and the Result makes them isomorphic. This proves the Hypothesis.

## Why the hypothesis is needed
The converse in step 4 shows that the Result implies the reconstruction conjecture. So the Result is equivalent to the conjecture, which is open. A proof of the Result that did not use the Hypothesis would settle the conjecture. The forward direction uses the Hypothesis once at each level of the recursion, for every card size from 3 up to `n`.

```lean
/-- Iterated hypomorphism: level 0 is isomorphism; level k+1 asks for a bijection of
vertices under which corresponding one-vertex-deleted subgraphs are level-k hypomorphic. -/
def IterHypo : ℕ → (V W : Type) → SimpleGraph V → SimpleGraph W → Prop
  | 0, _, _, G, H => Nonempty (G ≃g H)
  | k + 1, V, W, G, H => ∃ σ : V ≃ W, ∀ v : V,
      IterHypo k ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- A finite graph on n ≥ 2 vertices is determined up to isomorphism by its deck
iterated n - 2 times (down to two-vertex cards). -/
def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    2 ≤ Fintype.card V → IterHypo (Fintype.card V - 2) V W G H → Nonempty (G ≃g H)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English statement ("G on n ≥ 2 vertices, (n−2)-hypomorphic to H ⇒ G ≅ H") is exactly what `Result` says, including the base case where level 0 means isomorphism. There is one wording slip: "it never compares cards up to isomorphism" is not quite right, because the recursion does compare the two-vertex cards up to isomorphism at the bottom. That slip does not change the claim.
- **FROM_WILD.** The Result is a restatement of the conjecture, not a consequence of it. The proof's own step 4 shows that Result ⇔ Hypothesis, and both directions are short inductions. Isomorphism implies k-hypomorphism for every k. Going the other way, you apply the conjecture once at each card size from 3 up to n. So "(n−2)-hypomorphic ⇒ isomorphic" is the conjecture re-encoded so that each level's hypothesis is weakened by the conjecture itself. Nothing beyond the conjecture is gained. The hypothesis is used heavily, but only to rebuild itself. This is the "restatement / equivalent reformulation" case, so the answer is NO.
- **Worth keeping?** No. It proves nothing new under the hypothesis, and it is not an independent statement whose truth rests on the conjecture. If anything it is a lemma that the conjecture is stable under iteration, and that fact is a routine exercise.
- **NOVELTY.** I searched once ("reconstruction conjecture iterated deck 'deck of the deck' equivalent hypomorphic recursively"). It found no explicit statement of this iterated-deck equivalence, only the standard definitions and variants such as ℓ-reconstructibility and edge reconstruction. The result looks like folklore rather than something novel, but because I found no source the answer is NOT FOUND.

Sources:
- [Reconstruction conjecture – Wikipedia](https://en.wikipedia.org/wiki/Reconstruction_conjecture)
- [arXiv 2305.14401](https://arxiv.org/pdf/2305.14401)
- [arXiv 2004.05527](https://arxiv.org/pdf/2004.05527)
- [The Reconstruction of Graphs, arXiv math/0503316](https://arxiv.org/pdf/math/0503316)
