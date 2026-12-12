# Graphs on at least 4 vertices are determined by the decks of their cards

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [061-graphs-on-at-least-4-vertices-are-determined-by-the-decks-of-try1.lean](061-graphs-on-at-least-4-vertices-are-determined-by-the-decks-of-try1.lean)

## Result
Call two graphs G and H *deck-hypomorphic* if there is a bijection σ between their vertex sets such that, for every vertex v, the card G − v and the card H − σ(v) are hypomorphic. That means the two cards have the same deck. They need not be isomorphic. The result says that if G has at least 4 vertices and G, H are deck-hypomorphic, then G ≅ H.

So you can throw away every card and keep only that card's own deck (a multiset of graphs on n − 2 vertices), and the graph is still determined. This needs one bijection on the vertices of G. The bijections inside each card can differ from card to card, and nobody requires them to fit together.

## How it follows from the hypothesis
1. Take the bijection σ from the deck-hypomorphism. For each vertex v, G − v and H − σ(v) are hypomorphic.
2. Counting lemma: |V| ≤ |V ∖ {v}| + 1. The proof is the injection V → Option(V ∖ {v}) that sends v to `none` and every other x to `some x`. So each card has at least 3 vertices.
3. Apply the hypothesis to each pair of cards (G − v, H − σ(v)). Each card has at least 3 vertices and the pair is hypomorphic, so G − v ≅ H − σ(v).
4. So σ is an ordinary hypomorphism between G and H.
5. G has at least 4 vertices, so certainly at least 3. Applying the hypothesis again gives G ≅ H.

The hypothesis is used twice: once on every card and once on the whole graph.

## Why the hypothesis is needed
Hypomorphic graphs are always deck-hypomorphic, because isomorphic cards have equal decks. So for graphs on at least 4 vertices, Result contains the reconstruction conjecture itself. Proving Result without the hypothesis would settle the conjecture for every n ≥ 4. Only the case n = 3 is left out, and that case is elementary. Result even asks for less information than the conjecture does, because it only uses the decks of the cards and not their isomorphism types. The only way to turn "same deck" back into "same card" is to apply the hypothesis to the cards, as in step 3.

```lean
/-- `G` and `H` are deck-hypomorphic: some vertex bijection `σ` makes each card `G - v`
hypomorphic (same deck) to the card `H - σ v`, without requiring the cards to be isomorphic. -/
def DeckHypomorphic {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ σ : V ≃ W, ∀ v : V,
    Hypomorphic (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- A finite simple graph on at least 4 vertices is determined up to isomorphism by the
decks of its cards. -/
def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    4 ≤ Fintype.card V → DeckHypomorphic G H → Nonempty (G ≃g H)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Match.** The English text says what Result says: a single vertex bijection σ, the deck of each card G−v equal to the deck of H−σ(v), n ≥ 4, and the conclusion G ≅ H. Nothing extra is claimed.

**From the wild part (NO).** Result is basically the hypothesis restated.
- Each direction is a quick step:
  - The hypothesis gives Result. You apply it once to each card, then once to the whole graph. That is direct instantiation with no extra idea.
  - Result gives the hypothesis for n ≥ 4, because hypomorphic graphs are always deck-hypomorphic.
  - The case n = 3 is trivial. The deck gives the edge count, since each edge appears in exactly n−2 = 1 card, and a graph on 3 vertices is fixed by its edge count up to isomorphism.
- So Result and the reconstruction conjecture are equivalent through trivial reductions. Nothing new happens in between.
- The "stronger-looking" form, where only each card's deck is known and the card isomorphisms are not tied together, adds nothing. Under the hypothesis, "same deck" and "same card" are the same condition for graphs on at least 3 vertices, so the weakening is cosmetic.
- This fits the rule to answer NO when the result is a restatement or uses the hypothesis only in an instantiated way. The write-up's own "Why the hypothesis is needed" section says Result contains the conjecture itself. That supports NO; it doesn't show a new consequence.

**Novelty.** I ran one web search and found no "deck of decks" formulation stated as a separate result. The closest hit was a paper on decks of digraphs, arXiv 2305.14401. The statement is a folklore-level corollary of applying the conjecture twice, so the lack of a written source doesn't mean it has value. Not worth keeping.

Sources:
- [Reconstruction conjecture – Wikipedia](https://en.wikipedia.org/wiki/Reconstruction_conjecture)
- [arXiv 2305.14401](https://arxiv.org/pdf/2305.14401)
- [MathWorld: Graph Deck](https://mathworld.wolfram.com/GraphDeck.html)
- [Bartha–Shuva, decks with no repeated cards](https://cs.ubbcluj.ro/journal/studia-mathematica/archive/2014-4/04-bartha-shuva-final.pdf)
