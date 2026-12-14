# Graphs on at least 4 vertices are determined by their decks of decks

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [061-graphs-on-at-least-4-vertices-are-determined-by-their-decks-try2.lean](061-graphs-on-at-least-4-vertices-are-determined-by-their-decks-try2.lean)

## Result
Let G and H be finite simple graphs, with G having at least 4 vertices. Suppose some bijection σ between their vertex sets makes each card G − v hypomorphic (not necessarily isomorphic) to the card H − σv. In other words, each card's own deck of 2-vertex-deleted subgraphs matches the deck of the corresponding card. Then G and H are isomorphic.

This hypothesis is much weaker than having equal decks. For each v it only records which (n−2)-vertex graphs appear inside G − v. It does not say how they fit together into G − v. The bijections that match these second-level decks can also differ from card to card. Unlike the rejected result, nothing ties them to one global labelling.

## How it follows from the hypothesis
1. Fix v. The card G − v has |V| − 1 ≥ 3 vertices. This holds because the map w ↦ (none if w = v, else some w) from V into Option({v}ᶜ) is injective, so |V| ≤ |{v}ᶜ| + 1.
2. By assumption, G − v and H − σv are hypomorphic. Applying the reconstruction hypothesis to these two cards, which have at least 3 vertices, gives G − v ≅ H − σv.
3. So σ is a hypomorphism between G and H. Since |V| ≥ 4 ≥ 3, the reconstruction hypothesis applies again and gives G ≅ H.

## Why the hypothesis is needed
The statement uses reconstruction twice: once to rebuild every card from its own deck, and once more to rebuild the graph from the rebuilt cards. Conversely, isomorphic cards are hypomorphic. So for graphs on at least 4 vertices, Result gives the reconstruction conjecture back. Proving Result without the hypothesis would therefore settle the conjecture on graphs with at least 4 vertices, and that is still open.

```lean
/-- A graph on at least 4 vertices is determined by its "deck of decks": if a bijection
`σ` matches each card `G - v` with a card `H - σ v` having the same deck (the two cards
are hypomorphic, using bijections that may vary from card to card), then `G ≅ H`. -/
def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    4 ≤ Fintype.card V →
    (∃ σ : V ≃ W, ∀ v : V,
      Hypomorphic (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))) →
    Nonempty (G ≃g H)
```

## Check report (separate AI call)
MATCH: YES

FROM_WILD: NO

NOVELTY: KNOWN

NOTES:
- **Match.** The English statement fits the Lean `Result` exactly: at least 4 vertices, a bijection σ with each card G − v hypomorphic to H − σv, the hypomorphisms free to vary from card to card, and the conclusion G ≅ H. One small overreach in the prose: calling the assumption "much weaker than having equal decks" can't be justified. Equal decks imply it, but if the conjecture is true the two conditions are equivalent, so strict weakness is itself open. This is commentary about the hypothesis, not part of the claim, so it doesn't change the answer.
- **Not from the wild part.** The proof is the hypothesis applied twice. The first application turns each hypomorphic card pair into an isomorphic pair, which makes σ a hypomorphism; the second gives G ≅ H. The write-up admits the converse too: isomorphic cards are hypomorphic, so `Result` gives back the reconstruction conjecture for graphs with at least 4 vertices. `Result` is therefore just a restatement of the hypothesis (restricted to n ≥ 4), stretched across two levels of decks. The hypothesis is used as a black box on specific inputs, with no structural content, and nothing new about graphs comes out of it. That fails the criterion.
- **Novelty.** I searched for "reconstruction conjecture 'deck of decks' hypomorphic cards". No source states this exact statement. The nearest work I found is the "dadeck" paper (arXiv 2305.14401), which studies decks built from pairs of cards. That isn't the same thing. Still, the claim is an immediate consequence of the conjecture's definition, essentially folklore (anyone working on reconstruction would see it at once), and it adds nothing beyond the conjecture itself. I'm rating it KNOWN as a trivial consequence, not because I found it stated in print. Verdict: don't keep it.

Sources:
- [Reconstruction conjecture – Wikipedia](https://en.wikipedia.org/wiki/Reconstruction_conjecture)
- [arXiv 2305.14401 (dadecks)](https://arxiv.org/pdf/2305.14401)
- [MathWorld – Hypomorphic Graphs](https://mathworld.wolfram.com/HypomorphicGraphs.html)
- [Bartha–Shuva, Studia UBB 2014](https://cs.ubbcluj.ro/journal/studia-mathematica/archive/2014-4/04-bartha-shuva-final.pdf)
