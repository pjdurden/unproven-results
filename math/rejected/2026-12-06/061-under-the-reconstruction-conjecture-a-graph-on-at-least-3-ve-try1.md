# Under the reconstruction conjecture, a graph on at least 3 vertices whose deck is closed under complementation is self-complementary

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [061-under-the-reconstruction-conjecture-a-graph-on-at-least-3-ve-try1.lean](061-under-the-reconstruction-conjecture-a-graph-on-at-least-3-ve-try1.lean)

## Result
Let G be a finite simple graph with at least 3 vertices. Say G's deck is self-complementary if some permutation σ of its vertices makes each card G - v isomorphic to the complement of the card G - σ(v). Then G is isomorphic to its own complement Gᶜ.

Self-complementarity is a global property, and it can fail even when it holds locally on every card. The result says that, under the conjecture, passing this local condition through the deck is enough.

## How it follows from the hypothesis
1. For any vertex set s, the complement of the induced subgraph G[s] is the same graph as the induced subgraph of the complement Gᶜ[s]. In Lean the identity map is an isomorphism `(G.induce s)ᶜ ≃g Gᶜ.induce s`. Both sides relate two vertices a and b exactly when a ≠ b and they are not adjacent in G (lemma `inducedComplIso`).
2. Take the permutation σ from the self-complementary-deck condition. For each v, chain the given isomorphism G - v ≅ (G - σ v)ᶜ with step 1 applied to s = {σ v}ᶜ. This gives G - v ≅ Gᶜ - σ v.
3. So σ shows that G and Gᶜ are hypomorphic.
4. G has at least 3 vertices, so the Hypothesis with H = Gᶜ gives G ≅ Gᶜ.

## Why the hypothesis is needed
The assumption only controls the cards: every one-vertex-deleted subgraph matches the complement of another. Getting a global isomorphism G ≅ Gᶜ from it means rebuilding G from local data, which is exactly what reconstruction provides. No unconditional argument is known to turn complement-matching decks into a complementing isomorphism of the whole graph. The cards can be matched in many ways that do not line up into one global isomorphism, and the step from local to global is the reconstruction problem itself, here for the pair (G, Gᶜ).

```lean
/-- The deck of `G` is self-complementary: some permutation `σ` of the vertices makes
each card `G - v` isomorphic to the complement of the card `G - σ v`. -/
def DeckSelfComplementary {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ σ : V ≃ V, ∀ v : V,
    Nonempty (G.induce ({v}ᶜ : Set V) ≃g (G.induce ({σ v}ᶜ : Set V))ᶜ)

/-- Every finite graph on at least 3 vertices with a self-complementary deck is
self-complementary. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    DeckSelfComplementary G →
    Nonempty (G ≃g Gᶜ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English matches the Lean Result exactly. "Deck closed under complementation" is defined through a permutation σ with G − v ≅ (G − σv)ᶜ, and the conclusion is G ≅ Gᶜ. It claims nothing more.
- **Not from the wild part:** The Result is the Hypothesis applied to the single case H = Gᶜ. The only other ingredient is a definitional fact: the complement of an induced subgraph is the induced subgraph of the complement, so (G[s])ᶜ = Gᶜ[s]. Once you have that, "the deck is self-complementary" just says G and Gᶜ are hypomorphic, and the conjecture is applied directly. Nothing about this case requires reconstruction in any special way. It is a special case and a near-restatement of the conjecture.
- **Known:** The underlying observation, that G − v and Gᶜ − v are complements of each other so the decks of G and Gᶜ are mutually complementary, is folklore. It is the same fact behind the standard result that G is reconstructible if and only if Gᶜ is, which [arXiv 2601.00620](https://arxiv.org/html/2601.00620v1) cites. Self-complementary graphs and their decks have also been studied directly. For example, [arXiv 1012.5995](https://ar5iv.arxiv.org/html/1012.5995) checks by computer that self-complementary graphs up to 17 vertices are determined by their decks. So "reconstruction implies that a graph whose deck matches its complement's deck is self-complementary" is an immediate corollary that anyone in the field would see. Background: [Wikipedia: Reconstruction conjecture](https://en.wikipedia.org/wiki/Reconstruction_conjecture).
- **Verdict:** Not worth keeping. It is a trivial instantiation of the hypothesis, wrapped in a renamed condition.
