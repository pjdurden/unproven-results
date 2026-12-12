# The sunflower conjecture implies an alphabet-free "SET game" theorem

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [059-the-sunflower-conjecture-implies-an-alphabet-free-set-game-t-try2.lean](059-the-sunflower-conjecture-implies-an-alphabet-free-set-game-t-try2.lean)

## Result

Call a card a sequence of k attribute values, each value a natural number. A collection of cards is a **SET** if, in each attribute, the cards either all have the same value or all have pairwise different values.

Result: for every r there is a constant D such that, for every k, any collection of more than D^k distinct cards with k attributes contains r cards that form a SET. The bound depends on r and k only. It does not depend on how many values an attribute can take.

For r = 3 and 3 values per attribute, this is the cap set problem (the card game SET). Bounds there use the polynomial method and only work because the alphabet is a fixed finite field. The Result removes the alphabet restriction completely, and it holds for every r.

## How it follows from the hypothesis

1. **Encoding.** Send a card f : Fin k → ℕ to the set enc f = { pair(i, f i) : i < k } ⊆ ℕ, where `pair` is Cantor's pairing function.
2. **Every encoded set has exactly k elements.** The map i ↦ pair(i, f i) is injective, because the first coordinate can be recovered with `unpair`.
3. **Membership test.** pair(i, v) ∈ enc f holds exactly when f i = v.
4. **The encoding is injective.** From step 3, enc f = enc g gives f = g.
5. **Applying the hypothesis.** Take more than D^k cards, with D = C(r). Their images are more than C(r)^k distinct k-element sets. The hypothesis gives r of these sets that form a sunflower with kernel Y.
6. **Pulling back.** Let T be the set of cards whose image lies in that sunflower. By injectivity, T has exactly r cards.
7. **T is a SET.** Fix an attribute i. Suppose two different cards f, g in T agree at i. Then pair(i, f i) lies in enc f ∩ enc g = Y. For any other card h in T, Y = enc h ∩ enc f, so pair(i, f i) ∈ enc h, and step 3 gives h i = f i. So either every pair of different cards disagrees at i, or all cards in T agree at i.

## Why the hypothesis is needed

The Result is the k-partite form of the sunflower problem: the k positions act as k disjoint colour classes. Proving it outright would also prove the Erdős–Rado conjecture, up to replacing D by about e·D. Here is the standard reduction. Take any family of k-sets. Colour the ground set with k colours at random. On average, at least a k!/k^k ≥ e^(-k) fraction of the sets get one element of each colour. Read each such set as a card (attribute = colour, value = element of that colour). In this setting a SET is exactly a sunflower.

So the Result is as hard as the open conjecture for every r ≥ 3. The previous result had become known mathematics (via Erdős–Szemerédi and the recent preprint the reviewer cited), but this one does not follow from that work. The Erdős–Szemerédi bound concerns subsets of a fixed n-element set. Here the alphabet is unbounded, and it is exactly the unbounded alphabet that cap set methods cannot handle. All the strength of the conclusion comes from the hypothesis: one encoding step turns any sunflower into a SET.

```lean
/-- Cards are functions `Fin k → ℕ` (k attributes, unboundedly many values).
A collection forms a generalized SET if in every attribute the cards are
either all equal or pairwise distinct. -/
def IsSetLine {k : ℕ} (S : Finset (Fin k → ℕ)) : Prop :=
  ∀ i : Fin k, (∀ f ∈ S, ∀ g ∈ S, f i = g i) ∨ (∀ f ∈ S, ∀ g ∈ S, f ≠ g → f i ≠ g i)

/-- Alphabet-free SET theorem: for each `r` there is `D` such that any collection
of more than `D ^ k` distinct cards with `k` attributes contains `r` cards
forming a generalized SET. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, ∀ k : ℕ, ∀ F : Finset (Fin k → ℕ), D ^ k < F.card →
    ∃ S : Finset (Fin k → ℕ), S ⊆ F ∧ S.card = r ∧ IsSetLine S
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement fits the Lean `Result`: cards are `Fin k → ℕ`, a SET means each coordinate is either constant or pairwise distinct, D depends only on r, and the alphabet is unbounded. The edge cases are harmless. For r ≤ 2 the claim is trivial, and for k = 0 there is at most one card, so the condition `D^0 < card` can never hold. The English commentary adds two side claims: that the Result is equivalent to Erdős–Rado up to a factor of about e^k, and that the cap-set methods need a fixed finite field. Both are correct and do not overstate `Result`.
- **From wild: the Result is just a restated special case of the hypothesis.** The encoding f ↦ {pair(i, f i)} turns k-attribute cards into k-partite k-uniform families. These are families of k-sets with one element from each of k fixed disjoint classes. A sunflower in such a family is exactly a "SET". So `Result` is the sunflower conjecture restricted to k-partite families. The submission's own "Why the hypothesis is needed" section shows the reverse direction too: random colouring keeps at least a k!/k^k ≥ e^(-k) fraction of the sets. So `Result` is the hypothesis in different notation, with D ≈ e·C. Nothing beyond the hypothesis is proved. The Lean proof is the standard injection from the partite version into the general version. The rubric says to answer NO for "a restatement or special case", and this is both. The SET-game / cap-set framing is cosmetic. The cap-set problem (r = 3 over a 3-letter alphabet, with "all distinct" meaning a line in F_3^n) is not what makes the unbounded-alphabet version interesting. What makes it interesting is that it equals Erdős–Rado.
- **Novelty.** The coordinate form is already in the literature, both as a definition and as an equivalence. Alon–Shpilka–Umans define sunflowers of vectors in Z_D^n as "in each coordinate, either all equal or pairwise distinct". They also use the Erdős–Kleitman k-partite reduction (keeping a k!/k^k fraction) to link this form to the classical conjecture. Alweiss–Lovett–Wu–Zhang show that the multicolour/partite-type variants match the original sunflower problem up to exponential factors. So "the sunflower conjecture ⇔ its k-partite / sequence form" is folklore. Search used: "sunflower conjecture equivalent k-partite version sequences coordinates all equal or pairwise distinct".
- **Verdict.** Not worth keeping. It is a known equivalent reformulation of the hypothesis, and the rubric's "restatement or special case" clause rules it out.

Sources:
- [Alon–Shpilka–Umans, On sunflowers and matrix multiplication (arXiv 1804.10050)](https://www.arxiv.org/pdf/1804.10050)
- [Alweiss–Lovett–Wu–Zhang, Improved bounds for the sunflower lemma (arXiv 2003.11202)](https://arxiv.org/abs/2003.11202)
- [Set System Blowups (arXiv 2003.11202v4 html)](https://arxiv.org/html/2003.11202v4)
- [Sunflower (mathematics), Wikipedia](https://Www.Wikipedia.org/wiki/Delta_lemma)
- [Sunflowers and Ramsey problems for restricted intersections (arXiv 2504.15264)](https://arxiv.org/pdf/2504.15264)
