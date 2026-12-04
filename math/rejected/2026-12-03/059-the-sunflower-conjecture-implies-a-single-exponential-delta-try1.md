# The sunflower conjecture implies a single-exponential Delta-system bound for words

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [059-the-sunflower-conjecture-implies-a-single-exponential-delta-try1.lean](059-the-sunflower-conjecture-implies-a-single-exponential-delta-try1.lean)

## Result

For every r there is a constant C with the following property. Take any k and any collection W of more than C^k distinct words of length k over the alphabet ℕ. Then W contains r distinct words that, at each position i, either all have the same letter or all have pairwise different letters. In other words, every position is either fully agreeing or fully disagreeing across the r words. This is the sunflower (Delta-system) property for words.

The Erdős–Rado greedy argument gives this property only for collections of size about (r-1)^k · k!. A bound of C^k for words is also an open problem. It is equivalent to the sunflower conjecture up to the value of C, because a random k-colouring turns a k-uniform family into a k-partite family while keeping about an e^{-k} fraction of the sets.

## How it follows from the hypothesis

1. Encode a word u : Fin k → ℕ as its graph, the set wordGraph u = { pair(i, u i) : i < k } ⊆ ℕ. Here `Nat.pair` is Cantor's pairing.
2. `mem_wordGraph`: pair(j, a) ∈ wordGraph u exactly when u j = a. This holds because `Nat.pair` is injective.
3. `wordGraph_card`: each encoded set has exactly k elements, so the family of encodings is k-uniform.
4. `wordGraph_injective`: distinct words have distinct graphs. So the image family F = W.image wordGraph has |F| = |W| > C^k.
5. Apply the hypothesis with the given r and k to F. This gives a subfamily S ⊆ F with r members, all of whose pairwise intersections equal some kernel Y.
6. Pull S back to T = {u ∈ W : wordGraph u ∈ S}. The encoding is injective, so T has image S and |T| = r.
7. Decode position by position. Suppose two distinct words u, v in T share the letter at position i. Then pair(i, u i) lies in wordGraph u ∩ wordGraph v = Y. Every other word w in T satisfies wordGraph w ∩ wordGraph u = Y, so w also contains pair(i, u i). That means w i = u i, so position i is constant on T. If no two distinct words share the letter at i, the letters at i are pairwise distinct.

## Why the hypothesis is needed

The only unconditional tool is the Erdős–Rado argument and its refinements, and these give bounds that grow faster than any C^k. A single-exponential bound for word families is not known for any r ≥ 3. The hypothesis provides the C^k bound, and the encoding above carries it over to words. Conversely, the word statement implies the set statement with a different constant, through a colouring argument. So the Result is open on its own.

```lean
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ W : Finset (Fin k → ℕ), C ^ k < W.card →
    ∃ T : Finset (Fin k → ℕ), T ⊆ W ∧ T.card = r ∧
      ∀ i : Fin k, (∀ u ∈ T, ∀ v ∈ T, u i = v i) ∨
        (∀ u ∈ T, ∀ v ∈ T, u ≠ v → u i ≠ v i)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English matches the Lean `Result`. `T.card = r` makes the r words distinct, and each position is either constant on T or pairwise distinct. The bound is "more than C^k" with C a natural number, for every r and k, over the alphabet ℕ. The English adds nothing beyond that. Its side remarks (Erdős–Rado gives (r−1)^k·k!; the two versions are equivalent via colouring) are commentary, not part of the claim.
- **FROM_WILD.** The answer is NO because the Result is a special case of the hypothesis, and a known equivalent restatement of it. Encoding each word as its graph {(i, u i)} turns it into a k-partite k-uniform set system. A sunflower among those sets is exactly a sunflower of words. So the Result is the sunflower conjecture restricted to k-partite families, obtained by plugging that encoding into the hypothesis, and it is not a new consequence. The argument does genuinely need the open hypothesis, since the Result is not known unconditionally. But the submission itself says the converse holds up to the constant via random colouring. So the Result is the hypothesis in different notation, and the "if true" content adds no new mathematics.
- **NOVELTY.** This is known. In Alon, Shpilka and Umans, "On sunflowers and matrix multiplication", Theorem 2.6 shows the Erdős–Rado conjecture is equivalent to this vector version: every k-sunflower-free A ⊆ (ℤ/D)^n has |A| ≤ b_k^n with b_k independent of D. That is the same "all equal or all distinct in every coordinate" definition. The search turned up lecture notes citing that theorem and a later paper using the same vector definition. I did not open the Alon–Shpilka–Umans paper itself. The search also returned a MathWorld page citing an arXiv preprint (2610.26686) said to prove the Erdős–Szemerédi version; I could not verify it, and it would not change this assessment.
- **Verdict:** not worth keeping. It is a textbook reduction to a known equivalent form of the hypothesis.

Sources:
- [Wikipedia: Sunflower (mathematics)](https://Www.Wikipedia.org/wiki/Delta_lemma)
- [Lecture notes on the Erdős–Szemerédi sunflower conjecture (cites Alon et al. Thm 2.6)](https://homepages.cwi.nl/%7Elex/files/ESsunflowerconjectureCarla.pdf)
- [arXiv 1411.4692: Sunflowers and testing triangle-freeness of functions (vector sunflower definition)](https://arxiv.org/pdf/1411.4692)
- [arXiv 1804.10050](https://www.arxiv.org/pdf/1804.10050)
- [MathWorld: Sunflower Conjecture](https://mathworld.wolfram.com/SunflowerConjecture.html)
