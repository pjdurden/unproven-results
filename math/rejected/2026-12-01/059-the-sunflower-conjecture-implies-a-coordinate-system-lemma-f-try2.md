# The sunflower conjecture implies a coordinate Δ-system lemma for words over an infinite alphabet

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [059-the-sunflower-conjecture-implies-a-coordinate-system-lemma-f-try2.lean](059-the-sunflower-conjecture-implies-a-coordinate-system-lemma-f-try2.lean)

## Result
For every r there is a constant C with the following property. Take any k and any collection of more than C^k distinct words of length k whose letters are natural numbers, so the alphabet is unbounded. Then the collection contains r distinct words such that, at every position, the r words either all have the same letter or all have different letters.

With a bounded alphabet of size D, there are at most D^k words in total, so the claim would hold trivially. Here the alphabet is all of ℕ, so that counting argument does not apply. Simple coordinate-by-coordinate arguments in this setting only give bounds of factorial type, roughly k!·(r-1)^k.

## How it follows from the hypothesis
1. Encode each word f : Fin k → ℕ as the set enc f = { pair(i, f i) : i < k } ⊆ ℕ, where pair is Cantor's pairing function `Nat.pair`. Because `Nat.unpair` inverts `pair`, this set has exactly k elements (lemma `enc_card`).
2. The key membership fact is `pair_mem_enc`: pair(i, a) ∈ enc f holds exactly when f i = a. It follows that enc is injective (`enc_injective`). It also follows that enc u ∩ enc v records exactly the positions where u and v agree, together with the shared letter.
3. Let F be the image of the word collection W under enc. Since enc is injective, F has more than C^k sets, all of size k. Apply the Hypothesis with the C it gives for r. It produces S ⊆ F with |S| = r whose pairwise intersections all equal one kernel Y.
4. Pull S back to T = { f ∈ W : enc f ∈ S }. The image of T under enc is S, and enc is injective, so T has r words.
5. Fix a position i. Suppose two distinct words u, v in T agree at i. Then pair(i, u i) lies in enc u ∩ enc v = Y. For any other w in T, Y = enc w ∩ enc u, so pair(i, u i) ∈ enc w. By step 2 this means w i = u i, so every word in T has the same letter at position i. If no two distinct words in T agree at i, then they are pairwise different there. So every position is either constant or injective.

## Why the hypothesis is needed
The alphabet is all of ℕ, so counting words gives nothing. The conclusion is a uniform Δ-system condition across all k positions at once, and it must hold with only single-exponentially many words. The known Erdős–Rado style arguments, whether they work coordinate by coordinate or on sets, need about k!·(r-1)^k words. The single-exponential threshold comes entirely from the Hypothesis, through the encoding in steps 1 to 3.

```lean
/-- A family of words of length `k` over `ℕ` is a coordinate sunflower if at
every position the words either all agree or are pairwise different. -/
def IsCoordSunflower {k : ℕ} (S : Finset (Fin k → ℕ)) : Prop :=
  ∀ i : Fin k, (∀ u ∈ S, ∀ v ∈ S, u i = v i) ∨
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → u i ≠ v i)

/-- Single-exponential Δ-system lemma for words over the infinite alphabet `ℕ`:
more than `C ^ k` distinct words of length `k` contain `r` distinct words that
in every position are either constant or pairwise distinct. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ W : Finset (Fin k → ℕ), C ^ k < W.card →
    ∃ S : Finset (Fin k → ℕ), S ⊆ W ∧ S.card = r ∧ IsCoordSunflower S
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English result says the same thing as `Result`: for each r there is a C such that more than C^k distinct words in ℕ^k contain r distinct words, and at each position those r words are either all equal or pairwise distinct. The extra background text is out of date, though. It says known arguments need about k!·(r−1)^k words. The Alweiss–Lovett–Wu–Zhang line of work and Rao already give about (C·r·log k)^k for sunflowers. That bound carries over to this word version, so the claim that nothing better than factorial is known is wrong. This doesn't change what `Result` states, so I still answer YES.
- **FROM_WILD:** `Result` is the sunflower conjecture for k-partite families, restated in the language of words. A word f gives the set {(i, f i)}, which has exactly one element in each of the k parts. For such families, "coordinate sunflower" means exactly the same as "sunflower", and that is all the encoding in steps 1–5 does. So `Result` is a special case of the Hypothesis.
  - It is also equivalent to the Hypothesis, not just weaker. Erdős and Kleitman's averaging argument shows that every k-uniform family has a k-partite subfamily containing at least a k!/k^k ≥ e^{-k} fraction of its sets. Sunflower bounds for the partite case therefore carry over to the general case after replacing C with e·C.
  - So the derivation adds no real content. It uses the Hypothesis on a subclass that already captures the whole conjecture up to that constant change. This is exactly the "restatement / special case" situation, so the answer is NO.
  - `Result` is still open unconditionally, because current bounds have the log k factor. That is the only reason the Hypothesis isn't purely decorative here, and it isn't enough to change the answer.
- **NOVELTY:** I ran one web search. The k-partite reduction with the k!/k^k factor appears in "About sunflowers" (arXiv 1804.10050), which credits it to Erdős–Kleitman. The "Set System Blowups" paper (arXiv 2003.11202) states that the multicolor version of the conjecture is equivalent to the original up to an exponential factor. I didn't find a source that states this exact "words over ℕ" wording. But the equivalence of the partite/multicolor version with the full conjecture is standard, so I'm marking it KNOWN rather than NOT FOUND.
- **Verdict:** Don't keep it. This is the sunflower conjecture in a different notation.

Sources:
- [About sunflowers (arXiv 1804.10050)](https://arxiv.org/pdf/1804.10050)
- [Set System Blowups (arXiv 2003.11202)](https://arxiv.org/html/2003.11202v4)
- [Coding for Sunflowers (arXiv 1909.04774)](https://arxiv.org/pdf/1909.04774)
- [Sunflower (mathematics), Wikipedia](https://en.wikipedia.org/wiki/Sunflower_(mathematics))
