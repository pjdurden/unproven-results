# Single-exponential bound for coordinate sunflowers in sequences

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [059-single-exponential-bound-for-coordinate-sunflowers-in-sequen-try1.lean](059-single-exponential-bound-for-coordinate-sunflowers-in-sequen-try1.lean)

## Result
For every r there is a constant D such that, for every length k, the following holds. Any collection of more than D^k distinct sequences of length k with natural-number entries contains r distinct sequences that form a "coordinate sunflower": at each coordinate i, the r sequences either all take the same value or take pairwise distinct values.

The entries can be any natural numbers, so pigeonholing on values and other finite counting arguments give bounds that grow with the number of values used. Without the hypothesis, the general bound one gets is of Erdős–Rado type, roughly k!·(r-1)^k.

## How it follows from the hypothesis
1. Turn each sequence w : Fin k → ℕ into the set `wordSet w = { pair(i, w i) : i < k }`, where `pair` is Cantor's pairing function `Nat.pair`. The key fact is that `pair(i, x)` belongs to `wordSet w` exactly when `w i = x` (lemma `mem_wordSet`).
2. Different coordinates give different pairs, so `wordSet w` has exactly k elements (lemma `card_wordSet`).
3. Two sequences with the same set agree at every coordinate, so this encoding is injective (lemma `wordSet_injective`). The image family F therefore has the same size as the original collection W, which is more than C^k.
4. Apply the hypothesis for r, with its constant C, to the k-uniform family F. This gives a sunflower S ⊆ F with r members and kernel Y.
5. Pull S back to T = { w ∈ W : wordSet w ∈ S }. Since the encoding is injective, the image of T is exactly S, so T has r members.
6. Fix a coordinate i. Suppose two distinct members u and v of T agree at i. Then pair(i, u i) lies in wordSet u ∩ wordSet v, which equals Y. Every other member a of T satisfies wordSet a ∩ wordSet u = Y, so pair(i, u i) also lies in wordSet a, which means a i = u i. Hence all members of T agree at i. If no two distinct members agree at i, their values at i are pairwise distinct. So T is a coordinate sunflower.

## Why the hypothesis is needed
When the entries can be arbitrarily large, the best known bound for coordinate sunflowers grows like k! times an exponential, from the Erdős–Rado argument. No known method uses the extra structure of sequences to remove the factorial. A bound D^k with D depending only on r is a single-exponential bound of exactly the kind the conjecture asserts. Here it comes entirely from the sunflower the hypothesis supplies, carried back through the injective encoding.

```lean
/-- For every `r` there is `D` such that among any more than `D ^ k` distinct
length-`k` sequences of naturals, some `r` of them are, at every coordinate,
either all equal or pairwise distinct. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, ∀ k : ℕ, ∀ W : Finset (Fin k → ℕ), D ^ k < W.card →
    ∃ T : Finset (Fin k → ℕ), T ⊆ W ∧ T.card = r ∧
      ∀ i : Fin k, (∀ u ∈ T, ∀ v ∈ T, u i = v i) ∨
        (∀ u ∈ T, ∀ v ∈ T, u ≠ v → u i ≠ v i)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what the Lean `Result` says, and no more: for every r there is a D such that any set of more than D^k distinct words in ℕ^k contains r of them that, at each coordinate, are either all equal or pairwise distinct. Edge cases like r = 0 and k = 0 are harmless.
- **From the wild part: no, because Result is the conjecture in different notation.** A "coordinate sunflower" is just a sunflower in a k-partite k-uniform family, where each set has exactly one element in each of k classes, so a set is the same as a word. The two statements imply each other:
  - The step from the conjecture to Result is the trivial encoding the submission gives (word w ↦ the set of pairs (i, w i)).
  - The other direction is also elementary. By Erdős–Kleitman, every k-uniform family F has a k-partite subfamily with at least (k!/k^k)·|F| ≥ e^{-k}·|F| members; this comes from averaging over partitions of the ground set into k classes. Write each member of that subfamily as a word, with coordinate i holding its element in class i. A coordinate sunflower among those words is a set sunflower. So if Result holds with constant D, the conjecture holds with C = ⌈eD⌉.
  - So Result is the conjecture's k-partite (multicolour) form, with the same answer up to a factor in the exponential base. The hypothesis is not doing any separate work. It is restated and pulled back through an injective encoding.
- **The "why the hypothesis is needed" section is misleading.** It says Result needs the hypothesis because no method beats k!·(r−1)^k for words. That is true, but only because Result *is* the open conjecture. It is not a new consequence of it.
- **Novelty: known.** Sunflower papers already use the k-partite / random-partition reduction, and I found the k!/k^k Erdős–Kleitman bound in arXiv 1804.10050. arXiv 2003.11202 says the multicolour version of the conjecture has the same answer as the original up to an exponential factor. None of the sources I found states the two-way equivalence outright, but it follows directly from the bound above.
- Search: "sunflower conjecture equivalent k-partite version random partition k!/k^k reduction".
- Sources:
  - [About sunflowers (arXiv 1804.10050)](https://arxiv.org/pdf/1804.10050)
  - [arXiv 2003.11202](https://arxiv.org/pdf/2003.11202)
  - [Rao, Sunflowers: from soil to oil](https://homes.cs.washington.edu/~anuprao/pubs/sunflowersfromsoiltooil.pdf)
  - [Wikipedia: Sunflower (mathematics)](https://en.wikipedia.org/wiki/Sunflower_(mathematics))
- **Verdict:** not worth keeping. It is a restatement of the hypothesis.
