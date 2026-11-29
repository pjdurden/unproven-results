# Exponentially many words of length k contain r words in which every coordinate is all-equal or all-distinct

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [059-exponentially-many-words-of-length-k-contain-r-words-in-whic-try1.lean](059-exponentially-many-words-of-length-k-contain-r-words-in-whic-try1.lean)

## Result
For each r there is a constant C such that the following holds for every length k. Take any set of more than C^k words of length k, with letters from the infinite alphabet ℕ. Then it contains r distinct words u_1, ..., u_r such that every coordinate i is of one of two kinds:
- the letters u_1(i), ..., u_r(i) are all equal, or
- they are pairwise distinct.

So any exponentially large set of words contains an r-element "coordinatewise sunflower". The bound depends only on k and r. It does not depend on the alphabet, which is infinite here.

## How it follows from the hypothesis
1. Encode a word w : Fin k → ℕ as its graph enc(w) = { pair(i, w i) : i < k } ⊆ ℕ, where `Nat.pair` is Cantor pairing. Since `Nat.unpair` inverts it, pair(i, a) ∈ enc(w) holds exactly when w i = a (`pair_mem_enc`).
2. The map i ↦ pair(i, w i) is injective, so enc(w) has exactly k elements (`card_enc`).
3. enc is injective on words, because w can be read back from its graph (`enc_inj`). So the image of W is a k-uniform family with |W| > C^k members.
4. The hypothesis (with C = C(r)) gives a sunflower S of r graphs in that family, with kernel Y. Pull S back to S' = {w ∈ W : enc(w) ∈ S}. S' maps onto S under enc, and enc is injective, so S' has exactly r words.
5. Fix a coordinate i. Suppose two distinct words u, v in S' agree at i. Then pair(i, u i) lies in enc(u) ∩ enc(v) = Y. For any w in S' other than u, enc(w) ∩ enc(u) = Y as well, so pair(i, u i) ∈ enc(w), which means w i = u i. So all words in S' agree at i. If no two distinct words agree at i, the letters at i are pairwise distinct.

## Why the hypothesis is needed
The alphabet is unbounded, so you can't pigeonhole on letters. Grouping words by their pattern of letters per coordinate gives no bound that depends only on k. The classical argument that finds sunflowers only gives bounds of the form k!·(r-1)^k, which is factorial rather than C^k. A single exponential C(r)^k for this coordinatewise (k-partite) version is not known unconditionally for any r ≥ 3. Here it comes entirely from the single-exponential bound in the hypothesis, applied to the graphs of the words.

```lean
/-- For each `r` there is `C` such that every set of more than `C ^ k` words of
length `k` over `ℕ` contains `r` distinct words in which each coordinate is
either constant or takes pairwise distinct values. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ W : Finset (Fin k → ℕ), C ^ k < W.card →
    ∃ S ⊆ W, S.card = r ∧ ∀ i : Fin k,
      (∀ u ∈ S, ∀ v ∈ S, u i = v i) ∨ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → u i ≠ v i)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says exactly what `Result` says: for each r there is a constant C such that, for every k, any set of more than C^k length-k words over ℕ contains r distinct words in which each coordinate is either all-equal or pairwise distinct. The edge cases cause no trouble. For k=0 the condition `C^0 < |W|` can never hold, and r ≤ 1 is trivial. One side remark in the "why needed" section is out of date: it gives k!(r−1)^k as the classical bound, but the best known bound is now of the form (O(r log k))^k (Alweiss–Lovett–Wu–Zhang, Rao and later work). This doesn't affect the statement itself.
- **From_wild: NO. The result is a special case of the hypothesis, and in fact just a restatement of it.**
  - Encoding a word by its graph turns a set of words into a k-partite family: one part per coordinate, and each set takes exactly one element from each part. For such sets, being a sunflower means exactly this: the kernel is the set of all-equal coordinates, and the petals are disjoint on the remaining coordinates, which is pairwise distinctness. So `Result` is the sunflower conjecture restricted to k-partite families.
  - The two are also known to be equivalent up to the constant. By the Erdős–Kleitman averaging lemma, every k-uniform family has a k-partite subfamily of size at least (k!/k^k)|F| ≥ e^{-k}|F|. So `Result` with constant C implies the hypothesis with constant about eC, and the reverse direction is the graph encoding used here.
  - The hypothesis is therefore used only to restate itself in different coordinates. The Lean proof is just the bookkeeping for that encoding, and nothing new depends on the wild part beyond the conjecture itself.
- **Novelty: known.** Partite and multicolour versions of the sunflower conjecture are standard reformulations in the literature. The search found no new content here.
- **Searches:** "sunflower conjecture k-partite families equivalent reduction".
  - [About sunflowers (arXiv 1804.10050)](https://arxiv.org/pdf/1804.10050): Erdős–Kleitman k-partite subfamily of size ≥ (k!/k^k)|F|.
  - [Set System Blowups (arXiv 2003.11202)](https://arxiv.org/pdf/2003.11202): the multicolour/partite version is equivalent to the original up to an exponential factor.
  - [Sunflower (mathematics), Wikipedia](https://Www.Wikipedia.org/wiki/Delta_lemma): background and current bounds.
- **Verdict:** not worth keeping. It is the hypothesis stated again in word/partite form.
