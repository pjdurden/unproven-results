# Single-exponential Delta-systems for words over an arbitrary alphabet

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [059-single-exponential-delta-systems-for-words-over-an-arbitrary-try1.lean](059-single-exponential-delta-systems-for-words-over-an-arbitrary-try1.lean)

## Result

For every r there is a constant C with this property. Take any k and any collection of more than C^k distinct words of length k over the alphabet ℕ (functions `Fin k → ℕ`). Then some r of these words form a combinatorial Delta-system: at each coordinate i, either all r words have the same letter, or any two distinct words among them have different letters.

The alphabet is unbounded and the bound does not depend on it. Without the hypothesis, the classical Erdős–Rado argument gives only a bound of about k!(r-1)^k for this statement.

## How it follows from the hypothesis

1. Encode a word w as its graph, the set `wordSet w = { pair(i, w i) : i < k } ⊆ ℕ`, using Cantor's pairing function `Nat.pair`. Because `Nat.unpair ∘ Nat.pair = id`, we have `pair(i, x) ∈ wordSet w` if and only if `w i = x` (lemma `mem_wordSet`).
2. Each `wordSet w` has exactly k elements, because the map i ↦ pair(i, w i) is injective (lemma `card_wordSet`).
3. The map w ↦ `wordSet w` is injective, because a word is determined by its graph (lemma `wordSet_injective`). So the family F of graphs has the same size as W, which is more than C^k.
4. Apply the hypothesis with the given r to F. This gives S' ⊆ F with r members and a kernel Y such that A ∩ B = Y for all distinct A, B in S'.
5. Pull S' back to W: let S be the words in W whose graph lies in S'. Since S' ⊆ F and the encoding is injective, the image of S is exactly S', so S has r elements.
6. Fix a coordinate i. Suppose the letters at i are not all equal across S, but two distinct words f and g in S agree there. Then pair(i, f i) lies in graph(f) ∩ graph(g), which is Y. For any other word a in S, Y = graph(a) ∩ graph(f), so pair(i, f i) is in graph(a), which means a i = f i. So every word in S has the letter f i at coordinate i, a contradiction. Therefore distinct words in S have distinct letters at i.

## Why the hypothesis is needed

The statement is a sunflower theorem for k-partite families: each word picks exactly one element from each of the k disjoint "columns" {pair(i, x) : x ∈ ℕ}. A partite family has no more structure that unconditional methods can use. The available unconditional arguments (the Erdős–Rado induction and the later refinements) give bounds of order (k-dependent factor)^k here, as they do for general k-uniform families. None of them is single-exponential.

Getting a single-exponential bound C^k that is uniform over all alphabets is exactly the open single-exponential sunflower phenomenon. In this argument it is supplied by the hypothesis applied to the graph encoding. Step 6 turns the set-level kernel into the "constant or rainbow" pattern at each coordinate.

```lean
/-- Every family of more than `C ^ k` distinct words of length `k` over `ℕ`
contains `r` words which, at each coordinate, either all agree or are
pairwise distinct. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ W : Finset (Fin k → ℕ), C ^ k < W.card →
    ∃ S : Finset (Fin k → ℕ), S ⊆ W ∧ S.card = r ∧
      ∀ i : Fin k, (∀ f ∈ S, ∀ g ∈ S, f i = g i) ∨
        (∀ f ∈ S, ∀ g ∈ S, f ≠ g → f i ≠ g i)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

- **Match.** The English statement says the same thing as `Result`. Words are `Fin k → ℕ`, there are more than C^k distinct ones, and S has r elements. At each coordinate the letters are either all equal or pairwise different on distinct words. The extra remarks (the classical k!(r−1)^k bound, "why the hypothesis is needed") are commentary and add nothing to the claim. One weakness: those remarks leave out the current unconditional bound, (O(r log k))^k from Alweiss–Lovett–Wu–Zhang and later Rao. That bound is still not single-exponential, so the claim itself is unaffected.
- **From the wild part: no, because `Result` is the hypothesis restated.** `Result` is the sunflower conjecture for k-partite (word) families with a bound that does not depend on the alphabet. The derivation is a special case: encode each word as its graph, apply the hypothesis to that family, and unpack the kernel coordinate by coordinate. The converse is also standard. A random k-colouring of the ground set gives a k-partite subfamily of size at least (k!/k^k)|F| ≥ e^{-k}|F|, so the word version with constant C gives Erdős–Rado with constant about eC. The two are equivalent up to the constant, so `Result` adds no consequence beyond the hypothesis. The hypothesis is used in full, but only to re-encode it as words.
- **Known.** Alon, Shpilka and Umans, "On Sunflowers and Matrix Multiplication" (CCC 2012 / ECCC TR11-067), define exactly this notion of a sunflower in (Z/DZ)^n: in every coordinate the vectors are all equal or all different. Their Theorem 2.6 shows that a sunflower-free bound b_k^n, uniform in D, is equivalent to the Erdős–Rado sunflower conjecture. A bound uniform over all finite D covers alphabet ℕ, since a finite family uses only finitely many letters. So `Result` is a published, known reformulation.
- **Searches:** "sunflower conjecture equivalent k-partite families words coordinates all equal or all distinct Alon Shpilka Umans". Verdict: discard.

Sources:
- [ECCC TR11-067, Alon–Shpilka–Umans](https://eccc.weizmann.ac.il/report/2011/067)
- [Alon's PDF of the paper](https://web.math.princeton.edu/~nalon/PDFS/sfmmccc2.pdf)
- [Caltech record](https://authors.library.caltech.edu/records/5jdxk-df270)
- [arXiv 1804.10050, which cites the equivalence as Thm 2.6](https://www.arxiv.org/pdf/1804.10050)
- [Upper bounds for sunflower-free sets](https://arxiv.org/pdf/1606.09575)
