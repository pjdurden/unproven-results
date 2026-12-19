# Uniform exponential bound for coordinatewise sunflowers among words

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [059-uniform-exponential-bound-for-coordinatewise-sunflowers-amon-try1.lean](059-uniform-exponential-bound-for-coordinatewise-sunflowers-amon-try1.lean)

## Result
For each r there is a constant C with this property. Take any k and any set W of more than C^k words of length k over the alphabet ℕ. Then W contains r distinct words that, in every coordinate, either all have the same letter or all have pairwise different letters. The bound C^k depends only on r. It does not depend on the alphabet, which may be infinite.

For r = 3 and alphabet {0,1,2}, such a triple is exactly a three-term progression (a line) in F_3^k. So the Result gives cap-set-type bounds for every alphabet size at once, with one constant per r.

## How it follows from the hypothesis
1. Encode a word w : Fin k → ℕ as the set e(w) = { pair(i, w i) : i < k } ⊆ ℕ, where `pair` is Cantor's pairing. Pairing is injective, so e(w) has exactly k elements (`card_encodeWord`).
2. Membership lemma: pair(i, a) ∈ e(w) holds iff w i = a (`mem_encodeWord`). From this, e is injective (`encodeWord_injective`).
3. Let F be the image of W under e. Then F is a family of k-sets with |F| = |W| > C^k, where C is the constant the hypothesis gives for r. The hypothesis then supplies S ⊆ F with |S| = r that is a sunflower with kernel Y.
4. Let T be the set of words in W whose encoding lies in S. Because e is injective, e maps T onto S, so |T| = r.
5. Fix a coordinate i. Suppose two words u0, v0 in T differ at i. Now take any distinct u, v in T with u i = v i. Then pair(i, u i) lies in e(u) ∩ e(v) = Y = e(u0) ∩ e(v0). By step 2 this gives u0 i = u i = v0 i, which is a contradiction. So at coordinate i the words of T are either all equal or pairwise distinct.

## Why the hypothesis is needed
The constant must work for every alphabet size simultaneously, and that is the hard part. For a fixed finite alphabet, polynomial-method bounds of cap-set type are available. Over an unbounded alphabet, though, the encoding above turns words into an arbitrary family of k-sets with a fixed coordinate structure. The general methods that work there, such as the classical sunflower lemma and its refinements, give bounds that grow faster than any single exponential in k. A uniform C(r)^k bound is exactly the kind of single-exponential control that only the sunflower conjecture supplies.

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
NOTES: Reject. The Result is a known equivalent reformulation of the Erdős–Rado conjecture, so it adds nothing to the Hypothesis.

- **Match.** The English matches the Lean statement. `T.card = r` gives r distinct words. "All equal or all pairwise distinct in each coordinate" is exactly the Lean condition, and the bound C(r)^k is uniform in the alphabet. The r = 3, alphabet {0,1,2} remark is correct: such a triple is a line in F_3^k. The k = 0 case is trivial. One caveat: the claim that this gives cap-set-type bounds "for every alphabet at once" only holds conditionally on the Hypothesis.

- **From the wild part: no, because it is a restatement.** The Result is the k-partite case of the sunflower conjecture. That case is classically equivalent to the full conjecture, with only a single-exponential change in the constant:
  - **Hypothesis ⇒ Result.** The encoding in the write-up does this.
  - **Result ⇒ Hypothesis.** Colour ℕ at random with k colours. About a k!/k^k ≈ e^{-k} fraction of any k-set family becomes rainbow (one element of each colour). Read each rainbow set as a word, ordered by colour. A coordinatewise sunflower among these words is an ordinary sunflower among the sets. So the Result gives the Hypothesis with C replaced by roughly eC.

  So the Hypothesis is not doing deep work toward a weaker or new consequence. The Result *is* the conjecture in another form, in the uniform-alphabet "sunflowers in Z_D^n" version.
  - The write-up says this uniformity is "exactly the kind of control only the sunflower conjecture supplies." That is true, but only because the two statements are equivalent.
  - The fixed-alphabet version is the weaker Erdős–Szemerédi conjecture.

- **Novelty: known.** Alon–Shpilka–Umans, "On Sunflowers and Matrix Multiplication", define exactly this notion: vectors in Z_D^n where each coordinate is constant or takes k distinct values. They prove that the conjecture with a base independent of D is equivalent to Erdős–Rado. The write-up claims the r = 3 / F_3 line correspondence as its own observation, but that correspondence is also in the literature.

Sources:
- [Alon–Shpilka–Umans, On Sunflowers and Matrix Multiplication (Princeton copy)](https://web.math.princeton.edu/~nalon/PDFS/sfmmccc2.pdf)
- [ECCC version](https://eccc.weizmann.ac.il/report/2011/067/download)
- [Caltech record](https://authors.library.caltech.edu/records/5jdxk-df270)
- [Upper bounds for sunflower-free sets (arXiv 1606.09575)](https://arxiv.org/pdf/1606.09575): the k = D = 3 ↔ 3-AP remark
- [Sunflowers and Testing Triangle-Freeness of Functions (arXiv 1411.4692)](https://arxiv.org/pdf/1411.4692): cites the Z_D ⇔ Erdős–Rado equivalence
- [Lecture notes on the Erdős–Szemerédi sunflower conjecture (CWI)](https://homepages.cwi.nl/%7Elex/files/ESsunflowerconjectureCarla.pdf): cites the equivalence as Theorem 2.6
