# Hadamard conjecture implies binary codes of length 4k with 8k words and minimum distance 2k

- Hypothesis: #68 Hadamard conjecture ([file](../../hypotheses/068-hadamard-conjecture.md), [Lean](../../formal/H068.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [068-hadamard-conjecture-implies-binary-codes-of-length-4k-with-8-try1.lean](068-hadamard-conjecture-implies-binary-codes-of-length-4k-with-8-try1.lean)

## Result
For every positive integer k there is a binary code of length 4k with exactly 8k codewords in which any two distinct codewords differ in at least 2k positions.

The Plotkin bound says a binary code of length 4k and minimum distance 2k has at most 8k words. So the result says this bound is attained at every length divisible by 4.

## How it follows from the hypothesis
1. **Each entry product is 1 minus twice a mismatch indicator** (`term_eq`). For signs a, b in {1, -1}, a·b = 1 − 2·[a and b differ]. Write each ±1 vector as a bit vector, with bit true meaning entry +1. Summing over coordinates gives the inner product of two sign vectors of length n as n − 2·d, where d is the Hamming distance between their bit vectors (`inner_eq`).
2. **Rows and their negations give 8k sign vectors** (`signRow`, `signRow_sign`). The hypothesis gives a Hadamard matrix H of order 4k. For each row index i and flag b, take row i of H, negated when b is true. Every entry is still ±1.
3. **The codewords are the bit encodings of those vectors** (`codeword`). Take two distinct indices (i, b) and (i', c).
   - If i ≠ i', the inner product is ± the inner product of rows i and i' of H, which is 0. Step 1 then gives distance exactly 2k.
   - If i = i' then c = not b, so the second vector is the negation of the first. Every coordinate product is −1, the inner product is −4k, and the distance is 4k.
4. **The 8k codewords are distinct.** Equal codewords would have distance 0 < 2k, so the encoding is injective. The image of the 4k·2 = 8k indices therefore has exactly 8k elements, and any two distinct ones are at distance at least 2k.

## Why the hypothesis is needed
A code of length 4k with 8k words and minimum distance 2k meets the Plotkin bound with equality. Its words are then forced to be pairwise at distance exactly 2k or 4k, which is the structure of the rows of a Hadamard matrix and their negatives. So for any k with no known Hadamard matrix of order 4k, nobody can currently construct such a code. The Lean proof uses the hypothesis to supply the orthogonal ±1 matrix whose rows give the code.

```lean
/-- For every positive `k` there is a binary code of length `4k` with `8k` codewords
and minimum Hamming distance at least `2k` (meeting the Plotkin bound). -/
def Result : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C : Finset (Fin (4 * k) → Bool),
    C.card = 8 * k ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * k ≤ hammingDist x y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Not worth keeping.**

- **MATCH.** The English claim says what `Result` says and no more: for every k > 0 there is a set of exactly 8k binary words of length 4k with pairwise Hamming distance at least 2k. The extra remarks under "why the hypothesis is needed" are commentary, not part of the claim.

- **FROM_WILD.** The result does depend on the conjecture, but only as a restatement of it.
  - The proof is the standard textbook Hadamard-code construction: take the rows of H and their negations, then convert them to bits. Once the conjecture hands over H, there is nothing new in the argument.
  - In the other direction, a binary code with 8k words, length 4k and distance 2k meets the Plotkin bound with equality. Such codes are known to give back a Hadamard matrix of order 4k (MacWilliams–Sloane, Ch. 2). The submission's own last section says as much.
  - So `Result` is the Hadamard conjecture in coding-theory language. The hypothesis is just instantiated and its output re-encoded. Under the rules this counts as a restatement, so the answer is NO.

- **NOVELTY.** This is classical. The rows-plus-complements code is in every coding-theory course (e.g. the Buffalo lecture notes). Levenshtein (1961) proved more: if Hadamard matrices exist in the needed orders, the Plotkin bound is attained for all admissible length/distance pairs. Our case is the simplest one, length 2d, and it needs no Levenshtein combination step. The search found no source giving exactly 4k / 8k / 2k, but the construction is routine: length 4k−1 is the textbook form, and length 4k just keeps the extra column.
  - Search: "Hadamard code length 4k 8k codewords distance 2k Plotkin bound equivalent Hadamard matrix exists"
  - Sources:
    - [Plotkin bound (Wikipedia)](https://wikipedia.com/wiki/Plotkin_bound)
    - [arXiv 1506.03227](https://arxiv.org/pdf/1506.03227) (Levenshtein's theorem; "if the Hadamard conjecture holds, Plotkin-optimal codes exist")
    - [Buffalo lecture 16](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/lectures/lect16.pdf) (adding complements doubles the code size and keeps distance n/2)
    - [Handbook of Error-Correcting Codes, arXiv 2606.11484](https://arxiv.org/pdf/2606.11484)
    - [arXiv 2609.09225](https://arxiv.org/pdf/2609.09225)
