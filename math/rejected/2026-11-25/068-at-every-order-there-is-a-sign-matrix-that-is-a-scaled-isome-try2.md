# At every order there is a sign matrix that is a scaled isometry off codimension 3, with operator norm squared at most n+3

- Hypothesis: #68 Hadamard conjecture ([file](../../hypotheses/068-hadamard-conjecture.md), [Lean](../../formal/H068.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [068-at-every-order-there-is-a-sign-matrix-that-is-a-scaled-isome-try2.lean](068-at-every-order-there-is-a-sign-matrix-that-is-a-scaled-isome-try2.lean)

## Result
For every n ≥ 1, with no congruence condition, there is an n by n matrix A with entries ±1 and an integer q with n ≤ q ≤ n+3 such that all of the following hold.

- **Norm.** |Ax|² ≤ q|x|² for every real x. Every sign matrix has operator norm squared at least n (test on a coordinate vector), so this is optimal up to an additive 3.
- **Rigidity.** |Ax|² = q|x|² exactly on a subspace of codimension at most 3. Together with the norm bound, all but at most three singular values of A equal √q.
- **Near orthogonality.** Any two distinct columns have inner product at most 3 in absolute value.
- **Discrepancy.** For all row sets S and column sets T, the sum of A over S × T has square at most q|S||T|. This is a two-colouring of the n by n grid with Lindsey's bound at every size.

## How it follows from the hypothesis
1. Set k = ⌈n/4⌉ and r = 4k − n, so r ≤ 3. Take a Hadamard matrix H of order q = n + r.
2. (`parseval`) Row orthogonality gives |Hᵀz|² = q|z|² for all real z.
3. (`split`) Let A be the transpose of the leading n by n block of H. Extending x by zeros gives |Ax|² + |Cx|² = q|x|², where C consists of the r leftover coordinates. Dropping |Cx|² gives the norm bound.
4. On ker C the identity is an equality. Rank-nullity gives dim ker C ≥ n − r ≥ n − 3.
5. Two full rows of H are orthogonal. Deleting r ≤ 3 coordinates changes their inner product by at most 3.
6. (`disc`) Apply the norm bound to the indicator of T, then Cauchy-Schwarz over S.

## Why the hypothesis is needed
The additive constant 3 must hold at every n. The construction needs a Hadamard matrix of order within 3 of n. Embedding in the infinite families known to exist gives only q = n + g(n), where g is the gap to the next constructed order, and no bounded g is known. Random sign matrices have norm near 2√n, which is also too large.

The result is not an obvious rephrasing of the hypothesis. It covers the orders not divisible by 4. At n = 4k it also allows q = n+1, n+2 or n+3, in which case A need not be Hadamard. I do not know a derivation of the hypothesis from it.

I did not compile this Lean code; no Lean tool was available in this session.

```lean
/-- For every `n ≥ 1` there is an `n × n` sign matrix and `n ≤ q ≤ n + 3` with squared
operator norm at most `q`, acting as `√q` times an isometry on a subspace of codimension
at most `3`, with nearly orthogonal columns and small discrepancy on all rectangles. -/
def Result : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ (A : Matrix (Fin n) (Fin n) ℤ) (q : ℕ),
      n ≤ q ∧ q ≤ n + 3 ∧
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      (∀ x : Fin n → ℝ,
        ∑ i, (∑ j, (A i j : ℝ) * x j) ^ 2 ≤ (q : ℝ) * ∑ j, x j ^ 2) ∧
      (∃ V : Submodule ℝ (Fin n → ℝ), n ≤ Module.finrank ℝ V + 3 ∧
        ∀ x ∈ V, ∑ i, (∑ j, (A i j : ℝ) * x j) ^ 2 = (q : ℝ) * ∑ j, x j ^ 2) ∧
      (∀ j j' : Fin n, j ≠ j' → |∑ i, A i j * A i j'| ≤ 3) ∧
      (∀ S T : Finset (Fin n),
        (∑ i ∈ S, ∑ j ∈ T, (A i j : ℝ)) ^ 2 ≤ (q : ℝ) * (S.card : ℝ) * (T.card : ℝ))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.** The four bullets and the headline agree with the Lean statement. The "all but three singular values" remark follows from the norm clause plus the equality clause, and "optimal up to additive 3" is correct because q ≥ n. However, the closing commentary is wrong. It says that at n = 4k "A need not be Hadamard" and that no derivation of the hypothesis is known. For n = 4k ≥ 8, Result forces A to be Hadamard (proof below). I counted only the claim itself for MATCH.

**FROM_WILD.** Result is not known unconditionally, so it does rest on the wild conjecture. It fails because it is a restatement: Result and Hypothesis are equivalent by a short parity argument.

Proof that Result implies Hypothesis:
- Let n = 4k ≥ 8 and d = q − n, so d ∈ {0,1,2,3}. Put B = qI − AᵀA.
- The norm clause makes B positive semidefinite. Equality on V gives V ⊆ ker B, so rank B ≤ 3. B is an integer matrix with diagonal d.
- Since n is even, the off-diagonal entries of B are even.
- For any three sign columns x, y, z, each term of Σ(x+y)(x+z) is 0 or ±4. Hence n + x·y + x·z + y·z ≡ 0 (mod 4), and with 4 | n the three inner products sum to 0 mod 4.
- **d = 1:** positive semidefiniteness gives |B_ij| ≤ 1, so evenness makes the off-diagonals 0. Then B = I has rank n > 3, a contradiction.
- **d = 2:** off-diagonals are 0 or ±2.
  - If all are 0, the rank is n > 3, a contradiction.
  - Otherwise some pair has entry ±2, so their Gram vectors are equal up to sign. Any third column then meets both in 0, or both in ±2. The triple sum is ≡ 2 (mod 4), a contradiction.
- **d = 3:** off-diagonals are 0 or ±2, and each triple contains an even number of ±2 entries.
  - The graph of ±2 entries is therefore empty or complete bipartite.
  - Each side is a set of pairwise orthogonal nonzero Gram vectors in dimension ≤ 3, so each side has at most 3 elements. Then n ≤ 6, a contradiction.
- So d = 0, AᵀA = nI, and A is Hadamard. Orders 4 and 8 (in fact all small orders) are classical.

The 4k case of Result is therefore exactly the Hadamard conjecture. The slack in q adds nothing for 4k ≥ 8. The other orders come from deleting at most 3 rows and columns, with the remaining clauses following from Parseval, rank-nullity and Lindsey/Cauchy–Schwarz. In this form the rigidity clause encodes the hypothesis rather than yielding a new consequence of it. A version with only the norm, near-orthogonality or discrepancy clauses might be weaker, but that is not what is stated.

**NOVELTY.** I ran three standard web searches: singular values of Hadamard submatrices; minimal operator norm of sign matrices at every order; and Lindsey's lemma with truncated or embedded Hadamard matrices. I read only the search summaries, not the full papers. None showed this packaged all-n statement or the equivalence above, so NOT FOUND is limited to that search. The ingredients are known:
- Complementary blocks of H/√N share singular values, up to extra values equal to 1 ("Submatrices of Hadamard matrices: complementation results"). This is essentially the rigidity clause, and the sharpest overlap: https://ar5iv.labs.arxiv.org/pdf/1311.0764
- Lindsey's lemma for rectangles in Hadamard matrices appears in standard sources. The search also surfaced a thesis on complex Hadamard matrices, with a Lindsey bound and an eigenvalue ≤ N condition for embedding in order 6: https://arxiv.org/pdf/1110.5590
- Approximately Hadamard matrices at general orders, a related theme that I did not read in detail: https://ar5iv.labs.arxiv.org/html/2207.07523
- Minors and submatrices of Hadamard and maximal-determinant matrices: https://arxiv.org/pdf/1208.3819 and https://maths-people.anu.edu.au/brent/pd/rpb251.pdf
- Hadamard conjecture background: https://www.wikipedia.org/wiki/Hadamard_matrix

**Verdict: not worth keeping as a consequence.** It is an elementary reformulation of the conjecture.
