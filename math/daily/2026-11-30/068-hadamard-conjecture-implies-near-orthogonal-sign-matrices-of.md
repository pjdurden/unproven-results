# Hadamard conjecture implies near-orthogonal sign matrices of every order

- Hypothesis: #68 Hadamard conjecture ([file](../../hypotheses/068-hadamard-conjecture.md), [Lean](../../formal/H068.lean))
- Date: 2026-11-30
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human
- Lean: [068-hadamard-conjecture-implies-near-orthogonal-sign-matrices-of.lean](068-hadamard-conjecture-implies-near-orthogonal-sign-matrices-of.lean)

## Result
For every positive integer n, including odd n and n ≡ 2 (mod 4), there is an n × n matrix with entries ±1 in which every two distinct rows have inner product at most 3 in absolute value.

At most orders an exactly orthogonal sign matrix cannot exist: n must be 1, 2 or a multiple of 4. The result says that at every order you can still get within an additive constant 3 of orthogonality.

## How it follows from the hypothesis
1. Fix n ≥ 1 and set k = ⌈n/4⌉ = (n+3)/4. Then k > 0, and m = 4k satisfies n ≤ m ≤ n + 3.
2. The hypothesis gives a sign-orthogonal matrix H of order m.
3. Let A be the top-left n × n block of H. Its entries are still ±1.
4. Take distinct rows i ≠ i' of A. The embedded rows of H are also distinct, so the full inner product over all m columns is 0.
5. Rewrite the sums over `Fin m` and `Fin n` as sums over `range m` and `range n` of a single function g. Then split `range m` into `range n` and `Ico n m`. So the inner product of the truncated rows equals minus the sum of g over the deleted columns `Ico n m`.
6. Each term of g is a product of two signs, so |g j| ≤ 1. There are m − n ≤ 3 deleted columns. The triangle inequality bounds the tail by 3, and that bounds the truncated inner product.

## Why the hypothesis is needed
No construction is known that gives ±1 matrices with all off-diagonal row inner products bounded by an absolute constant at every order. Known unconditional families, such as Paley, Sylvester, Williamson and their products, cover only some orders. Near any order not covered there is no Hadamard matrix to truncate, and no other uniform method controls all the inner products. The hypothesis supplies a Hadamard matrix within 3 of every n, and that is exactly what the truncation needs.

The result is not a restatement. For n = 4k it allows inner products of ±2, and for n = 4k − 1 it allows ±1 and ±3. So it does not obviously give back an exactly orthogonal matrix.

```lean
/-- For every positive `n` there is an `n × n` sign matrix whose distinct rows have
inner product of absolute value at most `3`. -/
def Result : Prop :=
  ∀ n : ℕ, 0 < n → ∃ A : Matrix (Fin n) (Fin n) ℤ,
    (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      ∀ i i' : Fin n, i ≠ i' → |∑ j : Fin n, A i j * A i' j| ≤ 3
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English statement says the same thing as `Result`: every order n ≥ 1, entries ±1, and distinct rows with inner product of absolute value at most 3. Neither side adds anything. The claim in the English text that "no unconditional construction is known" is commentary, not part of the result. I could not find a counterexample to it.
- **From the wild part.** The derivation is elementary: take a Hadamard matrix of order 4⌈n/4⌉ and cut it down to n × n. The cut-off columns change each row inner product by at most 3. Even so, the hypothesis does real work here. Bounding every off-diagonal inner product by an absolute constant at every order needs a Hadamard matrix within a constant distance of every n. Known methods don't give that:
  - Paley's construction plus prime-gap results only give Hadamard orders within about n^0.525 of n.
  - Seberry-type asymptotics have unbounded gaps.
  - When n ≡ 2 (mod 4), inner products are always ≡ 2 (mod 4). So the result needs ±2 matrices of the D-optimal or conference type at every such order, and those are not known to exist in general.

  `Result` is much weaker than the conjecture. It does not obviously give back a Hadamard matrix, because it allows inner products of ±2 at n = 4k. So this is a genuine consequence, not a restatement. It is a shallow corollary, though: one truncation step. That counts against its value but does not make the hypothesis decorative.
- **Closest related work, none of it the same statement:**
  - Dong and Rudelson, "Approximately Hadamard matrices and Riesz bases" ([arXiv:2207.07523](https://arxiv.org/abs/2207.07523)): ±1 matrices at every large n with condition number bounded by a constant. That is a different notion. Bounding the condition number does not bound each inner product by a constant, and the reverse fails too.
  - Brent and co-authors on maximal determinants ([rpb262](https://maths-people.anu.edu.au/%7ebrent/pd/rpb262.pdf)): they add d rows and columns to a Hadamard matrix and note that the Hadamard conjecture would make d ≤ 3. That is the same idea (a Hadamard matrix within 3 of every n) applied to determinants instead of inner products.
  - Background: [Browne's survey](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p41/pdf/) and [arXiv:2610.27175](https://arxiv.org/pdf/2610.27175). The second is the only source I found for the August 2026 constructions.
- **Searches:** "±1 matrices every order rows inner product bounded constant near-Hadamard truncation Hadamard conjecture" (extended mode), plus the abstract of 2207.07523. I found no explicit statement of this truncation corollary, but it is almost certainly folklore.
- **Verdict:** it's valid and honestly stated, but it's thin. Keep it only if shallow, folklore-level consequences are acceptable.
