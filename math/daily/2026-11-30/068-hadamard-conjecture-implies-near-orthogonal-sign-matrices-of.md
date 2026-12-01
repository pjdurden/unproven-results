# Hadamard conjecture implies near-orthogonal sign matrices of every order

- Hypothesis: #68 Hadamard conjecture ([file](../../hypotheses/068-hadamard-conjecture.md), [Lean](../../formal/H068.lean))
- Date: 2026-11-30
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human; Lean rebuild passed at 9pm but the referee DISPUTES its meaning, origin or novelty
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

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
## What the code asserts

**Overall:** none of these three items proves anything. They are `def`s of type `Prop`, so they only name propositions. The file asserts no theorem, and nothing in it connects `Hypothesis` to `Result`.

### `IsSignOrthogonal H`

For a natural number `n` and any function `H : Fin n → Fin n → ℤ` (an arbitrary integer-valued n×n array), `IsSignOrthogonal H` holds exactly when both of these are true:

1. **Every entry is ±1.** For all row indices `i` and column indices `j` in `{0,…,n−1}`, `H i j` is the integer `1` or the integer `−1`.
2. **Distinct rows are orthogonal.** For all ordered pairs of row indices `i, i'` with `i ≠ i'`, the sum over all `j` in `Fin n` of `H i j * H i' j` is exactly `0` in ℤ.

Edge cases and details:
- **n = 0:** `Fin 0` is empty, so both conditions hold vacuously. The unique 0×0 matrix satisfies the predicate.
- **n = 1:** condition 2 is vacuous, so the predicate holds for `[1]` and `[−1]`.
- **No junk values:** everything is computed in ℤ, with no division, no natural-number subtraction and no overflow. `-1` is the genuine integer −1.
- **Only rows are constrained.** Nothing is said about columns. For square ±1 matrices this makes no difference: row orthogonality gives `H Hᵀ = n·I`, which implies `Hᵀ H = n·I`.
- **Ordered pairs are redundant but harmless.** Each unordered pair of rows is checked twice because the sum is symmetric.
- **The diagonal needs no constraint.** A row's inner product with itself is automatically `n`.
- **Docstrings vs. code:** the predicate is exactly the standard definition of a Hadamard matrix of order `n`, including the degenerate orders 0 and 1. The name and docstring don't say "Hadamard"; only `Hypothesis`'s docstring does. That is consistent with the code.

### `Hypothesis`

For every natural number `k` with `k > 0`, there exists an integer matrix indexed by `Fin (4k) × Fin (4k)` that satisfies `IsSignOrthogonal`.

- `4 * k` is ordinary natural-number multiplication, so there are no junk values.
- **k = 0 is excluded,** but the guard changes nothing: k = 0 would hold anyway via the empty 0×0 matrix.
- **Orders 1 and 2 are not mentioned,** even though Hadamard matrices exist there. The statement covers only orders 4, 8, 12, …
- This is a faithful statement of the **Hadamard conjecture**, which is open. The code doesn't claim it is true. It only names the proposition.

### `Result`

For every natural number `n` with `n > 0`, there exists an n×n integer matrix `A` such that:

1. every entry of `A` is `1` or `−1`, and
2. for all ordered pairs of distinct row indices `i ≠ i'`, the integer `|Σⱼ A i j · A i' j|` is at most `3`.

Edge cases and details:
- **n = 0 is excluded,** but it would hold vacuously anyway.
- **n = 1:** there are no distinct rows, so any 1×1 ±1 matrix works.
- **No junk values:** `|·|` is the ordinary absolute value on ℤ, and `≤ 3` is an integer comparison.
- **Parity sharpens the bound.** For ±1 vectors of length `n`, the inner product equals `n − 2d`, where `d` is the number of positions where they differ. So it has the same parity as `n`:
  - For odd `n`, the condition means each off-diagonal inner product is in {−3, −1, 1, 3}.
  - For even `n`, it means each off-diagonal inner product is in {−2, 0, 2}.
- **"Sign matrix"** in the docstring matches the code. Nothing beyond the bound is required: no invertibility, no symmetry, no column conditions.

### How the two relate (not stated in the code)

`Hypothesis` implies `Result`, and the proof is short:

1. Given `n ≥ 1`, let `m = 4⌈n/4⌉`. Then `m ≥ 4`, `m > 0` and `0 ≤ m − n ≤ 3`.
2. `Hypothesis` gives a Hadamard matrix of order `m`. Take its top-left n×n block.
3. Two distinct rows of the full matrix have inner product 0. Over the kept columns, their inner product is therefore minus the sum over the `m − n` dropped columns. That sum has at most 3 terms, each ±1, so its absolute value is at most 3.

This is why the constant is 3. So `Result` is a strictly weaker-looking consequence of the conjecture. Nothing in this code establishes that `Result` is true unconditionally, or that it implies `Hypothesis`.

Referee:
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says what `Result` says and nothing more: every n ≥ 1 has an n×n ±1 matrix whose distinct rows have inner products with |·| ≤ 3. The added remarks are accurate. Parity limits the inner products to {−2, 0, 2} for even n and {±1, ±3} for odd n, and exact orthogonality is possible only when n is 1, 2 or a multiple of 4. The "Why the hypothesis is needed" section doesn't add anything to the formal claim.
- **FROM_WILD.** The hypothesis is used in a trivial way. The proof takes the nearest Hadamard order m = 4⌈n/4⌉ and keeps the top-left n×n block. The triangle inequality over the at most 3 deleted columns then gives the bound. This is a padding/truncation corollary: you pick one instance of the conjecture and lose an additive constant. The conjecture's content is used as a black-box existence statement at one order, and the new step is a single line. I couldn't find an unconditional proof of `Result`, so it may well depend on the conjecture. But it is a weakened restatement of the conjecture, not a consequence that uses its wild content in any real way. Under the rubric ("used only in a trivial, instantiated … way, or a restatement or special case"), the answer is NO.
- **NOVELTY.** Building near-orthogonal or high-determinant ±1 matrices at every order by taking minors or bordering of Hadamard matrices at nearby orders, conditional on the Hadamard conjecture, is a standard technique. Brent and Osborn use it, for example: "on the assumption of the Hadamard conjecture" they derive bounds for all n from Hadamard matrices of nearby order (arXiv 1208.1805). The approximate-Hadamard literature also states its results conditionally on the conjecture (arXiv 2511.14653). I didn't find this exact sentence anywhere, but it is a folklore corollary of a known technique, not a new result. One limit on that: I ran a single web search.
- **Verdict:** not worth keeping. It's a correct but shallow corollary.

Sources:
- [Brent–Osborn, General lower bounds on maximal determinants of binary matrices (arXiv 1208.1805)](https://arxiv.org/pdf/1208.1805)
- [Asymptotically optimal approximate Hadamard matrices (arXiv 2511.14653)](https://arxiv.org/html/2511.14653v1)
- [Lower bounds on maximal determinants via the probabilistic method (arXiv 1211.3248)](https://arxiv.org/pdf/1211.3248)
- [Schur norms / r_n for ±1 matrices (arXiv 2206.02863)](https://web3.arxiv.org/pdf/2206.02863)
