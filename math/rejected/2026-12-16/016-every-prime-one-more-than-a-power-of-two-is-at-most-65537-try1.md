# Every prime one more than a power of two is at most 65537

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [016-every-prime-one-more-than-a-power-of-two-is-at-most-65537-try1.lean](016-every-prime-one-more-than-a-power-of-two-is-at-most-65537-try1.lean)

## Result
Two statements of elementary number theory:

1. For every exponent `k > 16`, the number `2^k + 1` is composite (not prime). So `65537 = 2^16 + 1` is the largest prime of the form `2^k + 1`, over all exponents `k`, not just powers of two.
2. Consequently, for every prime `p > 65537` there is an odd prime `q` dividing `p - 1`. Equivalently: `p - 1` is never a pure power of two beyond `p = 65537`, so the multiplicative group modulo any larger prime always has odd order part greater than 1.

## How it follows from the hypothesis
1. Every nonzero `k` splits as `k = 2^n * m` with `m` odd (proved by strong induction, halving while even).
2. If `m > 1`, put `x = 2^(2^n)`. Then `2^k + 1 = x^m + 1^m`, and oddness of `m` gives `x + 1 ∣ x^m + 1^m`.
3. Primality of `2^k + 1` forces `x + 1 = 1` or `x + 1 = x^m + 1`. The first is impossible since `x ≥ 2`; the second forces `2^n = 2^n * m` by injectivity of `k ↦ 2^k`, hence `m = 1`, contradiction. So the exponent of any prime `2^k + 1` is a power of two: `k = 2^n`.
4. If moreover `k > 16`, then `2^n > 2^4`, so `n > 4`, and the hypothesis says `2^(2^n) + 1` is not prime. This proves part 1.
5. For part 2, suppose a prime `p > 65537` had no odd prime factor of `p - 1`. Then every prime dividing `p - 1` equals 2, and a second strong induction shows `p - 1 = 2^k`.
6. Since `p - 1 > 65536 = 2^16`, monotonicity of `k ↦ 2^k` gives `k > 16`, so `p = 2^k + 1` is composite by part 1, contradicting primality of `p`.

## Why the hypothesis is needed
Part 1 instantiated at `k = 32, 64, 128, ...` asserts compositeness of every Fermat number beyond `F4`, which is exactly the open content of the hypothesis; `reverse` below proves the implication back, so the Result is logically equivalent to it and cannot be proved outright. What the hypothesis alone does not give is the passage from the doubly exponential subsequence to all exponents `k` and to the statement about `p - 1` for arbitrary primes `p`: steps 1 to 3 and 5 are genuine extra arithmetic (Fermat's exponent argument and 2-adic decomposition), and without them the hypothesis says nothing about, say, `2^17 + 1` or about the group structure modulo a large prime.

```lean
/-- `2 ^ k + 1` is composite for every exponent `k > 16` (so `65537` is the largest
prime of the form `2 ^ k + 1`), and hence every prime `p > 65537` has an odd prime
dividing `p - 1`. -/
def Result : Prop :=
  (∀ k : ℕ, 16 < k → ¬ Nat.Prime (2 ^ k + 1)) ∧
  (∀ p : ℕ, Nat.Prime p → 65537 < p → ∃ q : ℕ, Nat.Prime q ∧ q ≠ 2 ∧ q ∣ p - 1)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** Parts 1 and 2 of the English say what the two conjuncts of Result say.
- "65537 is the largest prime of the form 2^k+1" also needs the primality of 65537, which is a trivial known fact not contained in Result.
- The group-theory remark is an immediate rephrasing, since (Z/p)* has order p-1.
- The commentary that the Result "cannot be proved outright" is an overstatement. Equivalence to an open problem shows it is open, not unprovable. This is outside the mathematical claim itself, so it does not change the verdict.

**From wild.** The Result is the hypothesis restated, so the answer is NO.
- It is not a consequence of known mathematics: part 1 at k = 2^n with n > 4 is literally the hypothesis. The author says so and proves the reverse implication.
- For every k > 16 that is not a power of two, part 1 is unconditional. It follows from the classical factorisation x+1 | x^m+1 for odd m. The hypothesis is not needed for 2^17+1, which is divisible by 3.
- For k = 2^n the hypothesis is simply instantiated.
- Part 2 is the contrapositive of part 1. A prime p with no odd prime dividing p-1 has p-1 = 2^k, so p = 2^k+1.
- The "genuine extra arithmetic" is therefore the standard textbook lemma that 2^k+1 prime (k > 0) forces k to be a power of two, plus unique factorisation. The doubly exponential "wild" content passes through unchanged, and no new consequence is drawn from it.

**Novelty.** The ingredients are standard, and the combination is the usual way of stating that F4 is the last Fermat prime. I ran two searches and relied on the result summaries; I did not open the pages individually.
- Search 1: "if 2^k + 1 is prime then k is a power of 2; 65537 largest known prime of the form 2^k+1 Fermat prime". The results state that if 2^k+1 is prime and k > 0, then k is a power of two. They also give 65537 as the largest known Fermat prime, with the existence of others open.
  - https://en.wikipedia.org/wiki/Fermat_number
  - https://en.wikipedia.org/wiki/65,537
  - https://mathworld.wolfram.com/FermatNumber.html
- Search 2: "primes p such that p-1 is a power of 2 are Fermat primes, 'p-1' has no odd prime factor, 65537 last, OEIS A019434 greatest prime factor of p-1". The results list 3, 5, 17, 257, 65537 and report the conjecture that there are no others.
  - https://oeis.org/A019434
  - https://oeis.org/A092506 (from memory, the primes of the form 2^k+1, which is the "all exponents" version)
  - https://mathworld.wolfram.com/FermatPrime.html
- I found no source with the exact "odd prime q dividing p-1 for every p > 65537" wording. It is a one-line rephrasing of the same conjecture, so I do not count it as new.

**Recommendation.** Not worth keeping. It is an equivalent reformulation of the hypothesis through a textbook lemma.
