# If no Fermat number beyond F4 is prime, every prime p whose p - 1 has no odd prime factor is at most 65537

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [016-if-no-fermat-number-beyond-f4-is-prime-every-prime-p-whose-p-try1.lean](016-if-no-fermat-number-beyond-f4-is-prime-every-prime-p-whose-p-try1.lean)

## Result
If the hypothesis holds, then every prime p such that p - 1 has no odd prime factor satisfies p ≤ 65537. Equivalently, the only such primes are 2, 3, 5, 17, 257 and 65537. This is the same as saying that these six are the only primes whose multiplicative group mod p has order a power of 2.

## How it follows from the hypothesis
1. Let p be prime, and suppose every prime factor of p - 1 equals 2. If p = 2, the bound holds.
2. Otherwise p ≥ 3, so p - 1 ≠ 0. A nonzero number whose only prime factor is 2 is a power of 2 (Mathlib's `Nat.eq_prime_pow_of_unique_prime_dvd`). So p - 1 = 2^k.
3. k ≠ 0, because k = 0 would give p = 2. So p = 2^k + 1.
4. If 2^k + 1 is prime with k ≥ 1, then k is itself a power of 2, say k = 2^m (Mathlib's `pow_of_pow_add_prime`). So p = 2^(2^m) + 1 is a prime Fermat number.
5. The hypothesis rules out m > 4. So m ≤ 4, and p is one of 3, 5, 17, 257, 65537. Each of these is at most 65537.

## Why the hypothesis is needed
The result is equivalent to the hypothesis, and the `reverse` theorem below proves the converse. Suppose 2^(2^n) + 1 were prime for some n > 4. Then p - 1 = 2^(2^n), so its only prime factor is 2, and the result would give p ≤ 65537. But p ≥ 2^32 + 1, which is a contradiction. So proving the result outright would mean settling the open question of whether there are more Fermat primes.

```lean
/-- Every prime `p` for which `p - 1` has no odd prime factor is at most `65537`. -/
def Result : Prop :=
  ∀ p : ℕ, Nat.Prime p → (∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q = 2) → p ≤ 65537
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Matching: The English claim says the same thing as the Lean `Result`. Let p be prime and suppose every prime q that divides p−1 equals 2. Then p ≤ 65537. The edge case p = 2 behaves correctly: p−1 = 1 has no prime factors, so the condition holds and 2 ≤ 65537. The English adds nothing beyond the Lean statement.

From the wild part: The answer is NO because Result is just the hypothesis reworded. The writeup itself says the two are equivalent and gives a `reverse` theorem. The only link between them is a classical fact: if 2^k+1 is prime then k is a power of 2. So "p−1 has no odd prime factor" just means "p is a Fermat prime". Saying such primes are ≤ 65537 is the same as saying no Fermat prime F_n with n > 4 exists. Nothing is derived from the hypothesis beyond this change of wording. "These are the only primes where (Z/p)* has 2-power order" is the same textbook equivalence again. Restatements fail this criterion.

Novelty: The fact that 2^k+1 prime forces k = 2^m, so primes with p−1 a power of 2 are exactly the Fermat primes, is classical. The "if true" consequence the proposer lists (constructible odd polygons form a finite list) is a known conditional result. Searched: "prime p with p-1 a power of 2 must be Fermat prime 2^k+1 prime implies k power of 2". It is covered on Wikipedia's Fermat number page and the AoPS wiki.

Verdict: Don't keep it. It is a correct but trivial reformulation of the open problem, not a consequence of it.

Sources:
- [Fermat number – Wikipedia](https://en.wikipedia.org/wiki/Fermat_number)
- [Fermat Primes – AoPS Wiki](https://artofproblemsolving.com/wiki/index.php?title=Fermat_Primes)
- [Primes with two non-zero bits – John D. Cook](https://www.johndcook.com/blog/2023/01/12/two-bit-primes/)
