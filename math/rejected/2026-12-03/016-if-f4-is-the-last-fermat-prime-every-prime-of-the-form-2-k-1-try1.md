# If F4 is the last Fermat prime, every prime of the form 2^k + 1 is one of 2, 3, 5, 17, 257, 65537

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [016-if-f4-is-the-last-fermat-prime-every-prime-of-the-form-2-k-1-try1.lean](016-if-f4-is-the-last-fermat-prime-every-prime-of-the-form-2-k-1-try1.lean)

## Result
Every prime that is one more than a power of two (any exponent, not only exponents that are powers of two) is one of 2, 3, 5, 17, 257 or 65537. So there are exactly six primes p for which p − 1 is a power of 2. The same fact means that the primes p whose multiplicative group mod p has order a power of two form a finite, explicit list.

## How it follows from the hypothesis
1. Let p be prime with p = 2^k + 1.
2. If k = 0, then p = 2, which is on the list.
3. If k ≠ 0, Mathlib's `pow_of_pow_add_prime` (if a^n + 1 is prime with a > 1 and n ≠ 0, then n is a power of 2) gives k = 2^m for some m. So p = 2^(2^m) + 1 is a Fermat number.
4. Suppose m > 4. Then the hypothesis says 2^(2^m) + 1 is not prime, which contradicts step 1. So m ≤ 4.
5. Checking m = 0, 1, 2, 3, 4 gives p = 3, 5, 17, 257, 65537.

The converse also holds, so the Result is equivalent to the Hypothesis. If 2^(2^n) + 1 were prime for some n > 4, it would be a prime of the form 2^k + 1 with value at least 2^32 + 1. That is larger than every number on the list, which contradicts the Result.

## Why the hypothesis is needed
Step 3 only reduces primes of the form 2^k + 1 to Fermat primes. It says nothing about which Fermat numbers are prime. A prime 2^(2^m) + 1 with m > 4 would be a seventh prime of the form 2^k + 1 and would break the Result. Ruling that out is the open Fermat prime problem itself. The `reverse` theorem proves the Result implies the Hypothesis, so the Result cannot be proved without settling that problem.

```lean
/-- The only primes that are one more than a power of two are 2, 3, 5, 17, 257, 65537. -/
def Result : Prop :=
  ∀ p : ℕ, Nat.Prime p → (∃ k : ℕ, p = 2 ^ k + 1) →
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 17 ∨ p = 257 ∨ p = 65537
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: This isn't worth keeping. The Result is the Hypothesis said in different words. The proof admits this itself: it proves the converse (`reverse`), so the two statements are equivalent. The only link between them is the textbook fact that if 2^k + 1 is prime then k = 0 or k is a power of 2. That fact is in Mathlib as `pow_of_pow_add_prime`. After that step the proof just applies the hypothesis to the exponent m, and checking m = 0 through 4 is a finite calculation. The hypothesis isn't used to reach a new conclusion. The Result is the hypothesis, with the trivial extra case p = 2 (k = 0) added.

On MATCH: the English says the same as the Lean Result. It names the six primes 2, 3, 5, 17, 257 and 65537, and it includes 2 by taking k = 0. Its line about the multiplicative group mod p having order a power of two is the same statement, since that order is p − 1. So the English doesn't claim more than the Lean.

On NOVELTY: this is standard. Wikipedia's Fermat number page says Fermat primes are the only primes of the form 2^k + 1 and lists F0 to F4 as the only known ones. So "F4 is the last Fermat prime" is generally understood to mean "the only primes of the form 2^k + 1 are 2, 3, 5, 17, 257 and 65537." The proof that k must be a power of 2 is the usual factorisation trick: if k has an odd factor b > 1, then 2^a + 1 divides 2^(ab) + 1.

Search: "if 2^k+1 is prime then k is a power of 2 Fermat prime".

Sources:
- [Fermat number (Wikipedia)](https://en.wikipedia.org/wiki/Fermat_number)
- [Fermat Primes (AoPS wiki)](https://artofproblemsolving.com/wiki/index.php?title=Fermat_Primes)
- [LibreTexts 6.3: Fermat Primes, Mersenne Primes](https://math.libretexts.org/Courses/Mount_Royal_University/Higher_Arithmetic/6%3A_Prime_numbers/6.3%3A_Fermat_Primes%2C_Mersenne_Primes_and_Primes_of_the_form_%5C(ax_b%5C))
- [Primes with two non-zero bits (John D. Cook)](https://www.johndcook.com/blog/2023/01/12/two-bit-primes/)
