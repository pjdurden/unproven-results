# Every odd prime of the form 2^k + 1 divides 2^32 − 1

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [016-every-odd-prime-of-the-form-2-k-1-divides-2-32-1-try1.lean](016-every-odd-prime-of-the-form-2-k-1-divides-2-32-1-try1.lean)

## Result

If 2^k + 1 is prime for some k ≥ 1, then 2^k + 1 divides 2^32 − 1 = 4294967295.

So every odd prime one more than a power of two is a factor of one fixed 32-bit number. Conversely, the only such primes are the factors 3, 5, 17, 257 and 65537 of 2^32 − 1 = 3 · 5 · 17 · 257 · 65537.

## How it follows from the hypothesis

1. Let 2^k + 1 be prime with k ≥ 1. If k had an odd factor d > 1, with k = d·e, then 2^e + 1 would be a proper divisor of 2^k + 1. So k = 2^m for some m. Mathlib proves this as `Nat.pow_of_pow_add_prime`.
2. Now 2^(2^m) + 1 is a prime Fermat number. By the Hypothesis, m cannot be greater than 4, so m ≤ 4.
3. For each m in {0, 1, 2, 3, 4}, a direct computation shows that F_m = 3, 5, 17, 257 or 65537 divides 2^32 − 1. These are the factors of the telescoping product F_0 F_1 F_2 F_3 F_4 = 2^32 − 1.

## Why the hypothesis is needed

Without the Hypothesis, nothing rules out a prime F_n with n ≥ 5. Such a prime would be of the form 2^k + 1 and greater than 2^32 − 1, so it could not divide 2^32 − 1. The Result is in fact equivalent to the Hypothesis. If F_n were prime for some n > 4, the Result would make F_n divide 2^32 − 1, but F_n > 2^32 − 1 > 0. The `reverse` theorem below proves this.

```lean
/-- Every odd prime that is one more than a power of two divides `2^32 - 1`. -/
def Result : Prop :=
  ∀ k : ℕ, 0 < k → Nat.Prime (2 ^ k + 1) → (2 ^ k + 1) ∣ 2 ^ 32 - 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Reject this one.

**MATCH:** The Lean `Result` says: for k > 0, if 2^k + 1 is prime then 2^k + 1 divides 2^32 − 1. The English headline says the same thing. The extra "conversely" sentence (the only such primes are 3, 5, 17, 257, 65537) follows from Result plus the factorisation 2^32 − 1 = 3·5·17·257·65537, so it doesn't claim more.

**FROM_WILD:** No. Result is the Hypothesis written a different way. The note itself proves the reverse direction: if some F_n with n > 4 were prime, Result would make it divide 2^32 − 1, but F_n is larger than 2^32 − 1. The forward direction uses only standard facts: Mathlib's `Nat.pow_of_pow_add_prime` (if 2^k + 1 is prime, k is a power of two) and the product identity F_0⋯F_4 = F_5 − 2 = 2^32 − 1. All Result adds is "the list of Fermat primes is {F_0,…,F_4}", phrased as a divisibility. The hypothesis is used in full, but only to restate itself, so nothing new comes out.

**NOVELTY:** The reformulation is standard. Wikipedia's Fermat number page gives the product identity F_0⋯F_{n−1} = F_n − 2 and the five known Fermat primes. OEIS A045544 relates this to the divisors of 2^32 − 1, with equality if there are only five Fermat primes. I searched for "Fermat primes product F0…F4 = 2^32−1, only Fermat primes divide 2^32−1". The idea "every Fermat prime divides 2^32 − 1 ⇔ F4 is the last" is folklore and adds nothing to what the hypothesis already says. Not worth keeping.

Sources:
- [Fermat number – Wikipedia](https://en.wikipedia.org/wiki/Fermat_number)
- [OEIS A045544](https://oeis.org/A045544)
- [Constructible polygons – OEIS wiki](https://oeis.org/wiki/Constructible_polygons)
- [Fermat Numbers – Millersville](https://sites.millersville.edu/bikenaga/number-theory/fermat-numbers/fermat-numbers.html)
