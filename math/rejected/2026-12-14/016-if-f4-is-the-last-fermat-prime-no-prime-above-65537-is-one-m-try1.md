# If F4 is the last Fermat prime, no prime above 65537 is one more than a power of two

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [016-if-f4-is-the-last-fermat-prime-no-prime-above-65537-is-one-m-try1.lean](016-if-f4-is-the-last-fermat-prime-no-prime-above-65537-is-one-m-try1.lean)

## Result
Every prime p of the form p = 2^m + 1 (that is, every prime for which p − 1 is a power of two) satisfies p ≤ 65537. So the only such primes are 2, 3, 5, 17, 257 and 65537. Equivalently, if 2^m + 1 is prime then m ≤ 16.

## How it follows from the hypothesis
1. Let p be prime with p = 2^m + 1.
2. If m = 0, then p = 2 ≤ 65537.
3. If m > 0, Mathlib's `Nat.pow_of_pow_add_prime` applies: when a > 1, n ≠ 0 and a^n + 1 is prime, n is a power of two. So m = 2^k for some k, and p = 2^(2^k) + 1 is a Fermat number.
4. If k > 4, the Hypothesis says p is not prime, which is a contradiction.
5. So k ≤ 4. Then 2^k ≤ 16 and 2^(2^k) ≤ 2^16 = 65536, which gives p ≤ 65537.
6. Converse: assume the Result. If n > 4 and 2^(2^n) + 1 were prime, the Result would give 2^(2^n) + 1 ≤ 65537. But 2^n ≥ 32, so 2^(2^n) ≥ 2^32, which is a contradiction. So the Result is equivalent to the Hypothesis.

## Why the hypothesis is needed
The Result covers every exponent m, not only powers of two. The reduction in step 3 turns it into a statement about Fermat numbers, and the `reverse` theorem shows the Result implies the Hypothesis. A direct proof of the Result would therefore settle the open question of whether any Fermat prime exists beyond F4.

```lean
/-- Every prime that is one more than a power of two is at most 65537. -/
def Result : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∀ m : ℕ, p = 2 ^ m + 1 → p ≤ 65537
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English claim, "no prime above 65537 is one more than a power of two", says exactly what `Result` says, no more. The writeup's added gloss that m ≤ 16 is also correct.

The Result is the hypothesis restated, not a consequence of it. One classical fact connects the two: if 2^m + 1 is prime and m > 0, then m is a power of two (Mathlib's `Nat.pow_of_pow_add_prime`). That fact is old and standard, and it is the only extra content in the Result. The writeup's own converse (step 6) shows Result ⇔ Hypothesis. So the hypothesis is used as a reformulation and not as a tool that leads somewhere new. "The only primes of the form 2^m + 1 are 2, 3, 5, 17, 257 and 65537" is the usual way people state the conjecture that F4 is the last Fermat prime. Under the rule "answer NO if it is a restatement", FROM_WILD is NO.

The Result is not a new consequence either. Wikipedia and MathWorld both state the reduction from 2^k + 1 primes to Fermat primes. They also list the known primes, F0 through F4, and note that whether any more exist is an open question. The writeup's "If true" line, that the constructible odd-sided polygons form a finite list, is the more interesting consequence, and it is also classical (Gauss–Wantzel). Verdict: not worth keeping.

Search: "prime of form 2^n+1 then n is a power of two Fermat prime only known 3 5 17 257 65537".

Sources:
- [Wikipedia: Fermat number](https://en.wikipedia.org/wiki/Fermat_number)
- [Wikipedia: Fermat prime](https://en.Wikipedia.com/wiki/Fermat_prime)
- [MathWorld: Fermat Prime](https://mathworld.wolfram.com/FermatPrime.html)
- [MathWorld: Fermat Number](https://mathworld.wolfram.com/FermatNumber.html)
- [OEIS wiki: Fermat primes](https://oeis.org/wiki/Fermat_primes)
