# The only primes one more than a power of two would be 2, 3, 5, 17, 257, 65537

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [016-the-only-primes-one-more-than-a-power-of-two-would-be-2-3-5-try1.lean](016-the-only-primes-one-more-than-a-power-of-two-would-be-2-3-5-try1.lean)

## Result
Suppose 2^(2^n) + 1 is composite for every n > 4. Then a number p is a prime of the form 2^k + 1 exactly when p is one of 2, 3, 5, 17, 257, 65537. Put another way, the primes p for which p − 1 is a power of two make up exactly this list of six numbers. The search over every exponent k, not just powers of two, ends there.

## How it follows from the hypothesis
1. Take a prime p = 2^k + 1. If k = 0, then p = 2.
2. If k ≠ 0, Mathlib's `pow_of_pow_add_prime` applies: if a > 1 and a^k + 1 is prime, then k is a power of two. So k = 2^m for some m, and p = 2^(2^m) + 1.
3. If m > 4, the hypothesis says p is not prime, which is a contradiction. So m ≤ 4.
4. Checking m = 0, 1, 2, 3, 4 gives p = 3, 5, 17, 257, 65537. So p is in the list.
5. In the other direction, each number in the list is prime (`norm_num`), and each is 2^k + 1 for k = 0, 1, 2, 4, 8, 16.

## Why the hypothesis is needed
The Result also implies the Hypothesis (`reverse` below). Take n > 4. If 2^(2^n) + 1 were prime, it would have the form 2^k + 1 with k = 2^n. The Result would then put it on the list, so it would be at most 65537. But 2^n ≥ 32, so 2^(2^n) + 1 > 2^32. The two statements are therefore equivalent. Proving the Result without the hypothesis would settle the open question of whether F4 is the last Fermat prime.

```lean
/-- The primes that exceed a power of two by exactly one are precisely
2, 3, 5, 17, 257 and 65537. -/
def Result : Prop :=
  ∀ p : ℕ, (Nat.Prime p ∧ ∃ k : ℕ, p = 2 ^ k + 1) ↔
    p ∈ ({2, 3, 5, 17, 257, 65537} : Finset ℕ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- MATCH: The English matches Result exactly: the primes of the form 2^k+1 are exactly {2, 3, 5, 17, 257, 65537}, in both directions. It covers k = 0 (giving 2) and doesn't claim anything Result doesn't.
- FROM_WILD: The write-up admits that Result and Hypothesis are equivalent. That makes this a restatement. A classical fact says that if 2^k+1 is prime then k = 0 or k is a power of two (the `pow_of_pow_add_prime` step). With that fact, "the primes of the form 2^k+1 are 2 plus the Fermat primes" is textbook. So Result just says "the Fermat primes are exactly F0 through F4", with 2 added from k = 0. That is the Hypothesis with a known lemma and a finite check added. The hypothesis does real work in the proof, but the conclusion is the same open conjecture rewritten, so nothing new is gained. Not worth keeping.
- NOVELTY: Wikipedia and MathWorld both state that a prime 2^k+1 forces k to be a power of two, so such primes are Fermat primes. They list 3, 5, 17, 257 and 65537 as the only known ones and say heuristics suggest F4 is the last. The equivalence is standard and well known. Search: "primes of the form 2^k+1 k must be power of two Fermat primes only known 3 5 17 257 65537".
  - [Fermat number – Wikipedia](https://en.wikipedia.org/wiki/Fermat_number)
  - [Fermat Prime – MathWorld](https://mathworld.wolfram.com/FermatPrime.html)
  - [Fermat Number – MathWorld](https://mathworld.wolfram.com/FermatNumber.html)
  - [Fermat primes – OEIS wiki](https://oeis.org/wiki/Fermat_primes)
