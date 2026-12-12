# The primes one more than a power of two are exactly 2, 3, 5, 17, 257, 65537

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [016-the-primes-one-more-than-a-power-of-two-are-exactly-2-3-5-17-try1.lean](016-the-primes-one-more-than-a-power-of-two-are-exactly-2-3-5-17-try1.lean)

## Result
Suppose p is a prime and p = 2^k + 1 for some natural number k. Then p is one of 2, 3, 5, 17, 257 or 65537. In other words, these six are the only primes p for which p − 1 is a power of 2.

## How it follows from the hypothesis
1. Write p = 2^k + 1. If k = 0, then p = 2.
2. If k > 0, apply Mathlib's `pow_of_pow_add_prime`. It says that when a > 1, n ≠ 0 and a^n + 1 is prime, n must be a power of 2. So k = 2^m and p = 2^(2^m) + 1 is a Fermat number.
3. The hypothesis says 2^(2^m) + 1 is not prime when m > 4. Since p is prime, m ≤ 4.
4. Checking m = 0, 1, 2, 3, 4 gives p = 3, 5, 17, 257, 65537.

## Why the hypothesis is needed
The result says no prime of the form 2^k + 1 is larger than 65537. That covers every k, not only powers of 2, so it is stronger-looking than the hypothesis. In fact it implies the hypothesis back. For n > 4, the number 2^(2^n) + 1 has the form 2^k + 1 and is at least 2^32 + 1, which is bigger than 65537, so it cannot be prime. The theorem `reverse` proves this. The result is therefore equivalent to the open question of whether F4 is the last Fermat prime, and proving it without the hypothesis would settle that question.

```lean
/-- Every prime of the form `2^k + 1` is one of `2, 3, 5, 17, 257, 65537`. -/
def Result : Prop :=
  ∀ p k : ℕ, Nat.Prime p → p = 2 ^ k + 1 →
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 17 ∨ p = 257 ∨ p = 65537
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The "## Result" paragraph matches the Lean statement. The headline does not. It says the primes of the form 2^k+1 "are exactly" 2, 3, 5, 17, 257, 65537. That adds the converse, that each of the six is prime and has this form. The converse is true and easy, but `Result` only says a prime of this form is one of the six. So the English claims more than `Result`, and under the "no more" rule this is NO.
- **FROM_WILD:** `Result` is the hypothesis said again. The write-up proves this itself: its theorem `reverse` shows `Result → Hypothesis`. The only thing added is the classical fact that if 2^k+1 is prime then k is a power of 2. Mathlib already has this as `pow_of_pow_add_prime`, and it is an exercise-level result. Checking m = 0..4 is just evaluating numbers. So `Result` is the open conjecture "F4 is the last Fermat prime" plus a known lemma, which makes it a restatement. Nothing new comes from the hypothesis.
- **NOVELTY:** Two things are standard: that primes of the form 2^k+1 must be Fermat primes, and that the only known ones are 3, 5, 17, 257, 65537. It follows directly that "no Fermat primes after F4" is the same as "no primes 2^k+1 above 65537". Search: "primes of the form 2^k+1 are Fermat primes, k must be a power of 2…". Sources: [Wikipedia: Fermat number](https://en.wikipedia.org/wiki/Fermat_number), [MathWorld: Fermat Prime](https://mathworld.wolfram.com/FermatPrime.html), [MathWorld: Fermat Number](https://mathworld.wolfram.com/FermatNumber.html), [OEIS wiki: Fermat primes](https://oeis.org/wiki/Fermat_primes), [AoPS: Fermat Primes](https://artofproblemsolving.com/wiki/index.php?title=Fermat_Primes).
- **Verdict:** Not worth keeping. It is the conjecture reworded, with a textbook lemma attached.
