# If F4 is the last Fermat prime, then 2, 3, 5, 17, 257, 65537 are the only primes one more than a power of two

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [016-if-f4-is-the-last-fermat-prime-then-2-3-5-17-257-65537-are-t-try1.lean](016-if-f4-is-the-last-fermat-prime-then-2-3-5-17-257-65537-are-t-try1.lean)

## Result
Suppose a prime p has the form p = 2^k + 1, where k is any natural number. Then p is one of 2, 3, 5, 17, 257 or 65537. So exactly six primes sit one above a power of two. Equivalently, these six are the only primes p for which p − 1 is a power of 2.

## How it follows from the hypothesis
1. Let p = 2^k + 1 be prime. If k = 0, then p = 2.
2. If k ≠ 0, Mathlib's `pow_of_pow_add_prime` applies with a = 2. If a^k + 1 is prime, then k must itself be a power of two. So k = 2^m for some m, and p = 2^(2^m) + 1.
3. The hypothesis says 2^(2^m) + 1 is not prime when m > 4. Since p is prime, m ≤ 4.
4. Check the cases m = 0, 1, 2, 3, 4. They give p = 3, 5, 17, 257, 65537.
5. The converse also holds, so the Result is equivalent to the hypothesis. Take n > 4. Then 2^(2^n) + 1 ≥ 2^32 + 1, which is larger than every number on the list. So if it were prime, the Result would be contradicted.

## Why the hypothesis is needed
The Result asks about every exponent k, not only the exponents 2^n. Step 2 reduces it to Fermat numbers, and step 5 shows it implies the hypothesis back. So proving the Result outright would settle whether F4 is the last Fermat prime, which is an open problem. Without the hypothesis, no argument can rule out a seventh prime of the form 2^k + 1.

```lean
/-- The only primes of the form `2^k + 1` are 2, 3, 5, 17, 257, 65537. -/
def Result : Prop :=
  ∀ p k : ℕ, Nat.Prime p → p = 2 ^ k + 1 →
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 17 ∨ p = 257 ∨ p = 65537
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Verdict: not worth keeping. It is the hypothesis said again in slightly different words.**

- **Match.** The English says the same thing as the Lean `Result`. It also says "exactly six primes." That is slightly more than the Lean states, but it is trivially true, because 2, 3, 5, 17, 257 and 65537 are known primes. The k = 0 case correctly gives 2 = 2^0 + 1.
- **From the wild part.** The write-up admits in step 5 that the Result is equivalent to the hypothesis. To get from one to the other you only need two things:
  - the textbook fact that if 2^k + 1 is prime and k > 0, then k is a power of two (Mathlib's `pow_of_pow_add_prime`);
  - a check of the five cases m = 0 to 4.

  So the Result is just "F4 is the last Fermat prime" with the trivial prime 2 added. The proof doesn't need anything specific about Fermat numbers beyond that standard reduction. Under the rule against restatements, the answer is NO.
- **Novelty.** The reduction from 2^k + 1 to Fermat numbers is standard. It appears in the Wikipedia article and in the Encyclopedia of Math, and "primes of the form 2^k + 1 are exactly 2 and the Fermat primes" is folklore. With the hypothesis assumed, the Result is the well-known statement that the only primes of this form are 2 plus the five known Fermat primes. Nothing new is added.
- **Search used:** "primes of the form 2^k+1 must be Fermat primes k power of two."

Sources:
- [Fermat number (Wikipedia)](https://en.wikipedia.org/wiki/Fermat_number)
- [Fermat prime (Encyclopedia of Math)](https://encyclopediaofmath.org/wiki/Fermat_prime)
- [Fermat Primes (AoPS wiki)](https://artofproblemsolving.com/wiki/index.php?title=Fermat_Primes)
- [nLab: Fermat number](https://ncatlab.org/nlab/show/Fermat+prime)
