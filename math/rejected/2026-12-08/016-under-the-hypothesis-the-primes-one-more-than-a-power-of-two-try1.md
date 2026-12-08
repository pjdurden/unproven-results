# Under the hypothesis, the primes one more than a power of two are exactly 2, 3, 5, 17, 257, 65537

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [016-under-the-hypothesis-the-primes-one-more-than-a-power-of-two-try1.lean](016-under-the-hypothesis-the-primes-one-more-than-a-power-of-two-try1.lean)

## Result
For every natural number k, 2^k + 1 is prime if and only if k is one of 0, 1, 2, 4, 8, 16. So the only primes that are one more than a power of two are 2, 3, 5, 17, 257 and 65537.

## How it follows from the hypothesis
1. Suppose 2^k + 1 is prime. If k = 0, then k is in the list.
2. If k > 0, Mathlib's `pow_of_pow_add_prime` says the exponent of a prime of the form a^k + 1 with a > 1 must be a power of two. So k = 2^m for some m.
3. If m > 4, then 2^(2^m) + 1 is a Fermat number past F4. The hypothesis says it is not prime, which contradicts the assumption.
4. So m ≤ 4. Checking the five cases m = 0, ..., 4 gives k ∈ {1, 2, 4, 8, 16}.
5. In the other direction, 2^k + 1 for k ∈ {0, 1, 2, 4, 8, 16} is 2, 3, 5, 17, 257 or 65537. `norm_num` proves each of these is prime.

## Why the hypothesis is needed
The Result implies the Hypothesis, and this is proved below as `reverse`. If n > 4 and 2^(2^n) + 1 were prime, the Result would put 2^n in {0, 1, 2, 4, 8, 16}. But 2^n ≥ 32. So the Result is equivalent to the open conjecture, and proving it without the hypothesis would settle that conjecture.

```lean
/-- The primes of the form `2^k + 1` are exactly those with `k ∈ {0,1,2,4,8,16}`,
i.e. the primes 2, 3, 5, 17, 257, 65537. -/
def Result : Prop :=
  ∀ k : ℕ, Nat.Prime (2 ^ k + 1) ↔ k ∈ ({0, 1, 2, 4, 8, 16} : Finset ℕ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English text says exactly what Result says. It covers all k, correctly includes k = 0 (the prime 2), and claims nothing extra. The proof itself admits the problem: Result and Hypothesis are equivalent, and `reverse` proves it. The only extra step is the textbook fact that if 2^k+1 is prime then k = 0 or k is a power of two. It is already in Mathlib as `pow_of_pow_add_prime`. The other direction is the five F0–F4 cases plus norm_num. So the Result just restates "F4 is the last Fermat prime" in the usual "primes of the form 2^k+1" wording. Lean makes no use of the conjecture beyond repackaging it, so the hypothesis is not doing real mathematical work. The reformulation is standard. Wikipedia, AoPS and MathWorld all say that a prime 2^k+1 must have k a power of two, which makes it a Fermat prime, and that the only known ones are 3, 5, 17, 257 and 65537. OEIS also lists 2 when k = 0 is allowed. Search: "primes of the form 2^k+1 must be Fermat primes k power of two". Not worth keeping.

Sources:
- [Wikipedia: Fermat number](https://en.wikipedia.org/wiki/Fermat_number)
- [AoPS: Fermat Primes](https://artofproblemsolving.com/wiki/index.php?title=Fermat_Primes)
- [OEIS wiki: Fermat primes](https://oeis.org/wiki/Fermat_primes)
- [MathWorld: Fermat Prime](https://mathworld.wolfram.com/FermatPrime.html)
- [HandWiki: Fermat number](https://handwiki.org/wiki/Fermat_number)
