# Hypothesis H implies infinitely many composite Mersenne numbers with prime exponent

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-infinitely-many-composite-mersenne-numb-try2.lean](007-hypothesis-h-implies-infinitely-many-composite-mersenne-numb-try2.lean)

## Result
There are infinitely many primes p for which the Mersenne number 2^p − 1 is composite.

This is open without the hypothesis. Nobody has proved either that infinitely many Mersenne numbers with prime exponent are composite or that infinitely many are prime.

## How it follows from the hypothesis
1. Take the two linear polynomials f_A = 4X + 3 and f_B = 8X + 7. Note that f_B(n) = 2·f_A(n) + 1.
2. Both polynomials are irreducible in ℤ[X]. Suppose a linear polynomial aX + b with a ≠ 0 factors as u·v, and every common divisor of a and b is a unit. Comparing degrees, one factor is a constant c. Comparing the coefficients of X^1 and X^0 shows that c divides both a and b, so c is a unit. The condition on a and b holds here because 4 − 3 = 1 and 8 − 7 = 1. Both leading coefficients, 4 and 8, are positive.
3. The product has no fixed prime divisor. At n = 0 it equals 21, and at n = 2 it equals 253. Since 253 − 12·21 = 1, no prime divides both values.
4. Hypothesis H therefore gives infinitely many n for which p = 4n + 3 and q = 2p + 1 = 8n + 7 are both prime. We take such an n above any given bound, so n ≥ 1.
5. Since q ≡ 7 (mod 8), the second supplementary law shows that 2 is a square mod q. Euler's criterion then gives 2^((q−1)/2) = 2^p ≡ 1 (mod q), so q divides 2^p − 1.
6. From n ≥ 1 we get p ≥ 7. An induction shows 2^p ≥ 2p + 3, so 1 < q < 2^p − 1. So q is a proper divisor, and 2^p − 1 is composite.
7. Different values of n give different primes p = 4n + 3, so the set of such p is unbounded and therefore infinite.

## Why the hypothesis is needed
It is an open problem whether infinitely many Mersenne numbers 2^p − 1 with p prime are composite. The argument needs an endless supply of Sophie Germain pairs (p, 2p + 1) with p ≡ 3 (mod 4). Hypothesis H, applied to the pair 4X + 3 and 8X + 7, supplies them. The rest of the proof (the supplementary law for 2, Euler's criterion and a size bound) turns each such pair into a proper factor 2p + 1 of 2^p − 1.

```lean
/-- There are infinitely many primes `p` for which the Mersenne number `2 ^ p - 1` is
not prime. -/
def Result : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ ¬ (2 ^ p - 1).Prime}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim says there are infinitely many primes p with 2^p − 1 composite. That is exactly `Set.Infinite {p | p.Prime ∧ ¬(2^p − 1).Prime}`, no more and no less. The ℕ subtraction in the Lean statement is harmless because 2^p ≥ 1.
- **From the wild part:** Nobody has proved this unconditionally, so the result really does depend on the hypothesis. The hypothesis supplies the one hard input: infinitely many prime pairs (p, 2p+1) with p ≡ 3 mod 4. Nothing else in the proof can provide that. Everything else is classical, namely Euler's criterion, the supplementary law for 2 and a size bound. The proof only uses Hypothesis H for one pair of linear polynomials, which is the Dickson / Sophie Germain case and much weaker than full H. That is a real use of the open content, not decoration, so I answered YES. A stricter referee could still mark it down as a special-case instantiation.
- **Novelty:** This is classical and well known. Euler stated in 1750, and Lagrange proved in 1775, that if p ≡ 3 (mod 4) and 2p+1 is prime, then 2p+1 divides 2^p − 1. Wikipedia's Mersenne prime article says the infinitude of composite Mersenne numbers with prime exponent would follow from the infinitude of Sophie Germain primes ≡ 3 mod 4. The Safe and Sophie Germain primes article calls Euler's criterion the first known way to show a prime-index Mersenne number is composite. Caldwell's page gives the proof. So this is a textbook corollary written up formally, not a new result.
- **Verdict:** The formalization is correct and the hypothesis matters, but there is nothing new. It is only worth keeping as a Lean exercise.

Sources:
- [Mersenne prime (Wikipedia)](https://en.wikipedia.org/wiki/Mersenne_prime)
- [Safe and Sophie Germain primes (Wikipedia)](https://en.wikipedia.org/wiki/Safe_and_Sophie_Germain_primes)
- [Euler and Lagrange on Mersenne Divisors (Caldwell, Prime Pages)](https://t5k.org/notes/proofs/MerDiv2.html)
- [Sophie Germain prime glossary (Prime Pages)](https://t5k.org/glossary/xpage/SophieGermainPrime.html)
