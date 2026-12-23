# Hypothesis H implies Polignac's conjecture: every even number is a gap between infinitely many prime pairs

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-polignac-s-conjecture-every-even-number-try1.lean](007-hypothesis-h-implies-polignac-s-conjecture-every-even-number-try1.lean)

## Result
For every even natural number k, there are infinitely many primes p such that p + k is also prime.

This is Polignac's conjecture, stated here without requiring the primes to be consecutive. The case k = 2 is the twin prime conjecture. The result covers every even k at once: 4 (cousin primes), 6 (sexy primes), 1000, and so on.

## How it follows from the hypothesis
1. Fix an even k. If k = 0, the statement just says there are infinitely many primes, which Mathlib already has (`Nat.infinite_setOf_prime`).
2. If k > 0, take S = {X, X + k} in ℤ[X]. These are two different polynomials: evaluating both at 0 gives 0 and k.
3. Both are irreducible, because each has the form X − c (for c = 0 and c = −k), and both have leading coefficient 1.
4. No prime is a fixed divisor of the product X(X + k). Take a prime p.
   - If p does not divide 1 + k, then n = 1 gives the value 1 + k, which p does not divide.
   - If p divides 1 + k, use n = 2, which gives 2(2 + k). If p divided this, then p would divide 2 or 2 + k.
     - If p divides 2 + k, then p divides (2 + k) − (1 + k) = 1, which is impossible.
     - If p divides 2, then p = 2. That would make 1 + k even, which contradicts k being even.
5. Hypothesis H now gives infinitely many n for which both n and n + k are prime in ℤ. Through `Nat.prime_iff_prime_int`, n and n + k are prime natural numbers. So the target set contains an infinite set and is itself infinite.

## Why the hypothesis is needed
Polignac's conjecture is open for every single even k ≥ 2, including k = 2 (twin primes). The best unconditional result, from the Zhang and Maynard–Tao line of work, is that some gap no larger than 246 occurs infinitely often. That result does not say which gap, and Mathlib does not contain it. No known method gives infinitely many prime pairs with one prescribed difference. The only source of the prime pairs here is Hypothesis H applied to the pair {X, X + k}. The work in the derivation is checking, uniformly in k, that this pair meets the irreducibility and no-fixed-prime-divisor conditions.

```lean
/-- Polignac's conjecture (non-consecutive form): every even number is the difference of
infinitely many pairs of primes. -/
def Result : Prop :=
  ∀ k : ℕ, Even k → Set.Infinite {p : ℕ | p.Prime ∧ (p + k).Prime}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The Result says that for every even k, infinitely many primes p have p+k prime. The English body says exactly this and explicitly does not require the primes to be consecutive. The headline word "gap" could suggest consecutive primes, but the body rules that reading out. The k=0 case is trivially true in both the Lean and the English. The only inaccuracy is in the "why needed" section: it puts the Polymath bound at ≤246 as the best unconditional result. That is commentary and doesn't affect what the Result says.
- **From the wild part:** The derivation applies H to the pair {X, X+k}. That is a direct special case: H restricted to two linear polynomials, i.e. the k=2 case of Dickson's conjecture. The only real work is checking the side conditions. Irreducibility is trivial for linear polynomials, and the fixed-divisor check is a parity argument. The hypothesis is used in an instantiated way, and the Result is a textbook special case of it. By the stated rule (special case or instantiation means NO), FROM_WILD is NO.
- **Novelty:** This is the standard example of what H implies. Wikipedia derives twin primes from H using x and x+2, and the general-k version is the same argument. Searches showed that the literature states "Polignac's conjecture follows from Schinzel's hypothesis H." The hypothesis entry itself even lists twin primes as a known conditional result.
- **Verdict:** Not worth keeping. It is a correct but trivial instantiation of a well-known implication.

Sources:
- [Schinzel's hypothesis H – Wikipedia](https://en.wikipedia.org/wiki/Schinzel%27s_hypothesis_H)
- [Polignac's conjecture – Wikipedia](https://Www.wikipedia.org/wiki/Polignac%27s_conjecture)
- [On a Weakened Form of Polignac Conjecture (arXiv:0904.2525)](https://arxiv.org/pdf/0904.2525)
- [Prime and coprime values of polynomials (arXiv:2002.02292)](https://arxiv.org/pdf/2002.02292)
- [Conjectures on representations involving primes (arXiv:1211.1588)](https://arxiv.org/pdf/1211.1588)
