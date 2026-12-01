# Hypothesis H implies Polignac's conjecture: every even number is a gap between consecutive-in-pattern primes infinitely often

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-polignac-s-conjecture-every-even-number-try1.lean](007-hypothesis-h-implies-polignac-s-conjecture-every-even-number-try1.lean)

## Result
For every positive integer k, there are infinitely many primes p such that p + 2k is also prime. Put differently, every even number occurs infinitely often as the difference of two primes. This is Polignac's conjecture in its "difference" form, and it is open for every single value of k. Twin primes is the case k = 1. Here all even gaps are covered at once.

## How it follows from the hypothesis
1. Fix k ≥ 1 and take the two polynomials f₁ = X + C 0 and f₂ = X + C(2k) in ℤ[X]. Both are monic of degree 1, so both are irreducible in ℤ[X] and have leading coefficient 1 > 0. They are different polynomials, because evaluating at 0 gives 0 and 2k, and 2k ≠ 0.
2. The product f₁·f₂ has no fixed prime divisor. Take a prime p. Its integer image is prime in ℤ, so if it divides a product value it divides one of the two factors.
   - If p does not divide 1 + 2k, take n = 1. The product value is 1·(1 + 2k). The prime p cannot divide 1, and it does not divide 1 + 2k by assumption.
   - If p does divide 1 + 2k, take n = -1. The product value is (-1)·(-1 + 2k). The prime p cannot divide -1. If p divided -1 + 2k, it would also divide the difference (1 + 2k) - (-1 + 2k) = 2. That forces p = 2, and 2 cannot divide the odd number 1 + 2k.
3. Hypothesis H now gives infinitely many natural numbers n at which n + 0 and n + 2k are both positive integer primes.
4. Each such n is a natural prime, and so is n + 2k, because the cast of n + 2k into ℤ is (n : ℤ) + 2k and `Nat.prime_iff_prime_int` converts between the two notions of prime. So the infinite set from step 3 sits inside {p | p prime and p + 2k prime}, which must therefore be infinite.

## Why the hypothesis is needed
No value of k has an unconditional proof of this statement. Zhang, Maynard and Polymath showed that some gap of size at most 246 occurs infinitely often, but they could not say which one. No specific even gap, 2 included, is known to occur infinitely often. The parity barrier of sieve theory stops current methods from finding two primes in one linear pattern infinitely often. So the result rests entirely on the hypothesis: it supplies infinitely many simultaneous prime values of X and X + 2k, and it does so for every k at once.

```lean
/-- Polignac's conjecture: for every positive integer `k`, there are infinitely many primes `p`
such that `p + 2k` is also prime. -/
def Result : Prop :=
  ∀ k : ℕ, 0 < k → Set.Infinite {p : ℕ | p.Prime ∧ (p + 2 * k).Prime}
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The body of the English text states Result correctly: for every k ≥ 1 there are infinitely many primes p with p + 2k also prime, the "difference form". The headline says more than that. It calls every even number "a gap between consecutive-in-pattern primes". "Gap" and "consecutive" suggest the original Polignac conjecture, where p and p + 2k are consecutive primes. That is a strictly stronger statement, and the Lean Result does not say it: Result places no condition on the primes between p and p + 2k. "Consecutive-in-pattern" is vague wording that hides this difference. Since I'm unsure, the rule says NO.
- **FROM_WILD:** Result is a direct special case of Hypothesis H. You plug in two linear polynomials, X and X + 2k, and check that no prime always divides X(X + 2k), which is a one-line congruence argument. That is exactly the "instantiated / special case" situation the rubric excludes. It is also the linear two-term case of Dickson's conjecture, which is far weaker than H. The hypothesis is used only by plugging in, and the polynomial generality of H, the part that makes it wild, is never used. It is the textbook corollary, the same way twin primes follows from H.
- **NOVELTY:** This is standard and well known. The Wikipedia page for Hypothesis H describes H as a broad generalization of open conjectures like twin primes. Sun's arXiv note (1211.1588) states outright that Polignac's conjecture follows from Schinzel's Hypothesis H. The Polignac page confirms it is open for every n, and that Zhang's result gives some gap below 70,000,000 that occurs infinitely often.
- **Verdict:** Not worth keeping. It's a routine special case of a known implication, and the English headline slightly overstates what is proved.

Sources:
- [Schinzel's hypothesis H – Wikipedia](https://en.wikipedia.org/wiki/Schinzel%27s_hypothesis_H)
- [Polignac's conjecture – Wikipedia](https://en.wikipedia.org/wiki/Polignac%27s_conjecture)
- [Conjectures on representations involving primes (arXiv 1211.1588)](https://arxiv.org/pdf/1211.1588)
- [A remark on Polignac's conjecture (Proc. AMS)](https://www.ams.org/proc/2009-137-09/S0002-9939-09-09840-2/)
