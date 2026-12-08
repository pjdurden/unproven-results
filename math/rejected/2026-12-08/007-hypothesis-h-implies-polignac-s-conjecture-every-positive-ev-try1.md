# Hypothesis H implies Polignac's conjecture: every positive even number is a prime gap difference infinitely often

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-polignac-s-conjecture-every-positive-ev-try1.lean](007-hypothesis-h-implies-polignac-s-conjecture-every-positive-ev-try1.lean)

## Result
For every positive even integer k, there are infinitely many primes p such that p + k is also prime. This is Polignac's conjecture in its "difference of two primes" form, and it holds for every even k at once. The twin prime case k = 2 is only one member of this family.

## How it follows from the hypothesis
1. Fix k > 0 even. Let S = {X, X + k} in ℤ[X]. The two polynomials are different: evaluating both at 0 gives 0 and k, and k ≠ 0.
2. Both polynomials are monic of degree 1, so both are irreducible (as X - C r with r = 0 and r = -k) and both have leading coefficient 1 > 0.
3. The product X(X + k) has no fixed prime divisor. Take any prime p.
   - If p does not divide 1 + k, use n = 1. The value is 1 + k, which p does not divide.
   - If p divides 1 + k, use n = 2. The value is 2(2 + k). Since p is prime, it would have to divide 2 or 2 + k.
     - If p divides 2, then p = 2. But 1 + k is odd, so 2 cannot divide it, which is a contradiction.
     - If p divides 2 + k, then p divides (2 + k) - (1 + k) = 1, which is a contradiction.
4. Hypothesis H now gives infinitely many n where both n and n + k are positive primes in ℤ.
5. Prime in ℤ for a natural number is the same as Nat.Prime, so every such n is a prime with n + k prime. The set from step 4 sits inside the target set, so the target set is infinite.

## Why the hypothesis is needed
Polignac's conjecture is open for every single even k, including k = 2 (the twin prime conjecture). The best unconditional result is Zhang–Maynard–Polymath: some even k ≤ 246 occurs infinitely often, but we cannot say which one. Getting every even gap requires knowing that both linear forms n and n + k are prime at the same time, infinitely often. Hypothesis H supplies exactly that, once the "no fixed prime divisor" condition is checked. That check is the arithmetic in step 3, and it is where the evenness of k is used.

```lean
/-- Polignac's conjecture: every positive even number occurs infinitely often as the
difference of two primes `p` and `p + k`. -/
def Result : Prop :=
  ∀ k : ℕ, 0 < k → Even k → Set.Infinite {p : ℕ | p.Prime ∧ (p + k).Prime}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The Lean `Result` says: for every even k > 0, there are infinitely many primes p with p + k also prime. The English body says exactly that and nothing more. One wording problem: the title says "prime gap difference." To most readers "prime gap" means *consecutive* primes, which is de Polignac's original, stronger conjecture. The body explicitly limits itself to the "difference of two primes" form, so I count this as a match. The title should drop "gap."
- **From the wild part: no.** The result is a direct special case of the hypothesis. The proof uses H once, on the two-element set {X, X+k}. That set is the linear case of H, which is Dickson's conjecture. The only work outside H is a short check that X(X+k) has no fixed prime divisor, which is routine. Nothing here needs more of H than "this particular prime pattern occurs infinitely often." This is the "special case" situation that the criteria say to reject. The hypothesis is the content, and the result is H for one pair of linear polynomials.
- **Novelty: already known.** The Wikipedia article on Schinzel's hypothesis H (https://en.wikipedia.org/wiki/Schinzel's_hypothesis_H) uses this exact construction with f₁ = x, f₂ = x + 2 as its first example, and says it gives infinitely many twin primes. The same construction with x + k for any even k is the standard textbook consequence of the Dickson / prime k-tuples conjectures, which H contains. The idea goes back to Dickson in 1904 and Hardy–Littlewood. Nothing here is new.
- **Verdict:** Not worth keeping. It's a correct but trivial instantiation of a well-known implication.
