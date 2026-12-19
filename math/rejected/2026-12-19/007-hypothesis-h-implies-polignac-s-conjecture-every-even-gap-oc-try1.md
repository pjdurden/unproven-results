# Hypothesis H implies Polignac's conjecture: every even gap occurs infinitely often between primes

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-polignac-s-conjecture-every-even-gap-oc-try1.lean](007-hypothesis-h-implies-polignac-s-conjecture-every-even-gap-oc-try1.lean)

## Result
For every positive integer k, there are infinitely many primes p such that p + 2k is also prime. This is Polignac's conjecture. Twin primes are the case k = 1, and Polignac covers every even gap 2, 4, 6, 8, ... at once.

## How it follows from the hypothesis
1. Fix k > 0. Take the two polynomials f = X - C 0 (that is, X) and g = X - C(-2k) (that is, X + 2k). They are different, because evaluating both at 0 gives 0 = 2k, which is false.
2. Each one has the form X - C r, so it is irreducible in ℤ[X], and its leading coefficient is 1, which is positive.
3. Their product evaluated at n equals n(n + 2k).
4. No prime divides this product at every n. Let p be a prime. If p does not divide 1 + 2k, then n = 1 works, because the value there is 1 + 2k. If p does divide 1 + 2k, then n = -1 works. Suppose p also divided the value at -1, which is -(2k - 1). Then p would divide (1 + 2k) - (2k - 1) = 2, so p = 2. But 2 does not divide the odd number 1 + 2k.
5. Hypothesis H now gives infinitely many natural numbers n at which both n and n + 2k are prime in ℤ. Through `Nat.prime_iff_prime_int`, these are natural primes p = n with p + 2k prime, so the target set contains an infinite set and is infinite.

## Why the hypothesis is needed
Polignac's conjecture is open for every single k. Even the twin prime case is unproved, and nothing in Mathlib shows that any fixed even gap appears infinitely often. The only thing that produces infinitely many simultaneous prime values of n and n + 2k is the wild claim. All the argument has to supply is that the pair qualifies: both polynomials are irreducible, and the gcd argument in step 4 shows their product has no fixed prime divisor.

```lean
/-- Polignac's conjecture: for every positive `k` there are infinitely many primes `p`
with `p + 2k` also prime. -/
def Result : Prop :=
  ∀ k : ℕ, 0 < k → Set.Infinite {p : ℕ | p.Prime ∧ (p + 2 * k).Prime}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English claim ("for every k > 0, infinitely many primes p with p + 2k prime") says exactly what `Result` says, no more and no less.

**From the wild part: NO.** The rubric says to answer NO when the result is a special case or an instantiation of the hypothesis, and that is what happens here. The proof plugs one fixed pair of polynomials, {X, X + 2k}, into H. All the proof itself supplies is routine checking: linear polynomials are irreducible, and the product has no fixed prime divisor (a short gcd argument). Polignac's conjecture is the two-linear-form case of Dickson's conjecture, which is itself a special case of H. This is the standard textbook example of what H implies. H does carry the whole weight of the result, but only by direct substitution, so it rests on a special case rather than on H in any deeper way.

**Novelty: KNOWN.** The implication H ⇒ twin primes ⇒ Polignac (every even gap) is classical. The AMS paper below states that Polignac's conjecture follows from Schinzel's hypothesis, and the hypothesis's own source page lists twin primes as a consequence. Not worth keeping.

Sources:
- [Schinzel's hypothesis H – Wikipedia](https://en.wikipedia.org/wiki/Schinzel%27s_hypothesis_H)
- [Polignac's conjecture – Wikipedia](https://Www.wikipedia.org/wiki/Polignac%27s_conjecture)
- [A remark on Polignac's conjecture (Proc. AMS 2009)](https://www.ams.org/proc/2009-137-09/S0002-9939-09-09840-2/)
- [Hypothesis H – Prime Glossary](https://primes.utm.edu/glossary/xpage/HypothesisH.html)
