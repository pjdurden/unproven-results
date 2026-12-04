# Every even number is the difference of two primes in infinitely many ways

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [007-every-even-number-is-the-difference-of-two-primes-in-infinit-try1.lean](007-every-even-number-is-the-difference-of-two-primes-in-infinit-try1.lean)

## Result
For every even natural number k, there are infinitely many primes p such that p + k is also prime. Put another way, every even gap occurs infinitely often between two primes, though the two primes need not be consecutive. The case k = 2 is the twin prime conjecture. The cases k = 4 (cousin primes), k = 6 (sexy primes) and every larger even k are also open.

## How it follows from the hypothesis
1. Define the linear polynomials `lin a = X - C a` over ℤ. Each one is monic of degree 1, so it is irreducible in ℤ[X], and its leading coefficient is 1 > 0 (`lin_irred`, `lin_lc`).
2. Fix an even k and let S = {lin 0, lin (-k)}. These are the polynomials X and X + k, and at n they take the values n and n + k (`eval_lin`).
3. For each prime p, the lemma `key` finds an integer n such that p divides neither n nor n + k:
   - If p does not divide 1 + k, take n = 1.
   - If p divides 1 + k, take n = 2. If p divided 2, then p = 2 and 2 would divide 1 + k, which cannot happen when k is even. If p divided 2 + k, then p would divide (2 + k) - (1 + k) = 1.
4. If a prime divides a finite product, it divides one of the factors (`prime_dvd_prod`, proved by induction on the finset). Together with `eval_prod`, this shows that p does not divide the value of ∏ f ∈ S, f at n. So the product has no fixed prime divisor.
5. Hypothesis H now gives infinitely many naturals n at which n and n + k are both prime in ℤ. By `Nat.prime_iff_prime_int`, each such n belongs to {p | p.Prime ∧ (p + k).Prime}. That set contains an infinite set, so it is infinite.

## Why the hypothesis is needed
For k = 2 the Result is exactly the twin prime conjecture, which is open. For every other even k it is the matching open prime k-tuples statement. No even k has an unconditional proof. Zhang's and Maynard's work only shows that some unspecified even gap of at most 246 occurs infinitely often, while the Result needs every even gap. Hypothesis H does all of the arithmetic work. The proof only checks irreducibility and that there is no fixed prime divisor, and step 3 is where the proof uses that k is even.

```lean
/-- Every even number `k` is the difference of two primes in infinitely many ways:
there are infinitely many primes `p` with `p + k` prime. -/
def Result : Prop :=
  ∀ k : ℕ, Even k → Set.Infinite {p : ℕ | p.Prime ∧ (p + k).Prime}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping.

- **Match:** The English matches Result. Both say that for every even k there are infinitely many primes p with p + k prime, and neither requires the two primes to be consecutive. The k = 0 case is trivially true in both and does no harm.
- **From the wild part: no.** Result is a direct special case of Hypothesis H, using S = {X, X + k}. The proof only checks the side conditions: that degree-1 monic polynomials are irreducible, and that X(X + k) has no fixed prime divisor when k is even. Hypothesis H then does all the work. The Hypothesis block itself says "If true: There are infinitely many twin primes," so this is the expected consequence, generalised from gap 2 to every even gap. Both are just admissible pairs.
- **Novelty: known.** "Every even number is the difference of two primes in infinitely many ways" is the standard weak form of Polignac's conjecture (also called the prime pairs conjecture). It is well known that Hypothesis H, and even Dickson's conjecture on linear polynomials alone, implies it. Wikipedia says H implies infinitely many twin primes, and Pintz's survey and arXiv:1706.00317 state the every-even-difference conjecture. None of the search results stated "H implies every even gap" word for word. It is still the textbook one-line deduction from linear polynomials, which is what Dickson's conjecture covers.
- **Search:** "Schinzel's hypothesis H implies every even number difference of two primes infinitely often". Sources: [Schinzel's hypothesis H (Wikipedia)](https://en.wikipedia.org/wiki/Schinzel%27s_hypothesis_H), [Wikiwand mirror](https://www.wikiwand.com/en/articles/Schinzel's_hypothesis_H), [number.subwiki: Schinzel's hypothesis H](https://number.subwiki.org/wiki/Schinzel%27s_hypothesis_H), [arXiv:1706.00317 (prime pairs conjecture for every even d)](https://arxiv.org/pdf/1706.00317), [arXiv:1206.0149 (On the difference of primes)](https://arxiv.org/pdf/1206.0149).
