# Infinitely many n for which σ(n) and σ(n²) are both prime

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [007-infinitely-many-n-for-which-n-and-n-are-both-prime-try2.lean](007-infinitely-many-n-for-which-n-and-n-are-both-prime-try2.lean)

## Result
There are infinitely many natural numbers n such that both σ(n) and σ(n²) are prime. Here σ is the sum-of-divisors function. For example, n = 4 works: σ(4) = 7 and σ(16) = 31.

## How it follows from the hypothesis
1. Take S = {X, Φ₃, Φ₅}, where Φ₃ = X² + X + 1 and Φ₅ = X⁴ + X³ + X² + X + 1 are cyclotomic polynomials. Lemmas `ev3` and `ev5` compute their values at any integer.
2. Each polynomial in S is irreducible in ℤ[X] and has leading coefficient 1. For X this is direct. For Φ₃ and Φ₅ it comes from Mathlib's theorem that cyclotomic polynomials are irreducible over ℤ.
3. The product has no fixed prime divisor. Suppose a prime p divided the product at every integer. Then p divides some factor at n = 1 and some factor at n = 2.
   - The values at 1 are 1, 3 and 5, which all divide 15.
   - The values at 2 are 2, 7 and 31, which all divide 434.
   - So p divides 29·15 − 434 = 1, which is impossible.
4. Hypothesis H then gives an infinite set A of natural numbers a for which a, a² + a + 1 and a⁴ + a³ + a² + a + 1 are all prime.
5. For a prime a, σ(a²) = 1 + a + a² and σ(a⁴) = 1 + a + a² + a³ + a⁴. So for every a in A, the number n = a² has σ(n) prime and σ(n²) = σ(a⁴) prime.
6. The map a ↦ a² is injective on ℕ, so the image of A is infinite. This image lies inside the set in Result.

## Why the hypothesis is needed
σ(n) can only be prime when n = p^(q−1) for primes p and q, and then σ(n) = (p^q − 1)/(p − 1). If σ(n) and σ(n²) are both prime, two such values must be prime for the same p, with exponents q and 2q − 1.

No unconditional method is known to give infinitely many n with even σ(n) prime. That would need a fixed nonlinear polynomial such as x² + x + 1 to take infinitely many prime values at prime arguments, which current techniques cannot show. The proof uses H for three polynomials at once, two of them nonlinear, together with the congruence argument in step 3 that rules out a fixed prime divisor.

```lean
/-- There are infinitely many `n` such that both `σ(n)` and `σ(n²)` are prime,
where `σ` is the sum-of-divisors function. -/
def Result : Prop :=
  Set.Infinite {n : ℕ | (ArithmeticFunction.sigma 1 n).Prime ∧
    (ArithmeticFunction.sigma 1 (n ^ 2)).Prime}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English says exactly what `Result` says: infinitely many n with σ(n) and σ(n²) both prime. The example n = 4 is correct (σ(4) = 7, σ(16) = 31). Nothing is added and nothing is left out.
- **Why FROM_WILD is NO.** The result really is open and does need the conjectural part of H, since nobody can prove that p² + p + 1 is prime for infinitely many primes p. But the derivation is just Hypothesis H applied to one fixed triple {X, Φ₃, Φ₅}, followed by the textbook identity σ(p^k) = 1 + p + … + p^k. The only check is that there is no fixed prime divisor, which is a two-point calculation (values at n = 1 and n = 2). So the result is a special case of H for three specific polynomials, which is exactly the "instantiated / special case" situation the rubric says to reject. It is the same kind of corollary as "H ⇒ twin primes" or "H ⇒ infinitely many primes p with p² + p + 1 prime", only wrapped in σ. It is also weaker than what H gives directly: the proof only uses n = a² with a prime, so it says nothing about the other shapes n = p^(q−1) with q > 3 that could also put n in the set. The argument is routine and there is no new idea.
- **Novelty.** The sequence itself is known: OEIS A232444 lists n with σ(n) and σ(n²) both prime (2, 4, 64, 289, 729, 15625, …). It is the intersection of A023194 (σ(n) prime) and A055638 (σ(n²) prime). The entry has no proof of infinitude and no conditional statement. I found no source that states "H ⇒ A232444 is infinite" in so many words. It is a one-line consequence of H of the same kind as the standard ones, such as MathWorld's note that under H there are infinitely many primes p with (p² + p + 1)/3 prime. So it is "NOT FOUND" only because it is too trivial to have been written down.
- **Searches:** "sigma(n) and sigma(n^2) both prime infinitely many Schinzel hypothesis"; "OEIS numbers n such that sigma(n) and sigma(n^2) are both prime".
- **Verdict:** Not worth keeping. It is a correct but decorative special case of Hypothesis H.

Sources:
- [OEIS A232444](https://oeis.org/A232444)
- [OEIS A055638](https://oeis.org/A055638)
- [OEIS A299153](https://oeis.org/A299153)
- [MathWorld – Schinzel's Hypothesis](https://mathworld.wolfram.com/SchinzelsHypothesis.html)
- [Wikipedia – Schinzel's hypothesis H](https://Www.wikipedia.org/wiki/Schinzel%27s_hypothesis_H)
