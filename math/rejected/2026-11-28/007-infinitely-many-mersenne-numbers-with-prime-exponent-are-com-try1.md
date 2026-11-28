# Infinitely many Mersenne numbers with prime exponent are composite

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [007-infinitely-many-mersenne-numbers-with-prime-exponent-are-com-try1.lean](007-infinitely-many-mersenne-numbers-with-prime-exponent-are-com-try1.lean)

## Result
There are infinitely many primes p for which the Mersenne number 2^p − 1 is not prime.

## How it follows from the hypothesis
1. **The two linear polynomials are irreducible with positive leading coefficient.** Take f = 4X + 3 and g = 8X + 7. A general lemma covers C a·X + C b when a > 0 and gcd(a, b) = 1. Its coefficient at X is a and its constant coefficient is b. Its degree is 1, so it is not a unit. Suppose it equals u·v. The degrees add to 1, so one factor is a constant c. Then c divides both coefficients a and b, so c divides 1 and is a unit. The leading coefficient is a > 0.
2. **No fixed prime divisor.** At n = −1 the product is (−1)(−1) = 1, and no prime divides 1.
3. **Applying the hypothesis.** Hypothesis H gives infinitely many n where p = 4n + 3 and q = 8n + 7 = 2p + 1 are both prime. Dropping n = 0 still leaves infinitely many. The map n ↦ 4n + 3 is injective, so the set of primes p obtained this way is infinite.
4. **Euler's divisibility argument.** For such a pair, q ≡ 7 (mod 8), so 2 is a square mod q. Write 2 = x² in ZMod q with x ≠ 0. Fermat's little theorem gives 2^p = x^(2p) = x^(q−1) = 1 in ZMod q. So q divides 2^p − 1.
5. **Compositeness.** If 2^p − 1 were prime, then q = 1 or q = 2^p − 1. The case q = 1 is impossible. For n ≥ 1, 2^(4n+3) = 4·2^(4n+1) > 4(4n+1), so 2^p − 1 is larger than 8n + 7. Therefore 2^p − 1 is composite.

## Why the hypothesis is needed
It is a well-known open problem whether infinitely many Mersenne numbers with prime exponent are composite. No unconditional proof gives infinitely many prime exponents p with 2^p − 1 provably composite. The argument here needs infinitely many Sophie Germain pairs p, 2p + 1 with p ≡ 3 (mod 4), and Hypothesis H is what supplies that prime pattern.

```lean
/-- There are infinitely many primes `p` such that the Mersenne number `2 ^ p - 1` is not prime. -/
def Result : Prop := Set.Infinite {p : ℕ | p.Prime ∧ ¬ (2 ^ p - 1).Prime}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES: 
- **MATCH:** The English claim is "infinitely many primes p with 2^p − 1 not prime." That is exactly `Set.Infinite {p | p.Prime ∧ ¬(2^p−1).Prime}`. It claims nothing more.
- **FROM_WILD:** Hypothesis H is applied to just two linear polynomials, 4X+3 and 8X+7. That is the Dickson/Bateman–Horn case of Sophie Germain primes with p ≡ 3 (mod 4). The step is still essential. Without H, no one can prove that infinitely many Mersenne numbers with prime exponent are composite; Wikipedia lists this as open. So the result does rest on the hard prime-pattern content of H. It is not a restatement of H. H is used for one instance, but that instance is itself an open problem, so the use is not decorative.
- **NOVELTY:** This is a classical conditional result. Euler and Lagrange showed that if p ≡ 3 (mod 4) and 2p+1 is prime, then 2p+1 divides M_p. The Mersenne prime article on Wikipedia (https://en.wikipedia.org/wiki/Mersenne_prime) says: "It is also not known whether infinitely many Mersenne numbers with prime exponents are composite… this would follow from … the infinitude of Sophie Germain primes congruent to 3 (mod 4)." The Lean proof follows that standard argument exactly.
- **Verdict:** The formal statement is correct and the reduction is real. It is a textbook-known consequence of a special case of H, so it adds no new mathematics. It is only worth keeping as a formalization exercise.
