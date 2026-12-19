# Hypothesis H implies there are infinitely many primes p for which 2^p - 1 is composite

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-there-are-infinitely-many-primes-p-for-try2.lean](007-hypothesis-h-implies-there-are-infinitely-many-primes-p-for-try2.lean)

## Result
There are infinitely many primes p for which the Mersenne number 2^p - 1 is not prime. Nobody has proved this unconditionally. It is not even known whether infinitely many Mersenne numbers with prime exponent are composite.

## How it follows from the hypothesis
1. Apply H to the two linear polynomials 4X + 3 and 8X + 7. Each one is primitive, because gcd(4,3) = gcd(8,7) = 1. By Gauss's lemma, a primitive integer polynomial is irreducible over ℤ if it is irreducible over ℚ. Every polynomial of degree 1 is irreducible over ℚ. Both leading coefficients are positive.
2. The product (4X+3)(8X+7) has no fixed prime divisor. Its values at 0 and 2 are 21 and 253, and 253 - 12·21 = 1. A prime that divides every value would therefore divide 1, which is impossible.
3. H then gives infinitely many n for which q = 4n+3 and 8n+7 = 2q+1 are both prime. For any bound M, choose such an n with n > M. Then n ≥ 1, so q ≥ 7.
4. Let r = 2q+1. Since r ≡ 7 (mod 8), the supplementary law says 2 is a square mod r. Euler's criterion then gives 2^((r-1)/2) = 2^q ≡ 1 (mod r). So r divides 2^q - 1.
5. For q ≥ 7, induction gives 2q+3 < 2^q. So r is neither 1 nor 2^q - 1, which means 2^q - 1 is composite. This gives prime exponents q = 4n+3 > M with 2^q - 1 composite. The set has no upper bound, so it is infinite.

## Why the hypothesis is needed
The argument needs infinitely many Sophie Germain primes q ≡ 3 (mod 4), that is, primes q for which 2q+1 is also prime. Whether there are infinitely many is an open problem about prime patterns, and H supplies them. Without such a supply, no known method shows that infinitely many Mersenne numbers with prime exponent are composite. The result is a statement about Mersenne numbers, not about prime patterns. The step from the H-pattern to the result uses quadratic reciprocity for 2.

```lean
/-- There are infinitely many primes `p` for which the Mersenne number `2 ^ p - 1` is composite
(not prime). -/
def Result : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ ¬ (2 ^ p - 1).Prime}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as `Result`: the set of primes p with 2^p − 1 not prime is infinite. `2 ^ p - 1` is natural-number subtraction, but 2^p ≥ 1 so nothing gets truncated. The claim says no more than that.
- **From wild.** The result really does depend on the open part of H. Proving it needs infinitely many Sophie Germain primes q ≡ 3 (mod 4), and no unconditional proof is known. H is used only through one two-polynomial instance (4X+3, 8X+7), which is really just Dickson's conjecture. But that instance is the open prime-pattern content itself. It is not trivial or decorative, and the result is not a restatement of H. The step from the pattern to the result is Euler's classical argument (2 is a square mod r when r ≡ 7 mod 8, so 2q+1 divides 2^q − 1).
- **Novelty.** This is a textbook implication. Euler's divisibility criterion is the basis of Hardy & Wright Thm 103 (Euler's theorem on Mersenne divisors). Wikipedia's Mersenne prime article says almost word for word that "infinitely many Mersenne numbers with prime exponent are composite" would follow from "the infinitude of Sophie Germain primes congruent to 3 (mod 4)". Deriving it from H, which is stronger, adds nothing new. The result is correct and from the wild part, but it's folklore, so it's not worth keeping as a new finding.
- **Search:** "infinitely many Mersenne numbers prime exponent composite Sophie Germain primes congruent 3 mod 4". Sources:
  - [Wikipedia: Mersenne prime](https://en.wikipedia.org/wiki/Mersenne_prime)
  - [CRC Math: Sophie Germain prime / composite Mersenne](https://archive.lib.msu.edu/crcmath/math/math/s/s504.htm)
  - [arXiv 2502.11165](https://arxiv.org/pdf/2502.11165) (gives 2p+1 | M_p as an exercise)
  - [Primes of the form 2p+1](https://katalog.lib.cas.cz/KNAV/EdsRecord/edsair,edsair.doi...........5eee5e7ac1390a09a4573e1de914858e)
  - [York Mersenne notes](https://www-users.cs.york.ac.uk/ss44/cyc/m/mersenne.htm)
