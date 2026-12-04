# Hypothesis H implies infinitely many runs of three consecutive integers that are each a product of two distinct primes

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-infinitely-many-runs-of-three-consecuti-try2.lean](007-hypothesis-h-implies-infinitely-many-runs-of-three-consecuti-try2.lean)

## Result

There are infinitely many natural numbers n such that n, n+1 and n+2 are each a product of two distinct primes. The first example is 33 = 3·11, 34 = 2·17, 35 = 5·7.

Three in a row is the longest run possible. Among any four consecutive integers one is divisible by 4, so that one is not squarefree. Whether such triples occur infinitely often is an open problem. Sieve methods cannot settle it because of the parity barrier.

## How it follows from the hypothesis

1. Take the three linear polynomials f₁ = 10X+11, f₂ = 15X+17 and f₃ = 6X+7. Each has a positive leading coefficient and coprime coefficients, so each is irreducible in ℤ[X] (lemma `lin_good`).
2. The product of their values at n is (10n+11)(15n+17)(6n+7) (lemma `eval_triple`). The three polynomials are distinct because their values at 0 are 11, 17 and 7.
3. The product has no fixed prime divisor. At n = 0 it equals 1309 = 7·11·17, and at n = 2 it equals 27683 = 19·31·47. These two numbers have gcd 1. So for any prime p, if p divides 1309 then it does not divide 27683, and in either case some value is not divisible by p.
4. Hypothesis H then gives infinitely many b at which 10b+11, 15b+17 and 6b+7 are all prime.
5. For each such b, put n = 30b+33. Then n = 3·(10b+11), n+1 = 2·(15b+17) and n+2 = 5·(6b+7). In each product the two primes are distinct, since 10b+11 > 3, 15b+17 > 2 and 6b+7 > 5.
6. Suppose the set of such n had an upper bound M. Then every b from step 4 would satisfy 30b+33 ≤ M, so the infinite set from step 4 would lie inside the finite interval [0, M]. That is impossible, so the set of n is infinite.

## Why the hypothesis is needed

The argument needs three linear forms to be prime at the same time, infinitely often. That is a prime k-tuple problem, and no such problem with two or more forms has been solved unconditionally. Sieve methods only reach almost-primes (Chen type), and the parity problem stops them from guaranteeing that n, n+1 and n+2 each have exactly two prime factors. The hypothesis is used at the one point where the proof needs values of b with 10b+11, 15b+17 and 6b+7 all prime. Nothing else in the argument supplies such b.

```lean
/-- `m` is a product of two distinct primes. -/
def IsSqfreeSemiprime (m : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p * q

/-- There are infinitely many `n` such that each of `n`, `n + 1`, `n + 2` is a product of
two distinct primes. -/
def Result : Prop :=
  Set.Infinite
    {n : ℕ | IsSqfreeSemiprime n ∧ IsSqfreeSemiprime (n + 1) ∧ IsSqfreeSemiprime (n + 2)}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:
- **Match:** The English headline and `Result` say the same thing: infinitely many n where n, n+1 and n+2 are each a product of two distinct primes. The extra remarks (33/34/35 is the first example, three in a row is the maximum) are commentary and do not add to the formal claim.
- **From the wild part:** Strictly, the result does need more than known mathematics. Three consecutive products of two distinct primes are not known to occur infinitely often unconditionally; Goldston–Graham–Pintz–Yıldırım only covers pairs. But the proof uses Hypothesis H in the most instantiated way possible. It plugs in one explicit triple of linear forms (10X+11, 15X+17, 6X+7), checks they have no fixed prime divisor, and multiplies by 3, 2 and 5. That only uses the linear special case of H, which is Dickson's conjecture (the prime k-tuples conjecture), and only for one admissible triple. The non-linear, "Schinzel" part of H is never touched. Under the rule that a special-case or instantiated use counts as NO, and leaning hostile when unsure, this is NO.
- **Novelty:** Getting k-almost-prime patterns from Dickson's conjecture by choosing linear forms through CRT is a standard textbook move. Consecutive semiprime triples are catalogued in OEIS A039833 (which also notes that four in a row is impossible), and ProofWiki lists 33/34/35 as the smallest triple. I found no paper stating this exact implication, but it is an obvious exercise. Not worth keeping as a new result.
- **Searches:** I ran one: "three consecutive squarefree semiprimes infinitely many Dickson conjecture 33 34 35". It found no unconditional proof that infinitely many triples exist, which supports "open". Sources: [OEIS A039833](https://oeis.org/A039833), [ProofWiki: Smallest Sequence of Three Consecutive Semiprimes](https://proofwiki.org/wiki/Smallest_Sequence_of_Three_Consecutive_Semiprimes), [Wikipedia: Polignac's conjecture (Dickson section)](https://en.wikipedia.org/wiki/Polignac%27s_conjecture), [arXiv 2409.12819](https://arxiv.org/pdf/2409.12819), [arXiv 1502.00605](https://arxiv.org/pdf/1502.00605), [arXiv 2211.07237](https://pdf.arxiv.org/pdf/2211.07237).
