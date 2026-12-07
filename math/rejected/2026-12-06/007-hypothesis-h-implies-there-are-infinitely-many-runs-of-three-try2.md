# Hypothesis H implies there are infinitely many runs of three consecutive integers that are each a product of two distinct primes

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-there-are-infinitely-many-runs-of-three-try2.lean](007-hypothesis-h-implies-there-are-infinitely-many-runs-of-three-try2.lean)

## Result
There are infinitely many natural numbers n such that n, n+1 and n+2 are each a product of two distinct primes. Two examples are (33, 34, 35) = (3·11, 2·17, 5·7) and (93, 94, 95) = (3·31, 2·47, 5·19).

No such run can have length four. Among any four consecutive integers one is divisible by 4, so it is not squarefree. It follows that n, n+1 and n+2 each have exactly four divisors, so d(n) = d(n+1) = d(n+2) for infinitely many n.

## How it follows from the hypothesis
1. Let P1 = 10X+11, P2 = 15X+17 and P3 = 6X+7. Suppose aX+b is in ℤ[X], a ≠ 0, and ua+vb = 1 for some integers u and v. Then aX+b is irreducible. Its natural degree is 1, so in any factorization g·h one factor is a constant c. That c divides both a and b, so it divides 1 and is a unit. The identities needed are (−1)·10+11 = 1, 8·15−7·17 = 1 and (−1)·6+7 = 1. All three leading coefficients are positive.
2. The product has no fixed prime divisor. If a prime divides a value of the product, it divides one of the factors at that point. At X = 0 the values are 11, 17 and 7, which are all odd, so X = 0 handles p = 2. At X = −1 the values are 1, 2 and 1, and no odd prime divides any of them.
3. Applying Hypothesis H to {P1, P2, P3} gives infinitely many k for which 10k+11, 15k+17 and 6k+7 are all prime.
4. For each such k, set n = 30k+33. Then n = 3(10k+11), n+1 = 2(15k+17) and n+2 = 5(6k+7). In each product the two primes are distinct, because the second factor is larger than 5.
5. The map k ↦ 30k+33 is injective, so it sends an infinite set to an infinite set. That image lies inside the solution set, so the solution set is infinite.

## Why the hypothesis is needed
Unconditionally, the best result is for pairs. Goldston, Graham, Pintz and Yildirim proved that there are infinitely many n with n and n+1 each a product of two distinct primes. Their sieve method does not extend to three consecutive integers, and I know of no unconditional proof for triples. The argument above needs three linear forms in one variable to be prime at the same time. That is the three-form case of Dickson's conjecture, which is still open. Hypothesis H covers that case.

```lean
/-- `m` is a product of two distinct primes. -/
def IsSqfreeSemiprime (m : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p * q

def Result : Prop :=
  Set.Infinite {n : ℕ | IsSqfreeSemiprime n ∧ IsSqfreeSemiprime (n + 1) ∧ IsSqfreeSemiprime (n + 2)}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:
- **Match:** The headline claim says the same thing as `Result`: infinitely many n with n, n+1 and n+2 each a product of two distinct primes. The writeup also adds two remarks that `Result` does not contain. One is that no such run can have length four. The other is that d(n) = d(n+1) = d(n+2) infinitely often. Both are true and either unconditional or immediate, but they are extra commentary, not part of the formal statement. The worked examples (33, 34, 35) and (93, 94, 95) check out.
- **From the wild part:** The hypothesis is used exactly once, for one hand-picked set of three linear polynomials {10X+11, 15X+17, 6X+7}. That is the three-form linear case of Dickson's conjecture, a long-known special case of Hypothesis H. Nothing that makes H wild beyond Dickson is used: no polynomial of degree 2 or more, and no general family. The rest is routine bookkeeping. Choose n ≡ 33 mod 30, check that the forms are irreducible and that no prime always divides the product, then note that the map k ↦ 30k+33 is injective. The open problem is real; GGPY only reach pairs unconditionally. But under the rubric, this is a specialisation of the hypothesis followed by a textbook construction, so the answer is NO.
- **Novelty:** Three consecutive squarefree semiprimes have long been catalogued; I believe the sequence is OEIS A039833 (33, 85, 93, …), but I did not check this in the search. It is folklore that Dickson / prime k-tuples conjectures produce infinitely many such runs by this exact CRT construction. The search found the GGPY and Goldston–Panidapu–Schettler papers. GGPY prove that at least two of any three admissible linear forms take E2 values infinitely often; GPS prove infinitely many triples of E2 numbers within a gap of 32. Both papers frame consecutive E2 triples as the natural conditional and open target. No source I found treats this implication as new. Like the sequence number, I am inferring the folklore status rather than quoting a source that states it outright.
- **Verdict:** Not worth keeping. It is a correct but standard corollary of a narrow case of H, and it does not use the strength of H.

Sources:
- [Goldston–Graham–Pintz–Yıldırım, Small gaps between products of two primes (arXiv:0803.2636)](https://arxiv.org/abs/0803.2636)
- [Goldston–Panidapu–Schettler, Small gaps between three almost primes (arXiv:2103.07500)](https://ar5iv.labs.arxiv.org/html/2103.07500)
- [Dickson's conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Dickson%27s_conjecture)
- [arXiv:math/0609615](https://www.arxiv.org/pdf/math/0609615)
- [Sphenic number (Wikipedia)](https://www.Wikipedia.com/wiki/Sphenic_number)
