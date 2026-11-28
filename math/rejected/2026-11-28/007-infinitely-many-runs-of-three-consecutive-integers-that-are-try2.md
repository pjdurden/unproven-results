# Infinitely many runs of three consecutive integers that are each a product of two distinct primes

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [007-infinitely-many-runs-of-three-consecutive-integers-that-are-try2.lean](007-infinitely-many-runs-of-three-consecutive-integers-that-are-try2.lean)

## Result
There are infinitely many natural numbers n such that n, n+1 and n+2 are each a product of two distinct primes.

No run can be longer than three. Among any four consecutive integers one is divisible by 4. That number is not squarefree, so it cannot be a product of two distinct primes.

## How it follows from the hypothesis
1. Let aX + b be a linear polynomial over ℤ with a > 0 and gcd(a, b) = 1. It is irreducible. Suppose aX + b = g·h. The degrees of g and h add up to 1, so one of the factors is a constant c. Comparing coefficients shows that c divides both a and b, so c is a unit. The leading coefficient is a, which is positive.
2. Take S = {10X+11, 15X+17, 6X+7}. The three polynomials are distinct because their values at 0 are 11, 17 and 7. By step 1, each one is irreducible with a positive leading coefficient. The coprimality certificates are -10+11 = 1, 8·15-7·17 = 1 and -6+7 = 1.
3. The product has no fixed prime divisor. At m = 0 the product is 11·17·7 = 1309. At m = 2 it is 31·47·19 = 27683. Since gcd(1309, 27683) = 1, no prime divides both values.
4. Hypothesis H therefore gives infinitely many m for which 10m+11, 15m+17 and 6m+7 are all prime.
5. For each such m, put n = 30m+33. Then n = 3·(10m+11), n+1 = 2·(15m+17) and n+2 = 5·(6m+7). In each product the small prime differs from the large one, so all three numbers are products of two distinct primes.
6. The map m ↦ 30m+33 is increasing. Suppose the set of such n had an upper bound N. Then every m from step 4 would lie in [0, N], so there would be only finitely many of them. That contradicts step 4.

## Why the hypothesis is needed
It is not known, without the hypothesis, whether there are infinitely many triples of consecutive integers that are all products of two distinct primes. Sieve methods run into the parity barrier here. They cannot force three linear forms to be prime at the same time, and they cannot fix the exact number of prime factors of all three numbers at once. The argument above needs exactly that: three linear forms that are prime together infinitely often. This is a special case of H, and it is itself an open problem. The choice n ≡ 33 (mod 30) puts the factors 3, 2 and 5 in place, and H supplies the three cofactor primes.

```lean
/-- `n` is the product of two distinct primes. -/
def TwoPrimeProduct (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q

/-- Infinitely many `n` have `n`, `n+1`, `n+2` all products of two distinct primes. -/
def Result : Prop :=
  Set.Infinite {n : ℕ | TwoPrimeProduct n ∧ TwoPrimeProduct (n + 1) ∧ TwoPrimeProduct (n + 2)}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as `Result`: infinitely many n where n, n+1 and n+2 are each pq with p ≠ q prime. The remark that no run can be longer than three is true and adds nothing to the claim.
- **From wild: NO.** The proof uses H exactly once, on one fixed set of three linear polynomials {10X+11, 15X+17, 6X+7}. That is only Dickson's prime k-tuples conjecture, which is a well-known special case of H. Nothing that is new in H is used: no polynomial of degree ≥ 2 and no general family of sets. The rest is bookkeeping: n = 30m+33 puts the fixed factors 3, 2 and 5 in place. This is a textbook "H implies a prime pattern" corollary with H used in an instantiated way, which is a NO under the stated rules. The Result is also not known unconditionally. Goldston–Graham–Pintz–Yıldırım show that among three admissible linear forms, at least two take E₂ (two-distinct-prime) values together infinitely often, and they get consecutive *pairs* with matching ω or Ω. Three consecutive E₂ numbers remain open, so the hypothesis does real work, but only through its Dickson special case.
- **Novelty: KNOWN.** Getting three consecutive pq numbers from Dickson or Hardy–Littlewood by fixing the small primes 2, 3 and 5 with CRT is folklore. OEIS A039833 lists these triples (4533, 4593, 4881, …), and the GGPY papers present the triple case as the open target that follows from prime k-tuples. I did not find a paper that states this exact derivation, but the argument is routine and nothing in it is new.
- Searches: "three consecutive integers each product of two distinct primes infinitely many conjecture Dickson".

Sources:
- [GGPY, Small gaps between products of two primes (arXiv math/0609615)](https://www.arxiv.org/pdf/math/0609615)
- [GGPY, almost primes / parity / Erdős consecutive integers (arXiv 0803.2636)](https://arxiv.org/abs/0803.2636)
- [OEIS A039833](https://oeis.org/A039833)
- [Pintz, Polignac numbers… (arXiv 1305.6289)](https://arxiv.org/pdf/1305.6289)
- [Sphenic number – Wikipedia](https://en.wikipedia.org/wiki/Sphenic_number)
