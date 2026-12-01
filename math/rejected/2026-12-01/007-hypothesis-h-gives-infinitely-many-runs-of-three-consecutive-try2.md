# Hypothesis H gives infinitely many runs of three consecutive integers, each a product of two distinct primes

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [007-hypothesis-h-gives-infinitely-many-runs-of-three-consecutive-try2.lean](007-hypothesis-h-gives-infinitely-many-runs-of-three-consecutive-try2.lean)

## Result
There are infinitely many natural numbers n such that n, n+1 and n+2 are each a product of two distinct primes. One example is 33 = 3·11, 34 = 2·17, 35 = 5·7. No such run can have four terms, because among any four consecutive integers one is divisible by 4 and so is not squarefree.

## How it follows from the hypothesis
1. Fix the residue pattern n ≡ 0 (mod 3), n+1 ≡ 0 (mod 2), n+2 ≡ 0 (mod 5). This forces n ≡ 3 (mod 30), so write n = 30t+3. Then n = 3(10t+1), n+1 = 2(15t+2) and n+2 = 5(6t+1).
2. Take S = {10X+1, 15X+2, 6X+1}. Each polynomial is linear with a positive leading coefficient. Its two coefficients are coprime (15·1 − 2·7 = 1), so it is primitive. A primitive polynomial is irreducible in ℤ[X] when it is irreducible over ℚ (Gauss's lemma), and over ℚ it has degree 1. This is lemma `lin_good`.
3. The product has no fixed prime divisor. At t = 0 the three values are 1, 2 and 1, so no odd prime divides the product. At t = 1 the values are 11, 17 and 7, so 2 does not divide it. A prime that divides a product divides one of its factors (`wS_fix`).
4. Hypothesis H now gives infinitely many t ∈ ℕ for which 10t+1, 15t+2 and 6t+1 are all prime.
5. Each such t is nonzero, because 10·0+1 = 1 is not prime. Since t ≠ 0, each prime differs from its cofactor: 10t+1 ≠ 3, 15t+2 ≠ 2 and 6t+1 ≠ 5. So 30t+3, 30t+4 and 30t+5 are each a product of two distinct primes.
6. The map t ↦ 30t+3 is injective, so it sends the infinite set of good t to an infinite set. That image lies inside the target set.

## Why the hypothesis is needed
To get three consecutive squarefree semiprimes infinitely often, three linear forms have to be prime at the same time. Sieve methods cannot do this because of the parity barrier. Without a conditional assumption, nobody knows whether such triples occur infinitely often, even though three is the longest possible run. Hypothesis H is what makes the three linear forms prime together. The argument also needs a choice of local pattern (the mod 30 construction) so that the forms have no fixed prime divisor.

```lean
/-- `m` is a product of two distinct primes. -/
def IsDistinctSemiprime (m : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p * q

/-- Infinitely many runs of three consecutive integers, each a product of two distinct primes. -/
def Result : Prop :=
  Set.Infinite {n : ℕ | IsDistinctSemiprime n ∧ IsDistinctSemiprime (n + 1) ∧
    IsDistinctSemiprime (n + 2)}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English claim says there are infinitely many n where n, n+1 and n+2 are each a product of two distinct primes. That is exactly what `Result` states. The extra remarks (33/34/35 as an example, and why a run of four is impossible) are true side comments and don't widen the claim.
- **From wild.** The argument is not vacuous: as far as I know, three consecutive products of two distinct primes are not known unconditionally. Even pairs are blocked by the parity barrier; Goldston–Graham–Pintz–Yıldırım get consecutive almost-primes only with more prime factors. Still, the hypothesis is used in a trivial, instantiated way:
  - Hypothesis H is applied once, to three fixed linear forms: 10t+1, 15t+2 and 6t+1.
  - That case is just Dickson's conjecture, the linear prime k-tuples case. It is a narrow special case of H, and the "wild" part of H (nonlinear polynomials) is never touched.
  - The only other work is a routine choice of residues mod 30, checking the forms have no fixed prime divisor, and noting that t ↦ 30t+3 is injective.
  - The criteria say to answer NO when the hypothesis is used in an instantiated way or the result is a special case, so the answer is NO.
- **Novelty.** OEIS [A039833](https://oeis.org/A039833) lists these triples (33, 85, 93, 141, …). It notes that a run of four is impossible and that every triple has the form 2p−1, 2p, 2p+1 with p an odd prime. It says nothing about whether there are infinitely many, conditionally or otherwise. My search found no source that explicitly states "Dickson/Schinzel implies infinitely many such triples." Even so, this is a one-line folklore consequence of the prime k-tuples conjecture, the same kind of remark people routinely make about semiprime patterns. Not worth keeping.

Sources:
- [OEIS A039833](https://oeis.org/A039833)
- [OEIS A006881](https://oeis.org/A006881)
- [OEIS A075039](https://oeis.org/A075039)
- [ProofWiki: Smallest Sequence of Three Consecutive Semiprimes](https://proofwiki.org/wiki/Smallest_Sequence_of_Three_Consecutive_Semiprimes)
- [voodooguru23 blog: semiprime triples](https://voodooguru23.blogspot.com/2021/11/semiprime-triples.html)
