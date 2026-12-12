# Assuming F4 is the last Fermat prime, the totient of an odd number is a power of 2 only up to 2^31

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [016-assuming-f4-is-the-last-fermat-prime-the-totient-of-an-odd-n-try2.lean](016-assuming-f4-is-the-last-fermat-prime-the-totient-of-an-odd-n-try2.lean)

## Result
Let n be an odd number whose Euler totient φ(n) equals 2^k. Then k ≤ 31.

Without the hypothesis, nobody knows any bound on k. If some F_m = 2^(2^m) + 1 with m > 4 were prime, then n = F_m would be odd with φ(n) = 2^(2^m), and 2^m is at least 32.

## How it follows from the hypothesis
1. Since n is odd and φ(n) = 2^k, we have n ≠ 0. Take any prime p dividing n. Then p ≠ 2, because n is odd.
2. φ is monotone under divisibility. So p − 1 = φ(p) divides φ(n) = 2^k. That makes p − 1 = 2^j for some j, so p = 2^j + 1. Also j ≠ 0, because p ≠ 2.
3. A prime of the form 2^j + 1 with j ≠ 0 has j a power of two (Mathlib's `Nat.pow_of_pow_add_prime`). So p = 2^(2^m) + 1.
4. By the Hypothesis, m ≤ 4. So p is one of 3, 5, 17, 257, 65537, and each of these divides M = 2^32 − 1 = 4294967295.
5. p² does not divide n. If it did, φ(p²) = p(p − 1) would divide 2^k. Then p would divide 2^k, which forces p = 2, a contradiction.
6. Compare prime factorizations. Every prime appears in n at most once, and only primes that divide M appear. So n divides M.
7. Write M = 3·5·17·257·65537. These factors are pairwise coprime primes, so φ(M) = 2·4·16·256·65536 = 2^31.
8. Since n divides M, φ(n) = 2^k divides φ(M) = 2^31. Therefore k ≤ 31.

## Why the hypothesis is needed
The Hypothesis is used in step 4 and nowhere else. The result also implies the Hypothesis back, as `reverse` below shows. If 2^(2^m) + 1 were prime for some m > 4, it would be an odd number with totient 2^(2^m), and 2^m ≥ 32 > 31. So proving Result without the hypothesis would settle the open question of whether F4 is the last Fermat prime. The hypothesis is about whether certain numbers are prime. The result is about which powers of 2 occur as totients of odd numbers. Linking them takes steps 1 to 8: totient monotonicity, the power-of-two exponent lemma, a squarefreeness argument and a factorization comparison.

```lean
/-- If `n` is odd and `φ(n) = 2^k`, then `k ≤ 31`. -/
def Result : Prop :=
  ∀ n k : ℕ, Odd n → Nat.totient n = 2 ^ k → k ≤ 31
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as Result: if n is odd and φ(n) = 2^k, then k ≤ 31. It claims nothing more. The note that "nobody knows any bound without the hypothesis" is commentary, and it is accurate.
- **From the wild part.** Result does need the hypothesis, but only because the two are equivalent. The submission admits this in its `reverse` direction. Everything else in the proof is classical. Wantzel's half of the Gauss–Wantzel theorem already shows that an odd n has φ(n) equal to a power of 2 exactly when n is a product of distinct Fermat primes. Once that is known, "no Fermat primes beyond F4" means n divides 2^32 − 1 = 3·5·17·257·65537, so φ(n) divides 2^31. The hypothesis is therefore used once, to list the Fermat primes. All the result does is rewrite "the Fermat primes are 3, 5, 17, 257, 65537" as "the largest power of 2 that is the totient of an odd number is 2^31". That is a restatement in totient language. It is also the consequence the hypothesis entry already flags under "If true", labelled "[theorem: conditional result known]". Steps 1–8 re-prove a textbook lemma; they are not a new link between the two statements.
- **Novelty.** Search: "odd n totient power of 2 product of distinct Fermat primes 2^32-1 constructible polygons".
  - OEIS A004729 lists the divisors of 2^32 − 1 and notes that they are the only known odd numbers whose totient is a power of 2. It also says that if there are no more Fermat primes, 4294967295 is the last term. That is exactly the conditional bound φ ≤ 2^31.
  - Wikipedia's "Constructible polygon" article states the Gauss–Wantzel criterion, attributes the necessity direction to Wantzel via φ(n) being a power of 2, and says the list of odd-sided constructible polygons is finite only conditionally.

  Both the statement and the equivalence are classical.
- **Verdict.** Not worth keeping. It is a known, equivalent reformulation of the hypothesis.

Sources:
- [OEIS A004729](https://oeis.org/A004729/internal)
- [OEIS A045544](https://oeis.org/A045544)
- [OEIS A003401](https://oeis.org/A003401)
- [Wikipedia: Constructible polygon](https://en.wikipedia.org/wiki/Constructible_polygon)
- [OEIS wiki: Constructible polygons](https://oeis.org/wiki/Constructible_polygons)
- [OEIS wiki: Fermat primes](https://oeis.org/wiki/Fermat_primes)
- [Millersville: Fermat numbers](https://sites.millersville.edu/bikenaga/number-theory/fermat-numbers/fermat-numbers.html)
